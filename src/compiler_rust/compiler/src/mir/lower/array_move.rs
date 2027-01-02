//! Compile-time "move instead of copy" for array values on the JIT lane.
//!
//! Arrays are value types, so `var o = st.output` and `St(output: o)` must not
//! leave two live bindings sharing one heap buffer. The JIT lane has no
//! release mechanism (`MirInst::Drop` is a no-op), so every defensive
//! `rt_array_copy` is retained forever: the round-trip
//! `var o = st.output; o.push(x); st = St(output: o)` kept one full stale copy
//! per iteration (quadratic memory and time — bug
//! `seed_jit_array_copy_never_freed_2026-10-19`).
//!
//! This pass finds the `Let` copy sites whose SOURCE is provably uniquely
//! owned and provably dead after the copy, where handing the buffer over is
//! indistinguishable from copying it:
//! `Let { o, value: Local(s) | FieldAccess { Local(s), .. } }` of array type
//! lowers with no `rt_array_copy`.
//!
//! Struct literals never copy here (base behaviour; `stored_array_copy.rs`
//! adds a copy only when a stored local is written afterwards). A `var` array argument whose
//! every struct-literal use is proven dead is "handed over" and keeps the
//! struct uniquely owned; any other array argument shares its buffer, so the
//! struct is not unique (`struct_arg_gets_private_buffer`).
//!
//! Everything it cannot prove keeps the copy. Parameters are never move
//! sources (the caller still owns them). Ownership requires that every write
//! to the local yields a fresh or privately-owned buffer and that every read
//! is one that cannot create a second holder (field projection to a scalar,
//! a non-escaping builtin method receiver, an index base, a copied place
//! initializer, a handed-over struct-literal argument, the function result).
//! Liveness is a forward scan of the SAME statement list: any later mention,
//! `break`/`continue` at loop depth 0, or falling off a list that does not
//! declare the source keeps the copy; a `return` ends it.

use std::collections::{HashMap, HashSet};

use crate::hir::{HirContractClause, HirExpr, HirExprKind, HirFunction, HirStmt, HirType, TypeId, TypeRegistry};

/// Copy sites that may hand the source buffer over instead of copying it.
#[derive(Debug, Default, Clone)]
pub(crate) struct ArrayMoveSites {
    /// Locals whose single array `Let` from a place may move its source.
    pub let_locals: HashSet<usize>,
    /// `var` array locals whose every `obj.f = o` field store is proven
    /// dead after the store: the field takes the buffer over with no
    /// `rt_array_copy` (bug seed_jit_field_store_array_copy_never_freed_2026-11-04).
    pub field_store_locals: HashSet<usize>,
    /// Struct/class locals whose array-typed fields only ever hold a buffer
    /// no other binding can reach: `st.f = v` may `rt_array_free` the
    /// replaced buffer (bug seed_jit_array_copy_never_freed_2026-10-19).
    /// See `Analysis::release_bad` for the proof obligations.
    pub field_release_structs: HashSet<usize>,
    /// Private scalar array fields to retire when a local gets a new literal.
    pub replaced_snapshots: HashMap<usize, Vec<super::object_borrow::OwnedField>>,
    /// Sole-owner value-struct holders (`acc`) overwritten by single-scope
    /// snapshot transfer sources (`var nx = ...; acc = nx`) or fresh literals.
    /// Value: scalar-element array fields, struct TypeId, and holder init kind.
    pub transfer_holders: HashMap<usize, (Vec<super::object_borrow::OwnedField>, TypeId, TransferInitKind)>,
    /// Single-scope value-struct transfer sources (`nx`) whose ownership moves
    /// into a `transfer_holders` local (`acc = nx`). Value: `(acc, fields, ty, init_kind)`.
    pub transfer_sources: HashMap<usize, (usize, Vec<super::object_borrow::OwnedField>, TypeId, TransferInitKind)>,
    /// Early-exit statements (`break`/`continue`/`return`, by address) that
    /// leave the declaring list of an active `transfer_sources` local (or a
    /// non-returned `transfer_holders` local on `return`).
    pub transfer_exit_locals: HashMap<usize, Vec<(usize, Vec<super::object_borrow::OwnedField>, TypeId)>>,
    /// Non-returned `transfer_holders` locals freed at the fallthrough end of
    /// their declaring list.
    pub transfer_holder_final_drop: HashMap<usize, (Vec<super::object_borrow::OwnedField>, TypeId)>,
    /// Sole-owner scalar-element array holders (`buf`) overwritten by
    /// single-scope snapshot transfer sources (`var a = buf; ...; buf = a`) or
    /// fresh arrays. Value: the array's TypeId.
    pub array_transfer_holders: HashMap<usize, TypeId>,
    /// Single-scope scalar-element array transfer sources (`a`) whose ownership
    /// moves into an `array_transfer_holders` local (`buf = a`).
    /// Value: `(holder_local, array_ty)`.
    pub array_transfer_sources: HashMap<usize, (usize, TypeId)>,
    /// Early-exit statements (`break`/`continue`/`return`, by address) that
    /// leave the declaring list of an active `array_transfer_sources` local (or
    /// a non-returned `array_transfer_holders` local on `return`).
    pub array_transfer_exit_locals: HashMap<usize, Vec<(usize, TypeId)>>,
    /// Non-returned `array_transfer_holders` locals freed at the fallthrough
    /// end of their declaring list.
    pub array_transfer_holder_final_drop: HashMap<usize, TypeId>,
    /// S1 block-end release: scalar-element array locals whose declaring
    /// statement list may `rt_array_free` them when it falls through. See
    /// `Analysis::block_release_locals`; lowering additionally requires
    /// that it stored a fresh buffer raw into the slot.
    pub block_release_locals: HashSet<usize>,
    /// Todo 898 (a): members of `block_release_locals` whose `Let` binds a
    /// pushed place's result (`var s = r.push(x)`, `var u = q.push(a).push(b)`)
    /// and must hold a private copy: for the plain form, `r` or `s` may change
    /// while `s` is in scope; a chain always (its later pushes must not land
    /// in `q`). Membership means the block-end release frees that copy, so no
    /// copy is ever left behind; every other bound push result stays an alias.
    pub push_copy_lets: HashSet<usize>,
    /// S2 exit-edge release: for a `return` / `break` / `continue` statement
    /// (keyed by its address in the analysed function body), the
    /// `block_release_locals` whose declaration lexically dominates it and
    /// whose statement list the exit leaves. Lowering frees those before the
    /// jump. A statement that is not a key releases nothing (a leak on that
    /// edge, never a wrong free).
    pub exit_release_locals: HashMap<usize, Vec<usize>>,
    /// S3 field-store hand-over: an `obj.f = x` statement (keyed by its
    /// address) that is a direct member of the declaring list of the
    /// `block_release_locals` member `x` and the last mention of `x` there.
    /// The field takes the buffer over (no `rt_array_copy`) and `x` is not
    /// released afterwards. Every other field store of a released local
    /// copies, and the local is still released.
    pub field_store_move_stmts: HashMap<usize, usize>,
    /// Uniquely-owned `String` locals whose writes are all literals or fresh
    /// concatenations and never escape; non-self-referential `Assign`s may
    /// drop the replaced value immediately after storing the new one.
    pub string_overwrite_locals: HashSet<usize>,
    /// Todo 878: the `string_overwrite_locals` that no `return` / tail hands
    /// out, in a function with no `defer` and no inlined sspec example. Their
    /// last value has no other holder once the declaring statement list
    /// ends, so the list's fallthrough end frees it
    /// (`emit_block_array_releases`). Early exits keep it (one string).
    pub string_final_drop_locals: HashSet<usize>,
    /// Todo 611 (heap fields): for a `block_release_locals` object local
    /// bound to a constructor literal and never lent, the field values that
    /// literal created and nothing else can hold
    /// (`object_borrow::owned_fields_of_local`). They are freed with the
    /// block, once lowering confirmed each was stored raw.
    pub block_release_owned_fields: HashMap<usize, Vec<super::object_borrow::OwnedField>>,
    /// Locals captured by any lambda in the enclosing function (`a.closure_locals`).
    /// Used by `for` entry-snapshot analysis to detect calls that may invoke a
    /// pre-existing closure over the iterated array or its owner.
    pub captured_locals: HashSet<usize>,
}

/// How a `transfer_sources` local (`nx`) creates its private value-struct
/// block and scalar-element array fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum TransferInitKind {
    StructLit,
    FreshCall(String),
    WholeStructCopy,
}

/// The callee of a plain call `name(..)` to a global function: the shape a
/// fresh-array result (`BorrowSummary::returns_fresh`) is admitted in.
pub(super) fn fresh_array_call_name(e: &HirExpr) -> Option<&str> {
    match &e.kind {
        HirExprKind::Call { func, .. } => match &func.kind {
            HirExprKind::Global(name) => Some(name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

/// True when `e` evaluates to a freshly heap-allocated `RuntimeString`
/// not shared with any other slot or literal table.
///
/// DEPENDENCY: the `Binary Add` arm assumes string `+` ALWAYS allocates a
/// new string, also for an empty operand (`name + ""`, `"" + name`). A local
/// or an object field initialised from such an expression is dropped as
/// its only holder (S1 string release; todo 611 owned string fields). A
/// runtime fast path that returns an operand unchanged would turn those
/// drops into frees of a string someone else holds. Pinned by
/// jit_heap_field_object_release_spec.spl ("a field built by an empty
/// concatenation of a kept string").
pub(super) fn is_fresh_string_expr(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Binary { op: crate::hir::BinOp::Add, left, right } => {
            e.ty == TypeId::STRING && (left.ty == TypeId::STRING || right.ty == TypeId::STRING)
        }
        // A generic conversion is fresh only for a scalar source: the C
        // runtime's `rt_to_string` returns a string argument unchanged, so
        // converting an ANY / optional / union / generic piece may yield the
        // caller's own string, which must not be dropped.
        HirExprKind::BuiltinCall { name, args } => match name.as_str() {
            "rt_value_to_string"
            | "rt_value_format_string"
            | "rt_value_debug_to_string"
            | "rt_opt_value_to_string_debug" => {
                args.first().is_some_and(|a| is_scalar_text_source(a.ty))
            }
            "rt_raw_i64_to_string" | "rt_raw_u64_to_string" | "rt_raw_f32_to_string" | "rt_string_concat" => true,
            _ => false,
        },
        HirExprKind::MethodCall { receiver, method, args, .. } => {
            e.ty == TypeId::STRING
                && args.is_empty()
                && matches!(method.as_str(), "to_text" | "to_string")
                && is_scalar_text_source(receiver.ty)
        }
        _ => false,
    }
}

/// Scalar types whose text conversion always allocates a new string.
fn is_scalar_text_source(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::BOOL
            | TypeId::CHAR
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::F32
            | TypeId::F64
    )
}

/// True if `e` mentions `HirExprKind::Local(target_idx)` anywhere, including
/// inside `Block` / `UnsafeBlock` statements and nested `Lambda` captures.
pub(super) fn expr_mentions_local(e: &HirExpr, target_idx: usize) -> bool {
    match &e.kind {
        HirExprKind::Local(idx) => *idx == target_idx,
        HirExprKind::Lambda {
            body,
            captures,
            param_local_indices,
            ..
        } => {
            captures.contains(&target_idx)
                || param_local_indices.contains(&target_idx)
                || expr_mentions_local(body, target_idx)
        }
        HirExprKind::LetIn { local_idx, value, body } => {
            *local_idx == target_idx
                || expr_mentions_local(value, target_idx)
                || expr_mentions_local(body, target_idx)
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts.iter().any(|s| stmt_mentions_local(s, target_idx))
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| expr_mentions_local(c, target_idx))
        }
    }
}

/// True if `stmt` mentions `target_idx` in any direct expression, binding,
/// invariant, or nested statement list (including `Block` / `UnsafeBlock`).
pub(super) fn stmt_mentions_local(stmt: &HirStmt, target_idx: usize) -> bool {
    match stmt {
        HirStmt::Let { local_index, value, .. } => {
            *local_index == target_idx || value.as_ref().is_some_and(|v| expr_mentions_local(v, target_idx))
        }
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_mentions_local(condition, target_idx)
                || then_block.iter().any(|s| stmt_mentions_local(s, target_idx))
                || else_block
                    .as_ref()
                    .is_some_and(|b| b.iter().any(|s| stmt_mentions_local(s, target_idx)))
        }
        HirStmt::While {
            condition,
            invariants,
            body,
            ..
        } => {
            expr_mentions_local(condition, target_idx)
                || invariants.iter().any(|c| expr_mentions_local(&c.condition, target_idx))
                || body.iter().any(|s| stmt_mentions_local(s, target_idx))
        }
        HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
            body.iter().any(|s| stmt_mentions_local(s, target_idx))
        }
        HirStmt::For {
            pattern_local,
            iterable,
            invariants,
            body,
            ..
        } => {
            *pattern_local == Some(target_idx)
                || expr_mentions_local(iterable, target_idx)
                || invariants.iter().any(|c| expr_mentions_local(&c.condition, target_idx))
                || body.iter().any(|s| stmt_mentions_local(s, target_idx))
        }
        _ => stmt_direct_exprs(stmt)
            .into_iter()
            .any(|e| expr_mentions_local(e, target_idx)),
    }
}

/// The local a storage place is rooted at: `xs` for `xs`, `self` for
/// `self.a.items`. None for a global-rooted path or anything that is not a
/// place (a call result, a literal). This is the one root walker for a chain
/// made only of `FieldAccess` nodes; it never walks through `Index`.
fn place_root_local(e: &HirExpr) -> Option<usize> {
    match &e.kind {
        HirExprKind::Local(idx) => Some(*idx),
        HirExprKind::FieldAccess { receiver, .. } => place_root_local(receiver),
        _ => None,
    }
}

/// Todo 898 (a): the place whose buffer `e` hands back. `p.push(x)` /
/// `p.append(x)` on a builtin array mutates `p` in place and returns `p`'s own
/// buffer, so the result is an ALIAS of the place `p`, not a fresh array.
/// The interpreter (copy-on-write values) keeps a second binding of it apart
/// from `p`; this lane has no reference counts, so it copies only where the
/// copy is proven released (`ArrayMoveSites::push_copy_lets`) and aliases
/// everywhere else. `is_array` gates on the receiver's static type, so a user
/// type's own `push` / `append` method never matches.
pub(super) fn pushed_array_place<'e>(e: &'e HirExpr, is_array: &dyn Fn(TypeId) -> bool) -> Option<&'e HirExpr> {
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if matches!(method.as_str(), "push" | "append")
            && args.len() == 1
            && is_place(&receiver.kind)
            && is_array(receiver.ty) =>
        {
            Some(receiver)
        }
        _ => None,
    }
}

/// Todo 898 (a): for `p.push(a).push(b)...` on a builtin array place `p`, the
/// innermost `p.push(a)` node. Its result is `p`'s own buffer; a bound chain
/// that lowering may copy (`ArrayMoveSites::push_copy_lets`) pushes the rest
/// onto a private copy of it, so `p` keeps only its own push.
pub(super) fn pushed_chain_head<'e>(value: &'e HirExpr, is_array: &dyn Fn(TypeId) -> bool) -> Option<&'e HirExpr> {
    let mut node = value;
    loop {
        match &node.kind {
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if matches!(method.as_str(), "push" | "append") && args.len() == 1 && is_array(receiver.ty) => {
                if pushed_array_place(receiver, is_array).is_some() {
                    return Some(receiver);
                }
                node = receiver;
            }
            _ => return None,
        }
    }
}

/// True when `a` and `b` name the same storage place: the same local, the
/// same global, or the same field path on the same place. Types are ignored.
fn same_place(a: &HirExpr, b: &HirExpr) -> bool {
    match (&a.kind, &b.kind) {
        (HirExprKind::Local(x), HirExprKind::Local(y)) => x == y,
        (HirExprKind::Global(x), HirExprKind::Global(y)) => x == y,
        (
            HirExprKind::FieldAccess {
                receiver: ra,
                field_index: fa,
            },
            HirExprKind::FieldAccess {
                receiver: rb,
                field_index: fb,
            },
        ) => fa == fb && same_place(ra, rb),
        _ => false,
    }
}

/// True when `candidate` is `place` or an ancestor prefix of `place`
/// (for example `self` or `self.a` when `place` is `self.a.items`).
fn is_place_prefix(candidate: &HirExpr, place: &HirExpr) -> bool {
    if same_place(candidate, place) {
        return true;
    }
    match &place.kind {
        HirExprKind::FieldAccess { receiver, .. } => is_place_prefix(candidate, receiver),
        _ => false,
    }
}

/// True when any ancestor owner of `place` (or `place` itself when it is a
/// shareable reference root such as `h: H` from `plan_struct_copy_elided_lets`)
/// has static type `ty`, or `ty` can transitively reach it via `reaches`.
fn place_owner_reachable(
    place: &HirExpr,
    ty: TypeId,
    reaches: Option<&dyn Fn(TypeId, TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
) -> bool {
    match &place.kind {
        HirExprKind::FieldAccess { receiver, .. } => {
            (is_shareable.is_some_and(|s| s(place.ty))
                && (place.ty == ty || reaches.is_some_and(|r| r(ty, place.ty))))
                || receiver.ty == ty
                || reaches.is_some_and(|r| r(ty, receiver.ty))
                || place_owner_reachable(receiver, ty, reaches, is_shareable)
        }
        HirExprKind::Index { receiver, .. } => place_owner_reachable(receiver, ty, reaches, is_shareable),
        HirExprKind::Local(_) | HirExprKind::Global(_)
            if is_shareable.is_some_and(|s| s(place.ty)) =>
        {
            place.ty == ty || reaches.is_some_and(|r| r(ty, place.ty))
        }
        _ => false,
    }
}

/// True when any module global can reach an ancestor owner of `place`.
fn place_owner_global_reachable(
    place: &HirExpr,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
) -> bool {
    let Some(gr) = global_reaches else {
        return false;
    };
    match &place.kind {
        HirExprKind::FieldAccess { receiver, .. } => {
            (is_shareable.is_some_and(|s| s(place.ty)) && gr(place.ty))
                || (is_shareable.map_or(true, |s| s(receiver.ty)) && gr(receiver.ty))
                || place_owner_global_reachable(receiver, global_reaches, is_shareable)
        }
        HirExprKind::Index { receiver, .. } => {
            place_owner_global_reachable(receiver, global_reaches, is_shareable)
        }
        HirExprKind::Local(_) | HirExprKind::Global(_)
            if is_shareable.is_some_and(|s| s(place.ty)) =>
        {
            gr(place.ty)
        }
        _ => false,
    }
}

/// True when `target` writes through a field chain whose owner can alias an
/// ancestor owner of the field `place` (e.g. `other.xs[1] = 9` while iterating
/// `h.xs`, or `third.h.xs[1] = 9` where `third` holds `H`, or `other.p.x = 7`
/// for a shareable root `h: H`).
fn target_writes_aliased_field_owner(
    target: &HirExpr,
    place: &HirExpr,
    reaches: Option<&dyn Fn(TypeId, TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
) -> bool {
    let has_owner = matches!(place.kind, HirExprKind::FieldAccess { .. })
        || is_shareable.is_some_and(|s| s(place.ty));
    if !has_owner {
        return false;
    }
    match &target.kind {
        HirExprKind::FieldAccess { receiver, .. } => {
            receiver.ty == TypeId::ANY
                || place_owner_reachable(place, receiver.ty, reaches, is_shareable)
                || target_writes_aliased_field_owner(receiver, place, reaches, is_shareable)
        }
        _ => peel_slot_access(target)
            .or_else(|| peel_transparent_projection(target))
            .is_some_and(|receiver| target_writes_aliased_field_owner(receiver, place, reaches, is_shareable)),
    }
}

/// Builtin container methods that only read their receiver.
pub(super) const READ_ONLY_CONTAINER_METHODS: &[&str] = &[
    "len",
    "size",
    "is_empty",
    "contains",
    "contains_key",
    "first",
    "last",
    "index_of",
    "get",
    "keys",
    "values",
];

/// True when `ty` equals `element_ty`, is `ANY`, or can reach/be reached from
/// `element_ty` (catching both enclosing holders like `Third -> H -> P` and
/// nested value writes like `other.ps[0].inner.v = 7` where `P -> Inner`).
fn types_may_alias_struct(ty: TypeId, element_ty: TypeId, reaches: &dyn Fn(TypeId, TypeId) -> bool) -> bool {
    ty == TypeId::ANY || ty == element_ty || reaches(ty, element_ty) || reaches(element_ty, ty)
}

/// True when any receiver along a `FieldAccess` / `Index` chain may alias `element_ty`.
fn field_chain_touches_type(
    expr: &HirExpr,
    element_ty: TypeId,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
) -> bool {
    match &expr.kind {
        HirExprKind::FieldAccess { receiver, .. } => {
            (!is_primitive(receiver.ty) && types_may_alias_struct(receiver.ty, element_ty, reaches))
                || field_chain_touches_type(receiver, element_ty, reaches)
        }
        HirExprKind::Index { receiver, .. } => field_chain_touches_type(receiver, element_ty, reaches),
        _ => false,
    }
}

/// True when `target` writes a field on `element_ty` (or a nested value-struct
/// field reachable from `element_ty`) along a chain that passes through a
/// shareable reference holder (e.g. `other.ps[0].x = 7`) or through an `Index`
/// on another container that may share element struct pointers (e.g. shallow
/// array copy `alias[0].n = 9` or sibling parameter `l2[0].n = 9`).
/// Excludes writes rooted at `pattern_local` (`g.pts[0].x = 7`) and direct
/// writes through the exact iterated place (`arr[0].x = 5`).
fn field_chain_writes_elem_through_shareable(
    target: &HirExpr,
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_shareable: &dyn Fn(TypeId) -> bool,
) -> bool {
    let HirExprKind::FieldAccess { receiver, .. } = &target.kind else {
        return false;
    };
    let writes_elem = !is_primitive(receiver.ty)
        && (receiver.ty == TypeId::ANY || receiver.ty == element_ty || reaches(element_ty, receiver.ty));
    if !writes_elem {
        return false;
    }
    let mut cur = receiver.as_ref();
    loop {
        if is_shareable(cur.ty) || matches!(cur.kind, HirExprKind::Global(_)) {
            return true;
        }
        match &cur.kind {
            HirExprKind::FieldAccess { receiver: r, .. } => {
                cur = r;
            }
            HirExprKind::Index { receiver: r, .. } => {
                let rooted_at_loop_var = pattern_local.is_some()
                    && place_storage_root(r).and_then(place_root_local) == pattern_local;
                if !rooted_at_loop_var && !same_place(r, iterable) {
                    return true;
                }
                cur = r;
            }
            _ => return false,
        }
    }
}

/// True when `stmts` writes a field on `element_ty` (or a nested value-struct
/// field reachable from `element_ty`) directly through an `Index` on
/// `iterable` itself (e.g. `for m in arr: arr[0].n = 9; arr[1].n = 9`).
/// Used on the JIT snapshot lane (`can_snapshot_for_array`) so `snapshot_struct_elements`
/// deep-copies each struct element without flipping AOT's per-iteration elision
/// (`neg_plain_for_collection_mutated`).
pub(super) fn stmts_write_elem_of_place_index(
    stmts: &[HirStmt],
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
) -> bool {
    stmts.iter().any(|stmt| {
        if let HirStmt::Assign { target, .. } = stmt {
            if field_chain_writes_elem_of_place_index(target, iterable, element_ty, pattern_local, reaches) {
                return true;
            }
        }
        child_stmt_lists(stmt).into_iter().any(|list| {
            stmts_write_elem_of_place_index(list, iterable, element_ty, pattern_local, reaches)
        }) || stmt_direct_exprs(stmt).into_iter().any(|e| {
            expr_writes_elem_of_place_index(e, iterable, element_ty, pattern_local, reaches)
        })
    })
}

fn expr_writes_elem_of_place_index(
    e: &HirExpr,
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
) -> bool {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_write_elem_of_place_index(stmts, iterable, element_ty, pattern_local, reaches)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .any(|c| expr_writes_elem_of_place_index(c, iterable, element_ty, pattern_local, reaches))
        }
    }
}

fn field_chain_writes_elem_of_place_index(
    target: &HirExpr,
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
) -> bool {
    let HirExprKind::FieldAccess { receiver, .. } = &target.kind else {
        return false;
    };
    let writes_elem = !is_primitive(receiver.ty)
        && (receiver.ty == TypeId::ANY || receiver.ty == element_ty || reaches(element_ty, receiver.ty));
    if !writes_elem {
        return false;
    }
    let mut cur = receiver.as_ref();
    loop {
        match &cur.kind {
            HirExprKind::FieldAccess { receiver: r, .. } => {
                cur = r;
            }
            HirExprKind::Index { receiver: r, .. } => {
                let rooted_at_loop_var = pattern_local.is_some()
                    && place_storage_root(r).and_then(place_root_local) == pattern_local;
                if !rooted_at_loop_var && same_place(r, iterable) {
                    return true;
                }
                cur = r;
            }
            _ => return false,
        }
    }
}

/// True when `stmts` writes to a field along a chain that can alias `element_ty`,
/// calls a non-read-only method on a receiver/argument that can alias `element_ty`,
/// or invokes a closure/callee that may mutate `element_ty` through a second holder.
///
/// For field-place or global iterables (`h.ps`, `G_PS`), checks field writes,
/// non-read-only methods, calls, and global-reaching callees. For local-array
/// iterables (`val ps = h.ps; for q in ps:` or parameter `l: [S]`), skips
/// proven-fresh non-escaping array literals (`iterable_is_fresh_unshared`) and
/// otherwise checks direct field writes through shareable holders as well as
/// calls/methods/closures that may mutate `element_ty` via an alias while
/// preserving pure local-lambda and loop-var-only call elision.
#[allow(clippy::too_many_arguments)]
pub(super) fn stmts_may_write_struct_via_alias(
    stmts: &[HirStmt],
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    ro: CallFacts<'_>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_builtin_container: &dyn Fn(TypeId) -> bool,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
    iterable_is_fresh_unshared: bool,
) -> bool {
    let is_field_or_global = matches!(iterable.kind, HirExprKind::FieldAccess { .. } | HirExprKind::Global(_));
    if !is_field_or_global {
        let Some(shareable) = is_shareable else {
            return false;
        };
        if iterable_is_fresh_unshared {
            return false;
        }
        let global_hits = global_reaches.is_some_and(|gr| gr(element_ty));
        return stmts_write_elem_through_shareable(
            stmts,
            stmts,
            iterable,
            element_ty,
            pattern_local,
            ro,
            reaches,
            is_builtin_container,
            shareable,
            global_hits,
        );
    }
    let global_hits = matches!(iterable.kind, HirExprKind::Global(_))
        || global_reaches.is_some_and(|gr| gr(element_ty))
        || place_owner_global_reachable(iterable, global_reaches, is_shareable);
    stmts.iter().any(|stmt| {
        if let HirStmt::Assign { target, .. } = stmt {
            if matches!(target.kind, HirExprKind::FieldAccess { .. })
                && field_chain_touches_type(target, element_ty, reaches)
            {
                return true;
            }
        }
        child_stmt_lists(stmt)
            .into_iter()
            .any(|list| {
                stmts_may_write_struct_via_alias(
                    list,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    iterable_is_fresh_unshared,
                )
            })
            || stmt_direct_exprs(stmt).into_iter().any(|e| {
                expr_may_write_struct_via_alias(
                    e,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                    iterable_is_fresh_unshared,
                )
            })
    })
}

/// True when `f_idx` is a single-assignment non-reassigned local declared
/// inside `root_body` to a `Lambda` whose body contains no calls, methods,
/// or assignments (preserving `neg_plain_for_captured` while catching calls to
/// pre-existing or mutating closures).
fn local_is_pure_body_lambda(root_body: &[HirStmt], f_idx: usize) -> bool {
    if stmts_assign_local(root_body, f_idx) {
        return false;
    }
    let mut def_count = 0usize;
    let mut lambda_body: Option<&HirExpr> = None;
    super::returned_struct_free::visit_lists(root_body, &mut |list| {
        for stmt in list {
            if let HirStmt::Let { local_index, value, .. } = stmt {
                if *local_index == f_idx {
                    def_count += 1;
                    lambda_body = value.as_ref().and_then(|v| match &v.kind {
                        HirExprKind::Lambda { body, .. } => Some(body.as_ref()),
                        _ => None,
                    });
                }
            }
        }
    });
    super::returned_struct_free::visit_exprs(root_body, &mut |e| {
        if let HirExprKind::LetIn { local_idx, .. } = &e.kind {
            if *local_idx == f_idx {
                def_count += 1;
                lambda_body = None;
            }
        }
    });
    def_count == 1 && lambda_body.is_some_and(expr_is_pure_no_call_or_write)
}

fn expr_is_pure_no_call_or_write(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Call { .. }
        | HirExprKind::MethodCall { .. }
        | HirExprKind::BuiltinCall { .. }
        | HirExprKind::GpuIntrinsic { .. }
        | HirExprKind::TypeParamStaticCall { .. }
        | HirExprKind::Index { .. }
        | HirExprKind::Yield(_)
        | HirExprKind::Await(_) => false,
        HirExprKind::Binary { left, right, .. } => {
            (is_primitive(left.ty) || left.ty == TypeId::ANY)
                && (is_primitive(right.ty) || right.ty == TypeId::ANY)
                && expr_is_pure_no_call_or_write(left)
                && expr_is_pure_no_call_or_write(right)
        }
        HirExprKind::Unary { operand, .. } => {
            (is_primitive(operand.ty) || operand.ty == TypeId::ANY) && expr_is_pure_no_call_or_write(operand)
        }
        HirExprKind::If { condition, .. } if !is_primitive(condition.ty) => false,
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_are_pure_no_call_or_write(stmts)
        }
        HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. } => true,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().all(expr_is_pure_no_call_or_write)
        }
    }
}

fn stmts_are_pure_no_call_or_write(stmts: &[HirStmt]) -> bool {
    stmts.iter().all(|stmt| match stmt {
        HirStmt::Assign { .. }
        | HirStmt::InlineAsm { .. }
        | HirStmt::Defer { .. }
        | HirStmt::For { .. } => false,
        HirStmt::If { condition, .. }
        | HirStmt::While { condition, .. }
        | HirStmt::Assert { condition, .. }
        | HirStmt::Assume { condition, .. }
        | HirStmt::Admit { condition, .. }
            if !is_primitive(condition.ty) =>
        {
            false
        }
        _ => {
            child_stmt_lists(stmt)
                .into_iter()
                .all(stmts_are_pure_no_call_or_write)
                && stmt_direct_exprs(stmt)
                    .into_iter()
                    .all(expr_is_pure_no_call_or_write)
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn stmts_write_elem_through_shareable(
    stmts: &[HirStmt],
    root_body: &[HirStmt],
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    ro: CallFacts<'_>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_builtin_container: &dyn Fn(TypeId) -> bool,
    is_shareable: &dyn Fn(TypeId) -> bool,
    global_hits: bool,
) -> bool {
    stmts.iter().any(|stmt| {
        if let HirStmt::Assign { target, .. } = stmt {
            if field_chain_writes_elem_through_shareable(
                target,
                iterable,
                element_ty,
                pattern_local,
                reaches,
                is_shareable,
            ) {
                return true;
            }
        }
        child_stmt_lists(stmt).into_iter().any(|list| {
            stmts_write_elem_through_shareable(
                list,
                root_body,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                is_shareable,
                global_hits,
            )
        }) || stmt_direct_exprs(stmt).into_iter().any(|e| {
            expr_writes_elem_through_shareable(
                e,
                root_body,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                is_shareable,
                global_hits,
            )
        })
    })
}

#[allow(clippy::too_many_arguments)]
fn expr_writes_elem_through_shareable(
    e: &HirExpr,
    root_body: &[HirStmt],
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    ro: CallFacts<'_>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_builtin_container: &dyn Fn(TypeId) -> bool,
    is_shareable: &dyn Fn(TypeId) -> bool,
    global_hits: bool,
) -> bool {
    if ro.is_harmless(e) {
        let mut children = Vec::new();
        expr_children(e, &mut children);
        return children.into_iter().any(|c| {
            expr_writes_elem_through_shareable(
                c,
                root_body,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                is_shareable,
                global_hits,
            )
        });
    }
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            let builtin_ro = is_builtin_container(receiver.ty)
                && READ_ONLY_CONTAINER_METHODS.contains(&method.as_str());
            let builtin_structural = is_builtin_container(receiver.ty)
                && matches!(method.as_str(), "push" | "append" | "pop" | "clear");
            if !builtin_ro && !builtin_structural {
                let recv_is_loop_var =
                    pattern_local.is_some() && place_root_local(receiver) == pattern_local;
                if !recv_is_loop_var
                    && !is_primitive(receiver.ty)
                    && (types_may_alias_struct(receiver.ty, element_ty, reaches)
                        || field_chain_touches_type(receiver, element_ty, reaches)
                        || (global_hits && !is_builtin_container(receiver.ty)))
                {
                    return true;
                }
                if args.iter().any(|a| {
                    let is_loop_var =
                        pattern_local.is_some_and(|p| matches!(a.kind, HirExprKind::Local(l) if l == p));
                    !is_loop_var
                        && !is_primitive(a.ty)
                        && types_may_alias_struct(a.ty, element_ty, reaches)
                }) {
                    return true;
                }
            }
            expr_writes_elem_through_shareable(
                receiver,
                root_body,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                is_shareable,
                global_hits,
            ) || args.iter().any(|a| {
                expr_writes_elem_through_shareable(
                    a,
                    root_body,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    is_shareable,
                    global_hits,
                )
            })
        }
        HirExprKind::Call { func, args } => {
            match &func.kind {
                HirExprKind::Global(callee) => {
                    if !matches!(callee.as_str(), "Some" | "Ok" | "Err")
                        && (global_hits
                            || args.iter().enumerate().any(|(pos, a)| {
                                let is_loop_var =
                                    pattern_local.is_some_and(|p| matches!(a.kind, HirExprKind::Local(l) if l == p));
                                !is_loop_var
                                    && !is_primitive(a.ty)
                                    && !(ro.reads_param_only)(callee, pos, args.len())
                                    && types_may_alias_struct(a.ty, element_ty, reaches)
                            }))
                    {
                        return true;
                    }
                }
                HirExprKind::Local(f_idx) if local_is_pure_body_lambda(root_body, *f_idx) => {}
                _ => return true,
            }
            args.iter().any(|a| {
                expr_writes_elem_through_shareable(
                    a,
                    root_body,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    is_shareable,
                    global_hits,
                )
            })
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_write_elem_through_shareable(
                stmts,
                root_body,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                is_shareable,
                global_hits,
            )
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| {
                expr_writes_elem_through_shareable(
                    c,
                    root_body,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    is_shareable,
                    global_hits,
                )
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_may_write_struct_via_alias(
    e: &HirExpr,
    iterable: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    ro: CallFacts<'_>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_builtin_container: &dyn Fn(TypeId) -> bool,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
    global_hits: bool,
    iterable_is_fresh_unshared: bool,
) -> bool {
    if ro.is_harmless(e) {
        let mut children = Vec::new();
        expr_children(e, &mut children);
        return children.into_iter().any(|c| {
            expr_may_write_struct_via_alias(
                c,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
                global_hits,
                iterable_is_fresh_unshared,
            )
        });
    }
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            let builtin_ro = is_builtin_container(receiver.ty)
                && READ_ONLY_CONTAINER_METHODS.contains(&method.as_str());
            if !builtin_ro
                && !is_primitive(receiver.ty)
                && (types_may_alias_struct(receiver.ty, element_ty, reaches)
                    || field_chain_touches_type(receiver, element_ty, reaches)
                    || (global_hits && !is_builtin_container(receiver.ty)))
            {
                return true;
            }
            if !builtin_ro
                && args.iter().any(|a| {
                    let is_loop_var =
                        pattern_local.is_some_and(|p| matches!(a.kind, HirExprKind::Local(l) if l == p));
                    !is_loop_var
                        && !is_primitive(a.ty)
                        && types_may_alias_struct(a.ty, element_ty, reaches)
                })
            {
                return true;
            }
            expr_may_write_struct_via_alias(
                receiver,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
                global_hits,
                iterable_is_fresh_unshared,
            ) || args.iter().any(|a| {
                expr_may_write_struct_via_alias(
                    a,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                    iterable_is_fresh_unshared,
                )
            })
        }
        HirExprKind::Call { func, args } => {
            let HirExprKind::Global(callee) = &func.kind else {
                // Indirect / closure call may mutate any alias of `element_ty`.
                return true;
            };
            if !matches!(callee.as_str(), "Some" | "Ok" | "Err")
                && (global_hits
                    || args.iter().enumerate().any(|(pos, a)| {
                        // Passing only the loop variable itself keeps dict-key identity
                        // and defers to callee entry-copy rules.
                        let is_loop_var =
                            pattern_local.is_some_and(|p| matches!(a.kind, HirExprKind::Local(l) if l == p));
                        !is_loop_var
                            && !is_primitive(a.ty)
                            && !(ro.reads_param_only)(callee, pos, args.len())
                            && types_may_alias_struct(a.ty, element_ty, reaches)
                    }))
            {
                return true;
            }
            args.iter().any(|a| {
                expr_may_write_struct_via_alias(
                    a,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                    iterable_is_fresh_unshared,
                )
            })
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_may_write_struct_via_alias(
                stmts,
                iterable,
                element_ty,
                pattern_local,
                ro,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
                iterable_is_fresh_unshared,
            )
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| {
                expr_may_write_struct_via_alias(
                    c,
                    iterable,
                    element_ty,
                    pattern_local,
                    ro,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                    iterable_is_fresh_unshared,
                )
            })
        }
    }
}

/// True when the assignment target `e` names `place` or an ancestor prefix of it.
fn expr_mentions_place(e: &HirExpr, place: &HirExpr, root: Option<usize>) -> bool {
    if is_place_prefix(e, place) {
        return true;
    }
    match &e.kind {
        // Not a shape an assignment target takes; count it.
        HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. } => true,
        HirExprKind::Lambda { captures, .. } if root.is_some_and(|r| captures.contains(&r)) => true,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| expr_mentions_place(c, place, root))
        }
    }
}

/// Builtin array methods that read their receiver and neither change nor
/// keep it.
const READ_ONLY_ARRAY_METHODS: &[&str] = &["len", "size", "is_empty", "contains", "first", "last", "index_of", "get"];

/// What the change scans may assume about a call.
#[derive(Clone, Copy)]
pub(super) struct CallFacts<'a> {
    /// `(callee, position, argument count)`: the callee only reads the array it
    /// is given at that position (`BorrowSummary::reads_param_only`).
    pub(super) reads_param_only: &'a dyn Fn(&str, usize, usize) -> bool,
    /// This `Call` or `MethodCall` writes nothing the scan looks for and does
    /// not hand it out either (`MirLowerer::call_leaves_alone`).
    pub(super) harmless: &'a dyn Fn(&HirExpr) -> bool,
}

impl<'a> CallFacts<'a> {
    pub(super) fn reads_only(reads_param_only: &'a dyn Fn(&str, usize, usize) -> bool) -> Self {
        CallFacts {
            reads_param_only,
            harmless: &|_| false,
        }
    }

    fn is_harmless(&self, e: &HirExpr) -> bool {
        matches!(e.kind, HirExprKind::Call { .. } | HirExprKind::MethodCall { .. }) && (self.harmless)(e)
    }
}

/// True when evaluating `e` may change the array held in `place` or hand it
/// to code that may. A read leaves it alone: `place[i]` as a value, a
/// `READ_ONLY_ARRAY_METHODS` call on `place`, and `place` as the argument of
/// a function that only reads that parameter, when `place` is a local. Every
/// other mention counts (a mutating method, a method on an owner of a field
/// place such as `self.drop_last()`, an indirect closure call, a call taking a
/// closure/object/prefix, a capture, a bare read that may alias).
#[allow(clippy::too_many_arguments)]
fn expr_may_change_place(
    e: &HirExpr,
    place: &HirExpr,
    root: Option<usize>,
    ro: CallFacts<'_>,
    root_captured: bool,
    reaches: Option<&dyn Fn(TypeId, TypeId) -> bool>,
    is_builtin_container: Option<&dyn Fn(TypeId) -> bool>,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
) -> bool {
    if ro.is_harmless(e) {
        let mut children = Vec::new();
        expr_children(e, &mut children);
        return children.into_iter().any(|c| {
            !same_place(c, place)
                && expr_may_change_place(
                    c,
                    place,
                    root,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
        });
    }
    if same_place(e, place) {
        return true;
    }
    match &e.kind {
        // Reading a sibling field on an ancestor of a field place (`h.n` while
        // iterating `h.xs`) does not mutate `place`.
        HirExprKind::FieldAccess { receiver, .. } => {
            if is_place_prefix(receiver, place)
                && matches!(
                    receiver.kind,
                    HirExprKind::Local(_) | HirExprKind::Global(_) | HirExprKind::FieldAccess { .. }
                )
            {
                false
            } else {
                expr_may_change_place(
                    receiver,
                    place,
                    root,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
            }
        }
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if same_place(receiver, place) && READ_ONLY_ARRAY_METHODS.contains(&method.as_str()) => args.iter().any(|a| {
            expr_may_change_place(
                a,
                place,
                root,
                ro,
                root_captured,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
            )
        }),
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            if is_place_prefix(receiver, place) {
                return true;
            }
            let builtin_ro = is_builtin_container.is_some_and(|f| f(receiver.ty))
                && READ_ONLY_CONTAINER_METHODS.contains(&method.as_str());
            if !builtin_ro && is_indexed_element_of_place(receiver, place) {
                return true;
            }
            let has_owner = matches!(place.kind, HirExprKind::FieldAccess { .. })
                || is_shareable.is_some_and(|s| s(place.ty));
            if has_owner
                && !builtin_ro
                && (receiver.ty == TypeId::ANY
                    || place_owner_reachable(place, receiver.ty, reaches, is_shareable)
                    || target_writes_aliased_field_owner(receiver, place, reaches, is_shareable)
                    || args.iter().any(|a| {
                        a.ty == TypeId::ANY
                            || (!is_primitive(a.ty) && place_owner_reachable(place, a.ty, reaches, is_shareable))
                    })
                    || (is_builtin_container.map_or(false, |f| !f(receiver.ty))
                        && !is_primitive(receiver.ty)
                        && place_owner_global_reachable(place, global_reaches, is_shareable)))
            {
                return true;
            }
            if matches!(place.kind, HirExprKind::Global(_)) && !READ_ONLY_ARRAY_METHODS.contains(&method.as_str()) {
                return true;
            }
            if root_captured && !READ_ONLY_ARRAY_METHODS.contains(&method.as_str()) {
                return true;
            }
            expr_may_change_place(
                receiver,
                place,
                root,
                ro,
                root_captured,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
            ) || args.iter().any(|a| {
                is_place_prefix(a, place)
                    || expr_may_change_place(
                        a,
                        place,
                        root,
                        ro,
                        root_captured,
                        reaches,
                        is_builtin_container,
                        global_reaches,
                        is_shareable,
                    )
            })
        }
        HirExprKind::Index { receiver, index } if same_place(receiver, place) => expr_may_change_place(
            index,
            place,
            root,
            ro,
            root_captured,
            reaches,
            is_builtin_container,
            global_reaches,
            is_shareable,
        ),
        HirExprKind::Call { func, args } => {
            // An indirect / closure call (`f()`) can invoke a closure that
            // captured `place` or its owner without naming either in the body.
            let HirExprKind::Global(callee) = &func.kind else {
                return true;
            };
            if matches!(place.kind, HirExprKind::Global(_)) || root_captured {
                return true;
            }
            if matches!(callee.as_str(), "Some" | "Ok" | "Err") {
                return args.iter().any(|a| {
                    is_place_prefix(a, place)
                        || expr_may_change_place(
                            a,
                            place,
                            root,
                            ro,
                            root_captured,
                            reaches,
                            is_builtin_container,
                            global_reaches,
                            is_shareable,
                        )
                });
            }
            if place_owner_global_reachable(place, global_reaches, is_shareable) {
                return true;
            }
            // The callee reaches a caller's local only through its
            // parameter, unless another argument carries a second route to
            // the same array: a closure that captured it, an object that
            // holds it, the array again. So the shortcut needs a local place
            // and every other argument a scalar. A global, or a field, the
            // callee can change by name or through its owner.
            let reader_shortcut = |pos: usize| {
                matches!(place.kind, HirExprKind::Local(_))
                    && args.iter().enumerate().all(|(j, other)| j == pos || is_primitive(other.ty))
                    && (ro.reads_param_only)(callee, pos, args.len())
            };
            args.iter().enumerate().any(|(pos, a)| {
                if same_place(a, place) {
                    !reader_shortcut(pos)
                } else if is_indexed_element_of_place(a, place) && !is_primitive(a.ty) {
                    !(ro.reads_param_only)(callee, pos, args.len())
                } else {
                    is_place_prefix(a, place)
                        || !is_primitive(a.ty)
                        || expr_may_change_place(
                            a,
                            place,
                            root,
                            ro,
                            root_captured,
                            reaches,
                            is_builtin_container,
                            global_reaches,
                            is_shareable,
                        )
                }
            })
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_may_change_place_with_reaches(
                stmts,
                place,
                ro,
                root_captured,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
            )
        }
        // A closure that captures the place's root can reach the place.
        HirExprKind::Lambda { captures, .. } if root.is_some_and(|r| captures.contains(&r)) => true,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| {
                expr_may_change_place(
                    c,
                    place,
                    root,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
            })
        }
    }
}

/// True when running `stmts` may change the array held in the storage place
/// `place` (a local, a global or a field path on one), or hand it to code
/// that may: nested statement lists, block expressions and lambda bodies
/// included. False when `place` is not a place.
pub(super) fn stmts_may_change_place(stmts: &[HirStmt], place: &HirExpr, ro: CallFacts<'_>) -> bool {
    stmts_may_change_place_with_reaches(stmts, place, ro, false, None, None, None, None)
}

/// [`stmts_may_change_place`] with `root_captured` indicating whether `place`'s
/// root local was captured by a closure anywhere in the enclosing function.
pub(super) fn stmts_may_change_place_with_captures(
    stmts: &[HirStmt],
    place: &HirExpr,
    ro: CallFacts<'_>,
    root_captured: bool,
) -> bool {
    stmts_may_change_place_with_reaches(stmts, place, ro, root_captured, None, None, None, None)
}

/// [`stmts_may_change_place_with_captures`] with a type-reachability callback
/// so writes or mutating calls through another holder of the same or enclosing
/// owner type (e.g. `other.xs[1] = 9` or `third.poke()` while iterating `h.xs`)
/// also force an entry snapshot.
#[allow(clippy::too_many_arguments)]
pub(super) fn stmts_may_change_place_with_reaches(
    stmts: &[HirStmt],
    place: &HirExpr,
    ro: CallFacts<'_>,
    root_captured: bool,
    reaches: Option<&dyn Fn(TypeId, TypeId) -> bool>,
    is_builtin_container: Option<&dyn Fn(TypeId) -> bool>,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
) -> bool {
    if !matches!(
        place.kind,
        HirExprKind::Local(_) | HirExprKind::Global(_) | HirExprKind::FieldAccess { .. }
    ) {
        return false;
    }
    let root = place_root_local(place);
    stmts.iter().any(|stmt| match stmt {
        // Any mention in an assignment target writes the place or into it.
        // For a field place or shareable root, also count writes through an
        // aliased holder chain whose owner type matches or reaches an ancestor
        // owner of `place`.
        HirStmt::Assign { target, value } => {
            expr_mentions_place(target, place, root)
                || target_writes_aliased_field_owner(target, place, reaches, is_shareable)
                || expr_may_change_place(
                    value,
                    place,
                    root,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
        }
        // A nested loop over the same array reads it.
        HirStmt::For { iterable, body, .. } => {
            (!same_place(iterable, place)
                && expr_may_change_place(
                    iterable,
                    place,
                    root,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                ))
                || stmts_may_change_place_with_reaches(
                    body,
                    place,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
        }
        _ => {
            child_stmt_lists(stmt).into_iter().any(|list| {
                stmts_may_change_place_with_reaches(
                    list,
                    place,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
            }) || stmt_direct_exprs(stmt).into_iter().any(|e| {
                expr_may_change_place(
                    e,
                    place,
                    root,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
            })
        }
    })
}

/// Peel one transparent projection step (struct field, tuple get, or
/// option/enum unwrap) that stays within the same element value without
/// indexing a container.
fn peel_transparent_projection<'a>(e: &'a HirExpr) -> Option<&'a HirExpr> {
    match &e.kind {
        HirExprKind::FieldAccess { receiver, .. } => Some(receiver),
        HirExprKind::BuiltinCall { name, args }
            if !args.is_empty()
                && matches!(
                    name.as_str(),
                    "rt_tuple_get"
                        | "rt_unwrap_or_self"
                        | "rt_unwrap_or_trap"
                        | "rt_unwrap_or_value"
                        | "rt_enum_payload"
                ) =>
        {
            Some(&args[0])
        }
        HirExprKind::Call { func, args }
            if !args.is_empty()
                && matches!(
                    &func.kind,
                    HirExprKind::Global(name)
                        if matches!(
                            name.as_str(),
                            "rt_tuple_get"
                                | "rt_unwrap_or_self"
                                | "rt_unwrap_or_trap"
                                | "rt_unwrap_or_value"
                                | "rt_enum_payload"
                        )
                ) =>
        {
            Some(&args[0])
        }
        HirExprKind::MethodCall { receiver, method, .. }
            if matches!(method.as_str(), "unwrap" | "unwrap_or" | "unwrap_or_else") =>
        {
            Some(receiver)
        }
        _ => None,
    }
}

/// Peel one container slot-indexing step (`arr[i]`, `arr.first()`,
/// `arr.last()`, `arr.get(i)`), returning the indexed container expression.
fn peel_slot_access<'a>(e: &'a HirExpr) -> Option<&'a HirExpr> {
    match &e.kind {
        HirExprKind::Index { receiver, .. } => Some(receiver),
        HirExprKind::MethodCall { receiver, method, .. }
            if matches!(method.as_str(), "first" | "last" | "get") =>
        {
            Some(receiver)
        }
        _ => None,
    }
}

/// True when `e` is a projection strictly inside an element of `place`
/// (e.g. `rows[1]`, `ps[0].data`, `qs[0].rows[1]`, `list.items[1]`,
/// `pairs[1].1`, `rows.last()`, `rows.first().unwrap()`).
fn is_indexed_element_of_place(mut e: &HirExpr, place: &HirExpr) -> bool {
    let mut saw_index = false;
    loop {
        if let Some(receiver) = peel_transparent_projection(e) {
            if saw_index && same_place(receiver, place) {
                return true;
            }
            e = receiver;
        } else if let Some(receiver) = peel_slot_access(e) {
            if same_place(receiver, place) {
                return true;
            }
            saw_index = true;
            e = receiver;
        } else {
            return false;
        }
    }
}

fn expr_contains_index(mut e: &HirExpr) -> bool {
    loop {
        if peel_slot_access(e).is_some() {
            return true;
        }
        if let Some(receiver) = peel_transparent_projection(e) {
            e = receiver;
        } else {
            return false;
        }
    }
}

fn place_is_global_rooted(mut e: &HirExpr) -> bool {
    loop {
        if matches!(e.kind, HirExprKind::Global(_)) {
            return true;
        }
        if let Some(receiver) = peel_transparent_projection(e).or_else(|| peel_slot_access(e)) {
            e = receiver;
        } else {
            return false;
        }
    }
}

/// True when `target` writes into a container strictly inside an element of
/// `place` (e.g. `rows[1][0] = 9`, `ps[0].data[0] = 9`, `rows[1][0].x = 5`,
/// `other.rows[1][0] = 9`, `other.ps[0].data[0] = 9`, `pairs[1].1[0] = 9`,
/// `rows.last().unwrap()[0] = 9`), NOT an outer slot overwrite
/// (`rows[1] = [9]`, `other.rows[1] = [9]`) and NOT a plain scalar/struct
/// field write on an element (`ps[0].n = 5`, `ps[0].inner.n = 5`).
#[allow(clippy::too_many_arguments)]
fn target_writes_inner_container(
    mut target: &HirExpr,
    place: &HirExpr,
    pattern_local: Option<usize>,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
    global_hits: bool,
) -> bool {
    if pattern_local.is_some() && place_storage_root(target).and_then(place_root_local) == pattern_local {
        return false;
    }
    while let Some(receiver) = peel_transparent_projection(target) {
        target = receiver;
    }
    let Some(receiver) = peel_slot_access(target) else {
        return false;
    };
    if is_indexed_element_of_place(receiver, place) {
        return true;
    }
    expr_contains_index(receiver)
        && (target_writes_aliased_field_owner(receiver, place, Some(reaches), is_shareable)
            || (global_hits && place_is_global_rooted(receiver)))
}

/// True when `stmts` may mutate a mutable container strictly inside an element
/// of `place` (for example `rows[1].push(5)`, `rows[1][0] = 9`,
/// `ps[0].data.push(5)`, `other.rows[1].push(5)`, `other.ps[0].data.push(5)`,
/// `third.poke()`, or a mutating call/closure). Outer-only mutations
/// (`rows.push([9])`, `rows.pop()`, `rows[1] = [9]`) and scalar-field writes on
/// elements (`ps[0].n = 5`) return `false` so those stay on shallow / struct-
/// only snapshots.
#[allow(clippy::too_many_arguments)]
pub(super) fn stmts_may_write_inner_container(
    stmts: &[HirStmt],
    root_body: &[HirStmt],
    place: &HirExpr,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    ro: CallFacts<'_>,
    root_captured: bool,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_builtin_container: &dyn Fn(TypeId) -> bool,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
) -> bool {
    if !matches!(
        place.kind,
        HirExprKind::Local(_) | HirExprKind::Global(_) | HirExprKind::FieldAccess { .. }
    ) {
        return false;
    }
    let root = place_root_local(place);
    let global_hits = matches!(place.kind, HirExprKind::Global(_))
        || global_reaches.is_some_and(|gr| gr(element_ty))
        || place_owner_global_reachable(place, global_reaches, is_shareable);
    stmts.iter().any(|stmt| match stmt {
        HirStmt::Assign { target, value } => {
            target_writes_inner_container(target, place, pattern_local, reaches, is_shareable, global_hits)
                || expr_may_write_inner_container(
                    target,
                    root_body,
                    place,
                    root,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                )
                || expr_may_write_inner_container(
                    value,
                    root_body,
                    place,
                    root,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                )
        }
        _ => {
            child_stmt_lists(stmt).into_iter().any(|list| {
                stmts_may_write_inner_container(
                    list,
                    root_body,
                    place,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                )
            }) || stmt_direct_exprs(stmt).into_iter().any(|e| {
                expr_may_write_inner_container(
                    e,
                    root_body,
                    place,
                    root,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                )
            })
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn expr_may_write_inner_container(
    e: &HirExpr,
    root_body: &[HirStmt],
    place: &HirExpr,
    root: Option<usize>,
    element_ty: TypeId,
    pattern_local: Option<usize>,
    ro: CallFacts<'_>,
    root_captured: bool,
    reaches: &dyn Fn(TypeId, TypeId) -> bool,
    is_builtin_container: &dyn Fn(TypeId) -> bool,
    global_reaches: Option<&dyn Fn(TypeId) -> bool>,
    is_shareable: Option<&dyn Fn(TypeId) -> bool>,
    global_hits: bool,
) -> bool {
    if ro.is_harmless(e) {
        let mut children = Vec::new();
        expr_children(e, &mut children);
        return children.into_iter().any(|c| {
            expr_may_write_inner_container(
                c,
                root_body,
                place,
                root,
                element_ty,
                pattern_local,
                ro,
                root_captured,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
                global_hits,
            )
        });
    }
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            let builtin_ro =
                is_builtin_container(receiver.ty) && READ_ONLY_CONTAINER_METHODS.contains(&method.as_str());
            if !builtin_ro {
                let recv_is_loop_var = pattern_local.is_some()
                    && place_storage_root(receiver).and_then(place_root_local) == pattern_local;
                if !recv_is_loop_var && is_indexed_element_of_place(receiver, place) {
                    return true;
                }
                if !recv_is_loop_var
                    && expr_contains_index(receiver)
                    && (target_writes_aliased_field_owner(receiver, place, Some(reaches), is_shareable)
                        || (global_hits && place_is_global_rooted(receiver)))
                {
                    return true;
                }
                if !is_builtin_container(receiver.ty) && !is_primitive(receiver.ty) {
                    if is_place_prefix(receiver, place) {
                        return true;
                    }
                    if !recv_is_loop_var
                        && (receiver.ty == TypeId::ANY
                            || types_may_alias_struct(receiver.ty, element_ty, reaches)
                            || place_owner_reachable(place, receiver.ty, Some(reaches), is_shareable)
                            || global_hits
                            || root_captured
                            || matches!(place.kind, HirExprKind::Global(_)))
                    {
                        return true;
                    }
                    if args.iter().any(|a| {
                        let is_loop_var =
                            pattern_local.is_some_and(|p| matches!(a.kind, HirExprKind::Local(l) if l == p));
                        !is_loop_var
                            && !is_primitive(a.ty)
                            && (types_may_alias_struct(a.ty, element_ty, reaches)
                                || place_owner_reachable(place, a.ty, Some(reaches), is_shareable))
                    }) {
                        return true;
                    }
                }
            }
            expr_may_write_inner_container(
                receiver,
                root_body,
                place,
                root,
                element_ty,
                pattern_local,
                ro,
                root_captured,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
                global_hits,
            ) || args.iter().any(|a| {
                expr_may_write_inner_container(
                    a,
                    root_body,
                    place,
                    root,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                )
            })
        }
        HirExprKind::Call { func, args } => {
            match &func.kind {
                HirExprKind::Global(callee) => {
                    if !matches!(callee.as_str(), "Some" | "Ok" | "Err") {
                        if matches!(place.kind, HirExprKind::Global(_))
                            || root_captured
                            || place_owner_global_reachable(place, global_reaches, is_shareable)
                        {
                            return true;
                        }
                        if args.iter().enumerate().any(|(pos, a)| {
                            let is_loop_var =
                                pattern_local.is_some_and(|p| matches!(a.kind, HirExprKind::Local(l) if l == p));
                            if is_loop_var {
                                return false;
                            }
                            if is_place_prefix(a, place) {
                                return true;
                            }
                            !is_primitive(a.ty)
                                && !(ro.reads_param_only)(callee, pos, args.len())
                                && (same_place(a, place)
                                    || is_indexed_element_of_place(a, place)
                                    || types_may_alias_struct(a.ty, element_ty, reaches)
                                    || place_owner_reachable(place, a.ty, Some(reaches), is_shareable))
                        }) {
                            return true;
                        }
                    }
                }
                HirExprKind::Local(f_idx) if local_is_pure_body_lambda(root_body, *f_idx) => {}
                _ => return true,
            }
            args.iter().any(|a| {
                expr_may_write_inner_container(
                    a,
                    root_body,
                    place,
                    root,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                )
            })
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_may_write_inner_container(
                stmts,
                root_body,
                place,
                element_ty,
                pattern_local,
                ro,
                root_captured,
                reaches,
                is_builtin_container,
                global_reaches,
                is_shareable,
            )
        }
        HirExprKind::Lambda { captures, .. } if root.is_some_and(|r| captures.contains(&r)) => true,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| {
                expr_may_write_inner_container(
                    c,
                    root_body,
                    place,
                    root,
                    element_ty,
                    pattern_local,
                    ro,
                    root_captured,
                    reaches,
                    is_builtin_container,
                    global_reaches,
                    is_shareable,
                    global_hits,
                )
            })
        }
    }
}

pub(super) fn place_root_local_pub(e: &HirExpr) -> Option<usize> {
    place_root_local(e)
}

/// For every function in `summary` (free functions whose array parameters
/// are only borrowed, with the dispatch caveats that summary already
/// excludes): which of those parameters the body only READS. A borrowed
/// parameter may still be written through indexing or `push`; a read-only one
/// is not, so a caller iterating that array need not copy it first.
///
/// Greatest fixpoint: every borrowed parameter starts read-only and loses the
/// mark when its body may change it, where handing it to another function
/// counts as a read only while that function's parameter still holds the
/// mark. Recursion therefore does not disqualify a function by itself.
pub(super) fn compute_read_only_params(
    functions: &[HirFunction],
    summary: &BorrowSummary,
) -> HashMap<String, Vec<bool>> {
    let mut table: HashMap<String, Vec<bool>> = summary
        .params
        .iter()
        .map(|(name, params)| (name.clone(), params.iter().map(Option::is_some).collect()))
        .collect();
    loop {
        let mut next = table.clone();
        for func in functions {
            let Some(marks) = next.get_mut(&func.name) else {
                continue;
            };
            if marks.len() != func.params.len() {
                marks.iter_mut().for_each(|m| *m = false);
                continue;
            }
            for (pos, mark) in marks.iter_mut().enumerate() {
                if !*mark {
                    continue;
                }
                // Every other parameter must be declared a scalar: a closure
                // or an object parameter can carry a second route to the
                // same array (it captured it, or holds it), and an untyped
                // one can be either.
                let others_scalar = func
                    .params
                    .iter()
                    .enumerate()
                    .all(|(j, other)| j == pos || is_primitive(other.ty));
                if !others_scalar {
                    *mark = false;
                    continue;
                }
                let place = HirExpr {
                    kind: HirExprKind::Local(pos),
                    ty: func.params[pos].ty,
                };
                let ro = |name: &str, p: usize, nargs: usize| {
                    table
                        .get(name)
                        .is_some_and(|m| m.len() == nargs && m.get(p).copied().unwrap_or(false))
                };
                if stmts_may_change_place(&func.body, &place, CallFacts::reads_only(&ro)) {
                    *mark = false;
                }
            }
        }
        if next == table {
            return table;
        }
        table = next;
    }
}

/// `obj.f = Local(o)` field store of an array value: the hand-over candidate.
fn field_store_source(a: &Analysis<'_>, target: &HirExpr, value: &HirExpr) -> Option<usize> {
    match (&target.kind, &value.kind) {
        (HirExprKind::FieldAccess { .. }, HirExprKind::Local(o))
            if (a.is_array(value.ty) || a.is_array(a.local_ty(*o)) || a.is_array(target.ty))
                && a.handed_over.contains(o) =>
        {
            Some(*o)
        }
        _ => None,
    }
}

/// True when a struct-literal array argument hands the struct a buffer no
/// other live binding holds. Struct literals never copy (base behaviour), so
/// that is only a fresh literal, or a `var` local in an array slot that is
/// handed over because every struct-literal use of it is proven dead
/// (`handed_over`, see `compute_array_move_sites`).
///
/// Everything else -- a LIVE `var`, projections (`st.data`), parameters,
/// `val`s, globals, index places, and any local in an `Any`/generic slot --
/// shares its buffer with the struct, which therefore is NOT uniquely owned.
/// Copying those instead was measured and rejected: with no release
/// mechanism it re-creates the leak this pass removes (128 KiB zstd decode
/// 280 MB -> 2.0 GB via `S(data: st.data, ...)`; a reused `b` in
/// `st = S(buf: b, n: i)` 39 MB -> 2.46 GB at n=65536).
fn struct_arg_gets_private_buffer(kind: &HirExprKind, array_slot: bool, handed_over: &HashSet<usize>) -> bool {
    match kind {
        HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_) => true,
        HirExprKind::Local(idx) => array_slot && handed_over.contains(idx),
        _ => false,
    }
}

/// Builtin array methods that neither store nor return their receiver.
const NON_ESCAPING_ARRAY_METHODS: &[&str] = &[
    "len", "size", "is_empty", "push", "pop", "get", "contains", "first", "last", "clear", "insert", "remove", "set",
    "index_of",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    /// The value may become a second holder.
    Bare,
    /// The expression is a statement; its result is discarded.
    Stmt,
    /// Receiver of a non-escaping builtin array method.
    MethodRecv,
    /// Base of an index or field projection.
    ProjectionBase,
    /// Array place initializer of a `Let` (copied or moved).
    PlaceInit,
    /// `var`-local array argument of a struct literal (handed over).
    StructArg,
    /// The function's result. The holder dies with the frame, and any later
    /// statement that could observe a moved buffer is unreachable.
    Return,
}

struct Analysis<'a> {
    registry: &'a TypeRegistry,
    /// `@inject` functions: a struct literal of a type with an `@inject`
    /// `new` lowers to a constructor CALL (`lowering_expr_struct.rs`), which
    /// skips the struct-literal copy entirely.
    inject_functions: &'a HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    type_value_kinds: &'a HashMap<String, bool>,
    nparams: usize,
    local_tys: Vec<TypeId>,
    disqualified: HashSet<usize>,
    let_counts: HashMap<usize, usize>,
    struct_arg_counts: HashMap<usize, usize>,
    /// Field-store hand-over uses per local; also counted in
    /// `struct_arg_counts` so the fixpoint requires each to be proven.
    field_store_counts: HashMap<usize, usize>,
    /// Locals mentioned anywhere inside a lambda/generator/future/actor body.
    closure_locals: HashSet<usize>,
    /// `var` locals assumed handed over at their struct-literal uses this
    /// round (see the fixpoint in `compute_array_move_sites`).
    handed_over: HashSet<usize>,
    /// Locals that may NOT release replaced array-field buffers. A struct
    /// local qualifies only when (1) every write to it is a struct literal
    /// giving each array-typed field a private buffer (fresh literal or a
    /// handed-over `var`), (2) every store to one of its array fields is a
    /// fresh literal, a handed-over local, or a place (which lowering copies),
    /// and (3) it and its non-primitive fields are never read in a context
    /// that can create a second holder (call/struct argument, plain assign,
    /// method receiver, capture, ...). Under those rules the field's buffer is
    /// reachable from the field alone, so freeing it on overwrite is exact.
    release_bad: HashSet<usize>,
    /// Exact HIR expression addresses that lowering will snapshot.
    copies: Option<&'a HashSet<usize>>,
    snapshot_holders: HashSet<usize>,
    /// Per field-release candidate, the buffers inside inline nested
    /// value-struct literals that EVERY write created (`inline_owned`),
    /// met across writes. Only consulted for `snapshot_holders`.
    nested_owned: HashMap<usize, Vec<super::object_borrow::OwnedField>>,
    /// Roots of a nested non-primitive place read (`o.s.buf`) that may
    /// become a second holder: their `nested_owned` buffers stay unreleased.
    nested_read_roots: HashSet<usize>,
    /// Holders whose only snapshot evidence is inside a nested literal. Kept
    /// apart from `snapshot_holders` so they keep the direct field-store
    /// release path (`field_release_structs`) they had before.
    nested_snapshot_holders: HashSet<usize>,
    /// A direct field write needs the separate field-store ownership proof.
    field_mutations: HashSet<usize>,
    poisoned: bool,
    /// Function directly calls transient-scope or session-heap lifecycle
    /// helpers (`is_transient_scope_call`). Unlike `poisoned` (`defer`,
    /// generators, futures, actors, `yield`, `await`), block-local object
    /// releases guarded by `rt_object_unscoped` / `rt_object_release_ok` remain
    /// sound; array/string/field/move passes stay disabled.
    has_transient_scope: bool,
    /// S2: which free-function parameters only borrow their array argument.
    /// `None` (every lane but the JIT) disqualifies any call argument.
    borrow: Option<&'a BorrowSummary>,
    /// Todo 878: `BorrowSummary::span_source_lend` of the unit; `false` on
    /// every lane but the JIT.
    span_lend: bool,
    /// Todo 1125: lambda locals whose every call returns a fresh string
    /// (`fresh_text_lambda_locals`); release mode only, else empty.
    text_lambdas: HashSet<usize>,
}

/// Names under which a co-compiled function would share an array receiver's
/// `.write_span(..)`: a method declared on the array type, or a free
/// function of that name. Defensive: with one present the lend is not
/// admitted at all, whatever the call would bind to.
fn user_array_write_span(name: &str) -> bool {
    matches!(name, "write_span" | "Array.write_span" | "array.write_span")
}

/// S2 callee summary: free functions whose array parameters are only
/// BORROWED -- read or written through scalar indexing, measured with `len`,
/// or passed on to another borrowing parameter -- so the callee leaves no
/// second holder behind and a caller may still release its private buffer.
///
/// Keyed by the bare function name. A name is present only when EVERY
/// co-compiled definition of it qualifies with the same arity and parameter
/// types: a direct call may bind to any of them (`$dupN` overload
/// resolution, last-write-wins for identical signatures).
#[derive(Debug, Default, Clone)]
pub(crate) struct BorrowSummary {
    /// Unique ordinary unary [i64] functions whose only action is a literal
    /// indexed write. Keep the parameter type for structural matching.
    indexed_leaf_writers: HashMap<String, TypeId>,
    /// `Some(elem)` at a position: every definition declares that parameter
    /// as an array of the scalar type `elem` and only borrows it. Keyed by
    /// element because each `[T]` annotation registers its own `TypeId`.
    params: HashMap<String, Vec<Option<TypeId>>>,
    /// Todo 878: the same verdict for statically bound `T.m` methods
    /// (`self` at 0), keyed like `object_borrow::receiver_method_key`. Kept
    /// apart from `params` so `contains` (direct calls) is unchanged. Only a
    /// caller's own local is lent here, and lowering confirms that call
    /// (`MirLowerer::check_array_method_lend`); a summarized body never
    /// passes a borrowed parameter on to a method.
    method_params: HashMap<String, Vec<Option<TypeId>>>,
    /// S3: free functions whose every result is a FRESH array of the scalar
    /// element type recorded here -- a literal or repeat, a local holding one
    /// that no other name can reach, or the result of another such function.
    /// The caller is the buffer's only holder. Same eligibility as `params`.
    fresh_returns: HashMap<String, TypeId>,
    /// Todo 1125: free functions declared `-> text` whose every result is a
    /// string the caller is the only holder of (`compute_fresh_texts`): a
    /// fresh string (`is_fresh_string_expr`), an interned literal (shared,
    /// so `rt_string_free` refuses it), a uniquely held accumulator local
    /// (`string_overwrite_locals`), or the result of another such function.
    /// Same eligibility as `fresh_returns`. Lowering confirms each call came
    /// out of the plain `MirInst::Call` arm (`fresh_text_call_regs`).
    fresh_texts: HashSet<String>,
    /// Todo 1125: free functions whose `text` parameter at a position is
    /// only READ by every co-compiled definition (`compute_text_borrows`):
    /// no binding, field, container, closure, result or keeping callee can
    /// hold the string once the call returns, so a caller may free a fresh
    /// argument right after it.
    text_params: HashMap<String, Vec<bool>>,
    /// The `m` of every `T.m` in `fresh_texts`: a cheap pre-check before a
    /// receiver's `T.m` key is built (`is_fresh_text_expr`).
    fresh_text_methods: HashSet<String>,
    /// Todo 1125: names a co-compiled function may take over from a builtin
    /// (`shadows`). Set for every module, whatever the lane.
    co_compiled: HashSet<String>,
    erased_operator_shadow: bool,
    /// Todo 611: functions and `T.m` methods whose struct/class parameter
    /// at a position is only borrowed (`object_borrow::compute_object_borrows`).
    /// Kept apart from `params`: no array verdict and no `contains` answer
    /// depends on it.
    obj_params: HashMap<String, Vec<Option<TypeId>>>,
    /// Todo 611: class factories whose every result is a fresh block of the
    /// recorded type (`object_borrow::compute_fresh_objects`). Not part of
    /// `contains`: a call that does not lower plain is simply not released.
    fresh_objects: HashMap<String, TypeId>,
    /// Functions whose untyped (`TypeId::ANY`) parameter at `pos` is proven
    /// never to escape, so a fresh `BoxFloat` created solely for that argument
    /// may be released via `rt_float_release_fresh` right after the call.
    non_escaping_any_params: HashMap<String, Vec<bool>>,
    /// See [`compute_answered_params`].
    answered_params: HashMap<String, Vec<bool>>,
    /// See [`compute_option_answered_params`].
    option_answered_params: HashMap<String, Vec<bool>>,
    /// Functions whose typed `f64?`/`f32?` (or `ANY`) parameter at `pos` is
    /// proven never to escape, so an inline local's hidden `$word` box may be
    /// reclaimed via `rt_float_option_release_word` on overwrite/exit.
    non_escaping_float_opt_params: HashMap<String, Vec<bool>>,
    /// Which borrowed array parameters (`params`) the body only reads
    /// (`compute_read_only_params`). Empty until `set_read_only_params`.
    read_only: HashMap<String, Vec<bool>>,
    /// Todo 611: for a borrowed object parameter (name, position), the
    /// top-level fields whose value the body or a callee it lends to may
    /// hold or replace (`object_borrow::compute_field_dirty`). No entry:
    /// every field counts as held.
    obj_field_dirty: HashMap<(String, usize), HashSet<usize>>,
    /// Todo 611: the fields a fresh-object factory fills with fresh values
    /// nothing else holds (`object_borrow::compute_fresh_owned`).
    fresh_owned: HashMap<String, Vec<super::object_borrow::OwnedField>>,
    /// Todo 878: `dst.write_span(src, ..)` on an array receiver reaches the
    /// builtin (`rt_array_write_span`), which copies out of `src` and keeps
    /// no reference to it: no co-compiled function is one
    /// `user_array_write_span` names.
    span_source_lend: bool,
    /// Bug seed_jit_list_stored_through_parameter_never_frees_old_list_2026-12-25:
    /// Free functions whose `mut`/`&mut` struct/class parameter at `pos` is
    /// proven by whole-module caller analysis to receive only uniquely-owned
    /// holder locals (never shallow-copied/aliased/escaped), so `r.xs = ys`
    /// inside the callee may `rt_array_free` the replaced scalar-element array
    /// buffer safely without UAF.
    holder_mut_field_release: HashMap<String, Vec<bool>>,
    /// Scalar-array parameters of `holder_mut_field_release` functions whose
    /// only uses are `r.xs = ys` stores into a proven holder parameter (which
    /// always copy via `rt_array_copy`) or forwarding to another such parameter.
    /// Allows callers passing a fresh inline temporary (`by_ref(a, make_xs(i))`)
    /// to free that temporary right after the call without broadening general
    /// `param_borrows`.
    holder_mut_copied_array_args: HashMap<String, Vec<Option<TypeId>>>,
}

/// The caller has proved a unique unary function borrowing an i64 array.
/// No argument forwarding, additional operations or nested calls qualify.
fn literal_index_store(def: &HirFunction) -> bool {
    let [HirStmt::Assign { target, value }] = def.body.as_slice() else {
        return false;
    };
    let HirExprKind::Index { receiver, index } = &target.kind else {
        return false;
    };
    matches!(receiver.kind, HirExprKind::Local(0))
        && receiver.ty == def.params[0].ty
        && matches!(index.kind, HirExprKind::Integer(_))
        && matches!(value.kind, HirExprKind::Integer(_))
}

impl BorrowSummary {
    /// Todo 878: see the field. Lowering confirms each admitted call
    /// (`MirLowerer::check_array_method_lend`).
    pub(crate) fn span_source_lend(&self) -> bool {
        self.span_source_lend
    }

    /// A name whose definitions were analysed: lowering must not redirect a
    /// call to it to any other body.
    pub(crate) fn contains(&self, name: &str) -> bool {
        self.params.contains_key(name) || self.fresh_returns.contains_key(name)
    }

    /// Element type of the fresh scalar array every call to `name` returns.
    pub(crate) fn returns_fresh(&self, name: &str) -> Option<TypeId> {
        self.fresh_returns.get(name).copied()
    }

    /// Todo 1125: every call to `name` returns a string only the caller holds.
    pub(crate) fn returns_fresh_text(&self, name: &str) -> bool {
        self.fresh_texts.contains(name)
    }

    /// Todo 1125: record the names co-compiled functions could take over:
    /// every free function's name (HIR lowers `dprint(s)` to a BuiltinCall
    /// even when the module defines `dprint`, and the JIT then binds the
    /// user body) and the `m` of every `text.m` / `str.m` / `String.m` /
    /// `string.m` (a text receiver's `s.m()` may bind to it).
    pub(crate) fn set_co_compiled(&mut self, functions: &[HirFunction]) {
        self.co_compiled = co_compiled_names(functions);
        self.erased_operator_shadow = crate::mir::ERASED_FLOAT_OPERATORS.iter().any(|name| self.shadows(name));
    }

    pub(crate) fn erased_operators_unshadowed(&self) -> bool {
        !self.erased_operator_shadow
    }

    /// Todo 1125: a builtin or text-method `name` some co-compiled function
    /// could be what a call binds to, so the call is not a known pure read.
    pub(crate) fn shadows(&self, name: &str) -> bool {
        self.co_compiled.contains(name)
    }

    /// Todo 1125: a co-compiled function could take over a fresh-text builtin
    /// method, its runtime function, or (for `substring`) the
    /// `rt_slice_text_bytes` entry it replaces in the JIT release lane.
    pub(crate) fn shadows_fresh_text_method(&self, method: &str) -> bool {
        self.shadows(method)
            || fresh_text_method_runtime(method).is_some_and(|rt| self.shadows(rt))
            || (method == "substring" && self.shadows("rt_slice_text_bytes"))
    }

    /// Todo 1125: every definition of the free function `name` takes `nargs`
    /// arguments and only reads the text it is given at `pos`.
    pub(crate) fn text_param_borrows(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.text_params
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    /// True when `pos` of `name` (`nargs` params) is a `mut`/`&mut` struct/class
    /// parameter whose callers are all proven to pass uniquely-owned holders,
    /// allowing `r.xs = ys` inside `name` to free the replaced scalar array.
    pub(crate) fn holder_mut_field_release(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.holder_mut_field_release
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    /// True when `pos` of `name` (`nargs` params) is a scalar-array parameter
    /// of a `holder_mut_field_release` function whose every use copies it into
    /// a proven holder field (or forwards to another such parameter), so an
    /// inline fresh-array temporary passed here dies with the call.
    pub(crate) fn holder_mut_copied_array_arg(&self, name: &str, pos: usize, nargs: usize, elem: TypeId) -> bool {
        self.holder_mut_copied_array_args
            .get(name)
            .is_some_and(|params| params.len() == nargs && params.get(pos) == Some(&Some(elem)))
    }

    /// Todo 1125: some text parameter of `name` was summarized as borrowed,
    /// so a call must reach `name`'s own body.
    pub(crate) fn has_text_borrows(&self, name: &str) -> bool {
        self.text_params.contains_key(name)
    }

    /// Todo 611: parameter `pos` of every definition of `name` (a function, or
    /// a `T.m` method with `self` at 0) is a struct/class of exactly `ty` that
    /// the body only borrows.
    pub(crate) fn object_param_borrows(&self, name: &str, pos: usize, nargs: usize, ty: TypeId) -> bool {
        super::object_borrow::borrows(&self.obj_params, name, pos, nargs, ty)
    }

    /// Class type of the fresh block every call to `name` returns (todo 611).
    pub(crate) fn returns_fresh_object(&self, name: &str) -> Option<TypeId> {
        self.fresh_objects.get(name).copied()
    }

    /// Every definition of the free function `name` takes `nargs` arguments
    /// and only reads the array it is given at `pos`.
    pub(crate) fn reads_param_only(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.read_only
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    pub(crate) fn set_read_only_params(&mut self, read_only: HashMap<String, Vec<bool>>) {
        self.read_only = read_only;
    }

    pub(crate) fn any_param_non_escaping(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.non_escaping_any_params
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    pub(crate) fn set_non_escaping_any_params(&mut self, table: HashMap<String, Vec<bool>>) {
        self.non_escaping_any_params = table;
    }

    pub(crate) fn param_only_answered(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.answered_params
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    pub(crate) fn set_answered_params(&mut self, table: HashMap<String, Vec<bool>>) {
        self.answered_params = table;
    }

    pub(crate) fn option_param_only_answered(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.option_answered_params
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    pub(crate) fn set_option_answered_params(&mut self, table: HashMap<String, Vec<bool>>) {
        self.option_answered_params = table;
    }

    pub(crate) fn float_opt_param_non_escaping(&self, name: &str, pos: usize, nargs: usize) -> bool {
        self.non_escaping_float_opt_params
            .get(name)
            .is_some_and(|marks| marks.len() == nargs && marks.get(pos).copied().unwrap_or(false))
    }

    pub(crate) fn set_non_escaping_float_opt_params(&mut self, table: HashMap<String, Vec<bool>>) {
        self.non_escaping_float_opt_params = table;
    }

    pub(crate) fn set_fresh_objects(&mut self, fresh: HashMap<String, TypeId>) {
        self.fresh_objects = fresh;
    }

    /// Every class factory with its fresh result type (todo 611).
    pub(crate) fn fresh_objects(&self) -> &HashMap<String, TypeId> {
        &self.fresh_objects
    }

    /// Todo 611: fields parameter `pos` of `name` may hold or replace, when
    /// that parameter is a borrowed object of exactly `ty`. `None`: unknown.
    pub(crate) fn object_param_field_dirty(
        &self,
        name: &str,
        pos: usize,
        nargs: usize,
        ty: TypeId,
    ) -> Option<&HashSet<usize>> {
        if !self.object_param_borrows(name, pos, nargs, ty) {
            return None;
        }
        self.obj_field_dirty.get(&(name.to_string(), pos))
    }

    /// Todo 611: fields every result of fresh factory `name` owns.
    pub(crate) fn fresh_object_owned_fields(&self, name: &str) -> &[super::object_borrow::OwnedField] {
        self.fresh_owned.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    pub(crate) fn set_fresh_owned(&mut self, owned: HashMap<String, Vec<super::object_borrow::OwnedField>>) {
        self.fresh_owned = owned;
    }

    /// Borrowed object parameter positions of `name` (todo 611).
    pub(crate) fn object_params_of(&self, name: &str) -> Option<&[Option<TypeId>]> {
        self.obj_params.get(name).map(Vec::as_slice)
    }

    pub(super) fn indexed_leaf_writer(&self, name: &str, ty: TypeId, registry: &TypeRegistry) -> bool {
        // Each [i64] annotation gets a fresh TypeId. Only accept ordinary
        // unsized arrays on both sides, without coercions or alias fallback.
        let ordinary = |id| matches!(registry.get(id), Some(HirType::Array { element: TypeId::I64, size: None }));
        self.indexed_leaf_writers.get(name).is_some_and(|&param| {
            ordinary(param) && ordinary(ty) && self.param_borrows(name, 0, 1, TypeId::I64)
        })
    }

    pub(crate) fn param_borrows(&self, name: &str, pos: usize, nargs: usize, elem: TypeId) -> bool {
        self.params
            .get(name)
            .is_some_and(|params| params.len() == nargs && params.get(pos) == Some(&Some(elem)))
    }

    /// Todo 878: argument `pos` (`self` at 0) of every definition of the
    /// statically bound method `T.m` is an array of `elem` it only borrows.
    /// Asked only for a `recv.m(..)` lend, never for a direct call: a direct
    /// `Global("T.m")` call is not confirmed by lowering (`contains`).
    pub(crate) fn method_param_borrows(&self, key: &str, pos: usize, nargs: usize, elem: TypeId) -> bool {
        self.method_params
            .get(key)
            .is_some_and(|params| params.len() == nargs && params.get(pos) == Some(&Some(elem)))
    }
}

/// Names a direct call can only reach through the plain `MirInst::Call`
/// path of `lower_call_expr`: no method/enum qualification, no `$dupN`
/// spelling, no option/result constructor.
pub(super) fn borrow_summary_name_ok(name: &str) -> bool {
    !name.contains(['.', ':', '$']) && !matches!(name, "Some" | "None" | "Ok" | "Err")
}

/// A definition whose call is an ordinary synchronous call of exactly this
/// body: not generic (never specialized), no injected parameters, no
/// suspension, no contract or attribute that could wrap or defer it (the
/// flatten-owner marker only records which module an import came from).
pub(super) fn borrow_summary_def_ok(func: &HirFunction) -> bool {
    borrow_summary_def_ok_with(func, &|_| false)
}

/// [`borrow_summary_def_ok`], also admitting the attributes `extra_attr_ok`
/// accepts (directives that never wrap or defer a call).
pub(super) fn borrow_summary_def_ok_with(func: &HirFunction, extra_attr_ok: &dyn Fn(&str) -> bool) -> bool {
    borrow_def_ok_with(func, false, extra_attr_ok)
}

fn borrow_def_ok_with(func: &HirFunction, generic_ok: bool, extra_attr_ok: &dyn Fn(&str) -> bool) -> bool {
    (generic_ok || (func.generic_params.is_empty() && func.generic_bounds.is_empty()))
        && !func.inject
        && !func.has_suspension
        && !func.is_ghost
        && func.contract.is_none()
        && func
            .attributes
            .iter()
            .all(|attr| attr.starts_with("__simple_flatten_module_owner__=") || extra_attr_ok(attr))
        && func.effects.is_empty()
        && !is_module_init_function(&func.name)
        && func.params.iter().all(|p| !p.inject)
}

const WFFI_CALL_I64: &str = "spl_wffi_call_i64";

/// Build the S2 callee summary for one co-compiled module. `excluded` names
/// the functions lowering may dispatch some other way (externs, function
/// values, compatibility aliases).
pub(crate) fn compute_borrow_summary(
    functions: &[HirFunction],
    registry: Option<&TypeRegistry>,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    excluded: &dyn Fn(&str) -> bool,
    method_static: &dyn Fn(&str, &str, usize) -> bool,
) -> BorrowSummary {
    let mut summary = BorrowSummary::default();
    let Some(registry) = registry else {
        return summary;
    };
    let scalar_array = |ty: TypeId| match registry.get(ty) {
        Some(HirType::Array { element, .. }) if is_release_scalar(*element) => Some(*element),
        _ => None,
    };
    let span_lend = !functions.iter().any(|f| user_array_write_span(&f.name));
    summary.span_source_lend = span_lend;
    summary.set_co_compiled(functions);
    let mut order: Vec<&str> = Vec::new();
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        let defs = by_name.entry(func.name.as_str()).or_default();
        if defs.is_empty() {
            order.push(func.name.as_str());
        }
        defs.push(func);
    }
    // (function, parameter) -> the calls it passes that parameter on to.
    let mut deps: HashMap<(&str, usize), Vec<(String, usize, usize)>> = HashMap::new();
    let tails = super::object_borrow::QualifiedTails::new(functions);
    for name in order {
        let defs = &by_name[name];
        // Todo 878: a `T.m` method qualifies under the same gates as the
        // object summary (`object_borrow::compute_object_borrows`): `self`
        // first, of exactly the owner type, under the key a caller computes,
        // bound statically, and no other definition codegen could pick.
        let is_method = match name.split_once('.') {
            None => false,
            Some((owner, method)) => {
                let first = defs[0];
                let self_ok = !owner.is_empty()
                    && !owner.contains(['.', ':', '$'])
                    && !method.contains(['.', ':', '$'])
                    && first.params.first().is_some_and(|p| {
                        p.name == "self"
                            && super::object_borrow::object_type_name(registry, p.ty) == Some(owner)
                            && super::object_borrow::receiver_method_key(registry, p.ty, method).as_deref() == Some(name)
                    })
                    && method_static(owner, method, first.params.len() - 1)
                    && !tails.conflicts(name)
                    && defs
                        .iter()
                        .all(|def| !super::returned_struct_free::has_transient_scope_control(&def.body));
                if !self_ok {
                    continue;
                }
                true
            }
        };
        if (!is_method && !borrow_summary_name_ok(name)) || excluded(name) {
            continue;
        }
        let mut params: Vec<Option<TypeId>> = defs[0].params.iter().map(|p| scalar_array(p.ty)).collect();
        if params.iter().all(Option::is_none) {
            continue;
        }
        for def in defs {
            if !borrow_summary_def_ok(def)
                || def.params.len() != params.len()
                || def.params.iter().zip(&params).any(|(p, want)| want.is_some() && scalar_array(p.ty) != *want)
            {
                params.iter_mut().for_each(|p| *p = None);
                break;
            }
            let mut a = Analysis {
                registry,
                inject_functions,
                type_value_kinds,
                nparams: def.params.len(),
                local_tys: def.params.iter().chain(def.locals.iter()).map(|l| l.ty).collect(),
                disqualified: HashSet::new(),
                let_counts: HashMap::new(),
                struct_arg_counts: HashMap::new(),
                field_store_counts: HashMap::new(),
                closure_locals: HashSet::new(),
                handed_over: HashSet::new(),
                release_bad: HashSet::new(),
                copies: None,
                snapshot_holders: HashSet::new(),
                nested_owned: HashMap::new(),
                nested_read_roots: HashSet::new(),
                nested_snapshot_holders: HashSet::new(),
                field_mutations: HashSet::new(),
                poisoned: false,
                has_transient_scope: false,
                borrow: None,
                span_lend,
                text_lambdas: HashSet::new(),
            };
            // `poisoned`: defer, generator, future, actor, yield, await.
            a.scan_stmts(&def.body);
            if a.poisoned || a.has_transient_scope {
                params.iter_mut().for_each(|p| *p = None);
                break;
            }
            let mut scan = ReleaseScan {
                a: &a,
                bad: HashSet::new(),
                init_ok: HashSet::new(),
                obj_init_ok: HashSet::new(),
                literal_objects_only: false,
                deps: Some(Vec::new()),
                fresh: None,
                push_copies: None,
            };
            scan.stmts(&def.body);
            for (idx, slot) in params.iter_mut().enumerate() {
                if scan.bad.contains(&idx) || a.closure_locals.contains(&idx) {
                    *slot = None;
                }
            }
            for (idx, callee, pos, nargs) in scan.deps.unwrap_or_default() {
                if idx < params.len() {
                    deps.entry((name, idx)).or_default().push((callee, pos, nargs));
                }
            }
        }
        if params.iter().any(Option::is_some) {
            if is_method {
                summary.method_params.insert(name.to_string(), params);
            } else {
                // Use the same dispatch exclusions and borrow proof as direct
                // lends. A missing read-only verdict alone never proves a write.
                if let ([def], [Some(TypeId::I64)]) = (defs.as_slice(), params.as_slice()) {
                    if literal_index_store(def) {
                        summary.indexed_leaf_writers.insert(name.to_string(), def.params[0].ty);
                    }
                }
                summary.params.insert(name.to_string(), params);
            }
        }
    }
    // `spl_wffi_call_i64(fptr, args, nargs)` copies the integers out of `args`
    // and never keeps the list (`runtime/src/value/wsffi_native.rs`), so a
    // caller may free it: every Metal call passes a fresh one. Only the extern
    // itself qualifies, never a user function of that name.
    if excluded(WFFI_CALL_I64) && !summary.shadows(WFFI_CALL_I64) {
        summary
            .params
            .insert(WFFI_CALL_I64.to_string(), vec![None, Some(TypeId::I64), None]);
    }
    // Greatest fixpoint: drop a parameter passed on to a parameter that is not
    // (or no longer) borrowed. What remains reaches no keeping use through
    // any chain of calls, recursion included.
    loop {
        let mut dropped: Vec<(&str, usize)> = Vec::new();
        for ((name, idx), calls) in &deps {
            let Some(Some(elem)) = summary
                .params
                .get(*name)
                .or_else(|| summary.method_params.get(*name))
                .and_then(|p| p.get(*idx)).copied() else {
                continue;
            };
            if calls
                .iter()
                .any(|(callee, pos, nargs)| !summary.param_borrows(callee, *pos, *nargs, elem))
            {
                dropped.push((*name, *idx));
            }
        }
        if dropped.is_empty() {
            break;
        }
        for (name, idx) in dropped {
            if let Some(params) = summary.params.get_mut(name) {
                params[idx] = None;
            } else if let Some(params) = summary.method_params.get_mut(name) {
                params[idx] = None;
            }
        }
    }
    summary.params.retain(|_, params| params.iter().any(Option::is_some));
    summary.method_params.retain(|_, params| params.iter().any(Option::is_some));
    summary.fresh_returns =
        compute_fresh_returns(functions, registry, type_value_kinds, inject_functions, excluded, &summary);
    summary.text_params = compute_text_borrows(functions, excluded);
    // Todo 1125: a result local bound to a fresh-text call (`val t =
    // bang(w)` then `t`) is owned only once that callee is summarized, so
    // rerun with the proven set while some local leaf was refused and the
    // set still grows. Each round assumes only proven names (a least
    // fixpoint over rounds), so every round's result is sound; bounded.
    for _round in 0..4 {
        let mut local_refused = false;
        let next = compute_fresh_texts(
            functions,
            registry,
            type_value_kinds,
            inject_functions,
            excluded,
            &summary,
            method_static,
            &mut local_refused,
        );
        let grew = next.len() > summary.fresh_texts.len();
        summary.fresh_texts = next;
        summary.fresh_text_methods = summary
            .fresh_texts
            .iter()
            .filter_map(|name| name.split_once('.').map(|(_, m)| m.to_string()))
            .collect();
        if !local_refused || !grew {
            break;
        }
    }
    // A class handle: one `rt_alloc` block stored by reference, never a
    // value struct (copied on store) and no `@inject` constructor.
    let class_ok = |ty: TypeId| {
        registry.get_type_name(ty).is_some_and(|name| {
            type_value_kinds.get(name) != Some(&true) && !inject_functions.contains_key(&format!("{name}.new"))
        })
    };
    summary.obj_params =
        super::object_borrow::compute_object_borrows(functions, registry, excluded, method_static, &class_ok);
    summary.obj_field_dirty =
        super::object_borrow::compute_field_dirty(functions, registry, &summary.obj_params, &class_ok);
    summary.holder_mut_field_release = compute_holder_mut_field_release(
        functions,
        registry,
        type_value_kinds,
        inject_functions,
        excluded,
        &summary,
    );
    summary.holder_mut_copied_array_args =
        compute_holder_mut_copied_array_args(functions, registry, &summary.holder_mut_field_release);
    summary
}

/// Unwrap `Local(idx)` or `&mut Local(idx)` (`HirExprKind::Ref(Local(idx))`)
/// passed as a mutable holder argument.
fn unwrap_mut_arg_local(e: &HirExpr) -> Option<usize> {
    match &e.kind {
        HirExprKind::Local(idx) => Some(*idx),
        HirExprKind::Ref(operand) => match &operand.kind {
            HirExprKind::Local(idx) => Some(*idx),
            _ => None,
        },
        _ => None,
    }
}

/// Unwrap `&mut R` (`HirType::Pointer { inner, .. }`) to the underlying struct
/// type `R` so `fn by_ref(r: &mut R)` and `fn by_mut(mut r: R)` compare equal
/// to the caller's local `var a: R`.
fn unwrap_holder_ty(registry: &TypeRegistry, ty: TypeId) -> TypeId {
    match registry.get(ty) {
        Some(HirType::Pointer { inner, .. }) => *inner,
        _ => ty,
    }
}

/// True when `args` passes `arg_idx` at `pos` without any sibling argument
/// mentioning `arg_idx` anywhere. Prevents both same-call field-alias UAF
/// (`f(r, r.xs)`, `f(r, g(r.xs))`) and same-call double-mut-param aliasing
/// (`f(r, r)`).
fn holder_arg_disjoint_from_siblings(args: &[HirExpr], pos: usize, arg_idx: usize) -> bool {
    args.iter()
        .enumerate()
        .all(|(j, other)| j == pos || count_mentions_expr(other, arg_idx) == 0)
}

/// If `stmts` is a `write_back_borrowed_args` wrapper block around a direct
/// call `cname(args...)` whose `arg_idx = rt_mut_param_take(pos)` writebacks
/// all correspond to `&mut` parameters that `is_proven(cname, pos, args.len())`
/// proves never reassign their parameter, returns the index slice of statements
/// that should still be scanned normally (skipping only those identity
/// writeback assignments). Because the callee never reassigns `param[pos]`,
/// `rt_mut_param_take(pos)` returns the exact same handle passed in.
fn borrowed_mut_writeback_skip_indices(
    stmts: &[HirStmt],
    is_proven: &dyn Fn(&str, usize, usize) -> bool,
) -> Option<HashSet<usize>> {
    if stmts.len() < 2 {
        return None;
    }
    let (call_expr, start_idx, end_idx) = match &stmts[0] {
        HirStmt::Expr(e) => (e, 1, stmts.len()),
        HirStmt::Let {
            local_index,
            value: Some(e),
            ..
        } => {
            if stmts.len() < 3 {
                return None;
            }
            let Some(HirStmt::Expr(tail)) = stmts.last() else {
                return None;
            };
            if !matches!(tail.kind, HirExprKind::Local(idx) if idx == *local_index) {
                return None;
            }
            (e, 1, stmts.len() - 1)
        }
        _ => return None,
    };
    let HirExprKind::Call { func, args } = &call_expr.kind else {
        return None;
    };
    let HirExprKind::Global(cname) = &func.kind else {
        return None;
    };
    let mut skip = HashSet::new();
    for (idx, stmt) in stmts.iter().enumerate().take(end_idx).skip(start_idx) {
        let HirStmt::Assign { target, value } = stmt else {
            return None;
        };
        let HirExprKind::Local(target_local) = &target.kind else {
            return None;
        };
        let HirExprKind::BuiltinCall { name, args: take_args } = &value.kind else {
            return None;
        };
        if name != "rt_mut_param_take" || take_args.len() != 1 {
            return None;
        }
        let HirExprKind::Integer(pos_i64) = take_args[0].kind else {
            return None;
        };
        let Ok(pos) = usize::try_from(pos_i64) else {
            return None;
        };
        let Some(call_arg) = args.get(pos) else {
            return None;
        };
        if unwrap_mut_arg_local(call_arg) != Some(*target_local) {
            return None;
        }
        if is_proven(cname, pos, args.len()) {
            skip.insert(idx);
        }
    }
    (!skip.is_empty()).then_some(skip)
}

/// Whole-module proof for `BorrowSummary::holder_mut_field_release`:
/// identifies `mut`/`&mut` struct/class parameters whose array field stores
/// (`r.xs = ys`, `a.xs = b.xs`, `b.xs = t`) may safely `rt_array_free` the
/// replaced scalar-element array buffer because every caller in the module
/// passes a uniquely-owned holder local (or another proven parameter) and
/// neither the callee nor any holder escapes or aliases.
fn compute_holder_mut_field_release(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    excluded: &dyn Fn(&str) -> bool,
    base_summary: &BorrowSummary,
) -> HashMap<String, Vec<bool>> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }

    let scalar_elem = |ty: TypeId| match registry.get(ty) {
        Some(HirType::Array { element, .. }) if is_release_scalar(*element) => Some(*element),
        _ => None,
    };
    let struct_fields = |ty: TypeId| match registry.get(ty) {
        Some(HirType::Struct {
            fields,
            is_generic_template: false,
            ..
        }) => Some(fields.as_slice()),
        _ => None,
    };

    // Reject any function whose name is taken as a value (Global outside direct
    // Call callee position) anywhere in the module.
    let mut address_taken: HashSet<String> = HashSet::new();
    fn collect_address_taken_expr(e: &HirExpr, in_callee_pos: bool, out: &mut HashSet<String>) {
        match &e.kind {
            HirExprKind::Global(name) if !in_callee_pos => {
                out.insert(name.clone());
            }
            HirExprKind::Call { func, args } => {
                collect_address_taken_expr(func, true, out);
                for a in args {
                    collect_address_taken_expr(a, false, out);
                }
            }
            HirExprKind::Lambda { body, .. }
            | HirExprKind::GeneratorCreate { body }
            | HirExprKind::FutureCreate { body }
            | HirExprKind::ActorSpawn { body } => {
                collect_address_taken_expr(body, false, out);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                collect_address_taken_stmts(stmts, out);
            }
            HirExprKind::LetIn { value, body, .. } => {
                collect_address_taken_expr(value, false, out);
                collect_address_taken_expr(body, false, out);
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    collect_address_taken_expr(c, false, out);
                }
            }
        }
    }
    fn collect_address_taken_stmts(stmts: &[HirStmt], out: &mut HashSet<String>) {
        for stmt in stmts {
            match stmt {
                HirStmt::Let { value: Some(v), .. } => collect_address_taken_expr(v, false, out),
                HirStmt::Assign { target, value } => {
                    collect_address_taken_expr(target, false, out);
                    collect_address_taken_expr(value, false, out);
                }
                HirStmt::Expr(e) | HirStmt::Return(Some(e)) => collect_address_taken_expr(e, false, out),
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    collect_address_taken_expr(condition, false, out);
                    collect_address_taken_stmts(then_block, out);
                    if let Some(eb) = else_block {
                        collect_address_taken_stmts(eb, out);
                    }
                }
                HirStmt::While { condition, body, .. } => {
                    collect_address_taken_expr(condition, false, out);
                    collect_address_taken_stmts(body, out);
                }
                HirStmt::Loop { body, .. } | HirStmt::Defer { body } => collect_address_taken_stmts(body, out),
                HirStmt::For { iterable, body, .. } => {
                    collect_address_taken_expr(iterable, false, out);
                    collect_address_taken_stmts(body, out);
                }
                _ => {}
            }
        }
    }
    for func in functions {
        collect_address_taken_stmts(&func.body, &mut address_taken);
    }

    // Phase 1: structural candidates (unique plain free function with mut/ref-mut struct param).
    let mut candidates: HashMap<String, Vec<bool>> = HashMap::new();
    let mut candidate_tys: HashMap<(String, usize), TypeId> = HashMap::new();
    for (name, defs) in &by_name {
        if defs.len() != 1
            || *name == "main"
            || !borrow_summary_name_ok(name)
            || excluded(name)
            || address_taken.contains(*name)
        {
            continue;
        }
        let def = defs[0];
        if !borrow_summary_def_ok(def) || super::returned_struct_free::has_transient_scope_control(&def.body) {
            continue;
        }
        let mut marks = vec![false; def.params.len()];
        let mut any = false;
        for (p, param) in def.params.iter().enumerate() {
            let base_ty = unwrap_holder_ty(registry, param.ty);
            let is_mut_holder = param.is_mutable()
                || matches!(
                    registry.get(param.ty),
                    Some(HirType::Pointer {
                        kind: crate::hir::PointerKind::BorrowMut,
                        ..
                    })
                );
            if is_mut_holder && struct_fields(base_ty).is_some() {
                marks[p] = true;
                candidate_tys.insert(((*name).to_string(), p), base_ty);
                any = true;
            }
        }
        if any {
            candidates.insert((*name).to_string(), marks);
        }
    }
    if candidates.is_empty() {
        return HashMap::new();
    }

    // Check that inside `def.body`, every use of parameter `p` is safe for field release:
    // - direct array field stores `p.f = rhs` with a private buffer (literal, fresh call, or place)
    // - direct primitive field stores `p.f = scalar`
    // - direct field reads in safe positions (primitive read, Let array copy, field-store RHS copy,
    //   non-escaping array method receiver, index base)
    // - forwarded directly to another surviving candidate `(callee, k)` of the same type
    // - never reassigned, captured, escaped, or aliased.
    fn param_body_ok(
        def: &HirFunction,
        p: usize,
        registry: &TypeRegistry,
        base_summary: &BorrowSummary,
        candidates: &HashMap<String, Vec<bool>>,
        candidate_tys: &HashMap<(String, usize), TypeId>,
    ) -> bool {
        let holder_ty = unwrap_holder_ty(registry, def.params[p].ty);
        let scalar_elem = |ty: TypeId| match registry.get(ty) {
            Some(HirType::Array { element, .. }) if is_release_scalar(*element) => Some(*element),
            _ => None,
        };
        let mut ok = true;
        let mut has_store_or_forward = false;

        fn check_expr(
            e: &HirExpr,
            p: usize,
            holder_ty: TypeId,
            in_array_copy_source: bool,
            standalone: bool,
            registry: &TypeRegistry,
            base_summary: &BorrowSummary,
            candidates: &HashMap<String, Vec<bool>>,
            candidate_tys: &HashMap<(String, usize), TypeId>,
            ok: &mut bool,
            has_store_or_forward: &mut bool,
        ) {
            if !*ok {
                return;
            }
            match &e.kind {
                HirExprKind::Local(idx) if *idx == p => {
                    *ok = false;
                }
                HirExprKind::FieldAccess { receiver, .. } if matches!(receiver.kind, HirExprKind::Local(idx) if idx == p) => {
                    if is_primitive(e.ty) {
                        return;
                    }
                    if in_array_copy_source
                        && matches!(registry.get(e.ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
                    {
                        return;
                    }
                    *ok = false;
                }
                HirExprKind::Index { receiver, index } => {
                    let is_p_array_field = matches!(
                        &receiver.kind,
                        HirExprKind::FieldAccess { receiver: inner, .. }
                            if matches!(inner.kind, HirExprKind::Local(idx) if idx == p)
                                && matches!(registry.get(receiver.ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
                    );
                    if !is_p_array_field {
                        check_expr(
                            receiver,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    check_expr(
                        index,
                        p,
                        holder_ty,
                        false,
                        false,
                        registry,
                        base_summary,
                        candidates,
                        candidate_tys,
                        ok,
                        has_store_or_forward,
                    );
                }
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } => {
                    let is_safe_p_array_recv = NON_ESCAPING_ARRAY_METHODS.contains(&method.as_str())
                        && is_primitive(e.ty)
                        && matches!(
                            &receiver.kind,
                            HirExprKind::FieldAccess { receiver: inner, .. }
                                if matches!(inner.kind, HirExprKind::Local(idx) if idx == p)
                                    && matches!(registry.get(receiver.ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
                        );
                    if !is_safe_p_array_recv {
                        check_expr(
                            receiver,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    for a in args {
                        check_expr(
                            a,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                }
                HirExprKind::Call { func, args } => {
                    let callee = match &func.kind {
                        HirExprKind::Global(n) => Some(n.as_str()),
                        _ => None,
                    };
                    if let Some(n) = callee {
                        if super::returned_struct_free::is_transient_scope_call(n) {
                            *ok = false;
                            return;
                        }
                    }
                    check_expr(
                        func,
                        p,
                        holder_ty,
                        false,
                        false,
                        registry,
                        base_summary,
                        candidates,
                        candidate_tys,
                        ok,
                        has_store_or_forward,
                    );
                    for (pos, a) in args.iter().enumerate() {
                        if let Some(cname) = callee {
                            if standalone
                                && unwrap_mut_arg_local(a) == Some(p)
                                && holder_arg_disjoint_from_siblings(args, pos, p)
                                && candidates
                                    .get(cname)
                                    .is_some_and(|m| m.len() == args.len() && m.get(pos).copied().unwrap_or(false))
                                && candidate_tys.get(&(cname.to_string(), pos)) == Some(&holder_ty)
                            {
                                *has_store_or_forward = true;
                                continue;
                            }
                            if let HirExprKind::FieldAccess { receiver, .. } = &a.kind {
                                if matches!(receiver.kind, HirExprKind::Local(idx) if idx == p) {
                                    if let Some(HirType::Array { element, .. }) = registry.get(a.ty) {
                                        if is_release_scalar(*element)
                                            && holder_arg_disjoint_from_siblings(args, pos, p)
                                            && base_summary.param_borrows(cname, pos, args.len(), *element)
                                        {
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                        check_expr(
                            a,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                }
                HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. }
                | HirExprKind::Yield(_)
                | HirExprKind::Await(_) => {
                    *ok = false;
                }
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                    if standalone {
                        if let Some(skip) = borrowed_mut_writeback_skip_indices(stmts, &|cname, pos, nargs| {
                            candidates
                                .get(cname)
                                .is_some_and(|m| m.len() == nargs && m.get(pos).copied().unwrap_or(false))
                        }) {
                            for (idx, s) in stmts.iter().enumerate() {
                                if !skip.contains(&idx) {
                                    check_stmts(
                                        std::slice::from_ref(s),
                                        p,
                                        holder_ty,
                                        idx == 0,
                                        registry,
                                        base_summary,
                                        candidates,
                                        candidate_tys,
                                        ok,
                                        has_store_or_forward,
                                    );
                                }
                            }
                            return;
                        }
                    }
                    check_stmts(
                        stmts,
                        p,
                        holder_ty,
                        false,
                        registry,
                        base_summary,
                        candidates,
                        candidate_tys,
                        ok,
                        has_store_or_forward,
                    );
                }
                HirExprKind::LetIn { value, body, .. } => {
                    check_expr(
                        value,
                        p,
                        holder_ty,
                        false,
                        false,
                        registry,
                        base_summary,
                        candidates,
                        candidate_tys,
                        ok,
                        has_store_or_forward,
                    );
                    check_expr(
                        body,
                        p,
                        holder_ty,
                        false,
                        false,
                        registry,
                        base_summary,
                        candidates,
                        candidate_tys,
                        ok,
                        has_store_or_forward,
                    );
                }
                _ => {
                    let mut children = Vec::new();
                    expr_children(e, &mut children);
                    for c in children {
                        check_expr(
                            c,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                }
            }
        }

        fn check_stmts(
            stmts: &[HirStmt],
            p: usize,
            holder_ty: TypeId,
            standalone_ok: bool,
            registry: &TypeRegistry,
            base_summary: &BorrowSummary,
            candidates: &HashMap<String, Vec<bool>>,
            candidate_tys: &HashMap<(String, usize), TypeId>,
            ok: &mut bool,
            has_store_or_forward: &mut bool,
        ) {
            for stmt in stmts {
                if !*ok {
                    return;
                }
                match stmt {
                    HirStmt::Defer { .. } => {
                        *ok = false;
                        return;
                    }
                    HirStmt::Let {
                        local_index,
                        ty: let_ty,
                        value: Some(v),
                    } => {
                        if *local_index == p {
                            *ok = false;
                            return;
                        }
                        let copy_ok = matches!(registry.get(*let_ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
                            && matches!(registry.get(v.ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element));
                        check_expr(
                            v,
                            p,
                            holder_ty,
                            copy_ok,
                            standalone_ok,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    HirStmt::Assign { target, value } => {
                        if let HirExprKind::FieldAccess { receiver, .. } = &target.kind {
                            if matches!(receiver.kind, HirExprKind::Local(idx) if idx == p) {
                                if let Some(HirType::Array { element, .. }) = registry.get(target.ty) {
                                    if !standalone_ok || !is_release_scalar(*element) {
                                        *ok = false;
                                        return;
                                    }
                                    let rhs_fresh_or_copy = matches!(
                                        value.kind,
                                        HirExprKind::Array(_)
                                            | HirExprKind::ArrayRepeat { .. }
                                            | HirExprKind::VecLiteral(_)
                                    ) || is_place(&value.kind)
                                        || fresh_array_call_name(value)
                                            .is_some_and(|n| base_summary.returns_fresh(n) == Some(*element));
                                    if !rhs_fresh_or_copy {
                                        *ok = false;
                                        return;
                                    }
                                    *has_store_or_forward = true;
                                    check_expr(
                                        value,
                                        p,
                                        holder_ty,
                                        true,
                                        false,
                                        registry,
                                        base_summary,
                                        candidates,
                                        candidate_tys,
                                        ok,
                                        has_store_or_forward,
                                    );
                                    continue;
                                } else if is_primitive(target.ty) {
                                    check_expr(
                                        value,
                                        p,
                                        holder_ty,
                                        false,
                                        false,
                                        registry,
                                        base_summary,
                                        candidates,
                                        candidate_tys,
                                        ok,
                                        has_store_or_forward,
                                    );
                                    continue;
                                } else {
                                    *ok = false;
                                    return;
                                }
                            }
                        }
                        // Storing `p.xs` into another struct's array field (`q.xs = p.xs`)
                        // always copies `p.xs` via `rt_array_copy` (parameters are never moved).
                        let target_is_scalar_array_field = matches!(
                            &target.kind,
                            HirExprKind::FieldAccess { .. }
                        ) && matches!(registry.get(target.ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element));
                        let rhs_standalone = standalone_ok
                            && matches!(&target.kind, HirExprKind::Local(dst) if *dst != p && count_mentions_expr(value, *dst) == 0);
                        check_expr(
                            target,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                        check_expr(
                            value,
                            p,
                            holder_ty,
                            target_is_scalar_array_field,
                            rhs_standalone,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    HirStmt::Expr(e) | HirStmt::Return(Some(e)) => {
                        check_expr(
                            e,
                            p,
                            holder_ty,
                            false,
                            standalone_ok,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        ..
                    } => {
                        check_expr(
                            condition,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                        check_stmts(
                            then_block,
                            p,
                            holder_ty,
                            standalone_ok,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                        if let Some(eb) = else_block {
                            check_stmts(
                                eb,
                                p,
                                holder_ty,
                                standalone_ok,
                                registry,
                                base_summary,
                                candidates,
                                candidate_tys,
                                ok,
                                has_store_or_forward,
                            );
                        }
                    }
                    HirStmt::While { condition, body, .. } => {
                        check_expr(
                            condition,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                        check_stmts(
                            body,
                            p,
                            holder_ty,
                            standalone_ok,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    HirStmt::Loop { body, .. } => {
                        check_stmts(
                            body,
                            p,
                            holder_ty,
                            standalone_ok,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    HirStmt::For { iterable, body, .. } => {
                        check_expr(
                            iterable,
                            p,
                            holder_ty,
                            false,
                            false,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                        check_stmts(
                            body,
                            p,
                            holder_ty,
                            standalone_ok,
                            registry,
                            base_summary,
                            candidates,
                            candidate_tys,
                            ok,
                            has_store_or_forward,
                        );
                    }
                    HirStmt::Return(None)
                    | HirStmt::Break
                    | HirStmt::Continue
                    | HirStmt::Let { value: None, .. }
                    | HirStmt::ProofHint { .. } => {}
                    _ => {
                        *ok = false;
                        return;
                    }
                }
            }
        }

        let _ = scalar_elem;
        check_stmts(
            &def.body,
            p,
            holder_ty,
            true,
            registry,
            base_summary,
            candidates,
            candidate_tys,
            &mut ok,
            &mut has_store_or_forward,
        );
        ok && has_store_or_forward
    }

    // Phase 2: greatest fixpoint combining callee body checks + whole-module caller proofs.
    loop {
        let mut dropped: Vec<(String, usize)> = Vec::new();
        // (a) Callee body check under current surviving candidates.
        for (name, marks) in &candidates {
            let def = by_name[name.as_str()][0];
            for (p, &alive) in marks.iter().enumerate() {
                if alive && !param_body_ok(def, p, registry, base_summary, &candidates, &candidate_tys) {
                    dropped.push((name.clone(), p));
                }
            }
        }
        if !dropped.is_empty() {
            for (name, p) in dropped {
                if let Some(m) = candidates.get_mut(&name) {
                    m[p] = false;
                }
            }
            candidates.retain(|_, m| m.iter().any(|&b| b));
            if candidates.is_empty() {
                return HashMap::new();
            }
            continue;
        }

        // (b) Whole-module caller check under current surviving candidates.
        let mut trial_summary = base_summary.clone();
        trial_summary.holder_mut_field_release = candidates.clone();
        trial_summary.holder_mut_copied_array_args =
            compute_holder_mut_copied_array_args(functions, registry, &candidates);
        let mut called: HashSet<(String, usize)> = HashSet::new();

        for caller in functions {
            let mut a = Analysis {
                registry,
                inject_functions,
                type_value_kinds,
                nparams: caller.params.len(),
                local_tys: caller.params.iter().chain(caller.locals.iter()).map(|l| l.ty).collect(),
                disqualified: HashSet::new(),
                let_counts: HashMap::new(),
                struct_arg_counts: HashMap::new(),
                field_store_counts: HashMap::new(),
                closure_locals: HashSet::new(),
                handed_over: HashSet::new(),
                release_bad: HashSet::new(),
                copies: None,
                snapshot_holders: HashSet::new(),
                nested_owned: HashMap::new(),
                nested_read_roots: HashSet::new(),
                nested_snapshot_holders: HashSet::new(),
                field_mutations: HashSet::new(),
                poisoned: false,
                has_transient_scope: false,
                borrow: Some(&trial_summary),
                span_lend: base_summary.span_source_lend,
                text_lambdas: HashSet::new(),
            };
            match caller.body.split_last() {
                Some((HirStmt::Expr(tail), rest)) => {
                    a.scan_stmts(rest);
                    a.scan_expr_with_standalone(tail, Ctx::Return, true);
                }
                _ => a.scan_stmts(&caller.body),
            }
            let caller_poisoned = a.poisoned || a.has_transient_scope;
            let caller_unique_locals: HashSet<usize> = if caller_poisoned {
                HashSet::new()
            } else {
                (a.nparams..a.local_tys.len())
                    .filter(|idx| {
                        !a.release_bad.contains(idx)
                            && !a.closure_locals.contains(idx)
                            && !a.snapshot_holders.contains(idx)
                            && a.let_counts.get(idx).is_some_and(|n| *n >= 1)
                            && a.release_struct_fields(a.local_ty(*idx)).is_some()
                    })
                    .collect()
            };

            fn verify_caller_expr(
                e: &HirExpr,
                in_deferred: bool,
                standalone: bool,
                caller: &HirFunction,
                caller_poisoned: bool,
                caller_local_tys: &[TypeId],
                caller_unique_locals: &HashSet<usize>,
                registry: &TypeRegistry,
                candidates: &HashMap<String, Vec<bool>>,
                candidate_tys: &HashMap<(String, usize), TypeId>,
                called: &mut HashSet<(String, usize)>,
                dropped: &mut Vec<(String, usize)>,
            ) {
                match &e.kind {
                    HirExprKind::Call { func, args } => {
                        if let HirExprKind::Global(callee) = &func.kind {
                            if let Some(marks) = candidates.get(callee.as_str()) {
                                if marks.len() == args.len() {
                                    for (k, &alive) in marks.iter().enumerate() {
                                        if !alive {
                                            continue;
                                        }
                                        called.insert((callee.clone(), k));
                                        let want_ty = candidate_tys.get(&(callee.clone(), k)).copied();
                                        let arg_ok = standalone
                                            && !in_deferred
                                            && !caller_poisoned
                                            && unwrap_mut_arg_local(&args[k]).is_some_and(|arg_idx| {
                                                holder_arg_disjoint_from_siblings(args, k, arg_idx)
                                                    && caller_local_tys
                                                        .get(arg_idx)
                                                        .copied()
                                                        .map(|t| unwrap_holder_ty(registry, t))
                                                        == want_ty
                                                    && if arg_idx >= caller.params.len() {
                                                        caller_unique_locals.contains(&arg_idx)
                                                    } else {
                                                        candidates
                                                            .get(caller.name.as_str())
                                                            .and_then(|m| m.get(arg_idx))
                                                            .copied()
                                                            .unwrap_or(false)
                                                    }
                                            });
                                        if !arg_ok {
                                            dropped.push((callee.clone(), k));
                                        }
                                    }
                                }
                            }
                        }
                        verify_caller_expr(
                            func,
                            in_deferred,
                            false,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        );
                        for arg in args {
                            verify_caller_expr(
                                arg,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        }
                    }
                    HirExprKind::Lambda { body, .. }
                    | HirExprKind::GeneratorCreate { body }
                    | HirExprKind::FutureCreate { body }
                    | HirExprKind::ActorSpawn { body } => {
                        verify_caller_expr(
                            body,
                            true,
                            false,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        );
                    }
                    HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                        if standalone
                            && borrowed_mut_writeback_skip_indices(stmts, &|cname, pos, nargs| {
                                candidates
                                    .get(cname)
                                    .is_some_and(|m| m.len() == nargs && m.get(pos).copied().unwrap_or(false))
                            })
                            .is_some()
                        {
                            verify_caller_stmts(
                                std::slice::from_ref(&stmts[0]),
                                in_deferred,
                                true,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                            verify_caller_stmts(
                                &stmts[1..],
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        } else {
                            verify_caller_stmts(
                                stmts,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        }
                    }
                    HirExprKind::LetIn { value, body, .. } => {
                        verify_caller_expr(
                            value,
                            in_deferred,
                            false,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        );
                        verify_caller_expr(
                            body,
                            in_deferred,
                            false,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        );
                    }
                    _ => {
                        let mut children = Vec::new();
                        expr_children(e, &mut children);
                        for c in children {
                            verify_caller_expr(
                                c,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        }
                    }
                }
            }
            fn verify_caller_stmts(
                stmts: &[HirStmt],
                in_deferred: bool,
                standalone_ok: bool,
                caller: &HirFunction,
                caller_poisoned: bool,
                caller_local_tys: &[TypeId],
                caller_unique_locals: &HashSet<usize>,
                registry: &TypeRegistry,
                candidates: &HashMap<String, Vec<bool>>,
                candidate_tys: &HashMap<(String, usize), TypeId>,
                called: &mut HashSet<(String, usize)>,
                dropped: &mut Vec<(String, usize)>,
            ) {
                for stmt in stmts {
                    match stmt {
                        HirStmt::Let { value: Some(v), .. } => verify_caller_expr(
                            v,
                            in_deferred,
                            standalone_ok,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        ),
                        HirStmt::Assign { target, value } => {
                            let rhs_standalone = standalone_ok
                                && matches!(&target.kind, HirExprKind::Local(dst) if count_mentions_expr(value, *dst) == 0);
                            verify_caller_expr(
                                target,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                            verify_caller_expr(
                                value,
                                in_deferred,
                                rhs_standalone,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        }
                        HirStmt::Expr(e) | HirStmt::Return(Some(e)) => verify_caller_expr(
                            e,
                            in_deferred,
                            standalone_ok,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        ),
                        HirStmt::If {
                            condition,
                            then_block,
                            else_block,
                            ..
                        } => {
                            verify_caller_expr(
                                condition,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                            verify_caller_stmts(
                                then_block,
                                in_deferred,
                                standalone_ok,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                            if let Some(eb) = else_block {
                                verify_caller_stmts(
                                    eb,
                                    in_deferred,
                                    standalone_ok,
                                    caller,
                                    caller_poisoned,
                                    caller_local_tys,
                                    caller_unique_locals,
                                    registry,
                                    candidates,
                                    candidate_tys,
                                    called,
                                    dropped,
                                );
                            }
                        }
                        HirStmt::While { condition, body, .. } => {
                            verify_caller_expr(
                                condition,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                            verify_caller_stmts(
                                body,
                                in_deferred,
                                standalone_ok,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        }
                        HirStmt::Loop { body, .. } => verify_caller_stmts(
                            body,
                            in_deferred,
                            standalone_ok,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        ),
                        HirStmt::Defer { body } => verify_caller_stmts(
                            body,
                            true,
                            false,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        ),
                        HirStmt::For { iterable, body, .. } => {
                            verify_caller_expr(
                                iterable,
                                in_deferred,
                                false,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                            verify_caller_stmts(
                                body,
                                in_deferred,
                                standalone_ok,
                                caller,
                                caller_poisoned,
                                caller_local_tys,
                                caller_unique_locals,
                                registry,
                                candidates,
                                candidate_tys,
                                called,
                                dropped,
                            );
                        }
                        HirStmt::Assert { condition, .. }
                        | HirStmt::Assume { condition, .. }
                        | HirStmt::Admit { condition, .. } => verify_caller_expr(
                            condition,
                            in_deferred,
                            false,
                            caller,
                            caller_poisoned,
                            caller_local_tys,
                            caller_unique_locals,
                            registry,
                            candidates,
                            candidate_tys,
                            called,
                            dropped,
                        ),
                        HirStmt::Calc { steps } => {
                            for step in steps {
                                verify_caller_expr(
                                    &step.expr,
                                    in_deferred,
                                    false,
                                    caller,
                                    caller_poisoned,
                                    caller_local_tys,
                                    caller_unique_locals,
                                    registry,
                                    candidates,
                                    candidate_tys,
                                    called,
                                    dropped,
                                );
                            }
                        }
                        HirStmt::InlineAsm { operands, .. } => {
                            for op in operands {
                                verify_caller_expr(
                                    &op.expr,
                                    in_deferred,
                                    false,
                                    caller,
                                    caller_poisoned,
                                    caller_local_tys,
                                    caller_unique_locals,
                                    registry,
                                    candidates,
                                    candidate_tys,
                                    called,
                                    dropped,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }

            verify_caller_stmts(
                &caller.body,
                false,
                true,
                caller,
                caller_poisoned,
                &a.local_tys,
                &caller_unique_locals,
                registry,
                &candidates,
                &candidate_tys,
                &mut called,
                &mut dropped,
            );
        }

        // Drop candidates with no known caller in this module.
        for (name, marks) in &candidates {
            for (k, &alive) in marks.iter().enumerate() {
                if alive && !called.contains(&(name.clone(), k)) {
                    dropped.push((name.clone(), k));
                }
            }
        }
        if dropped.is_empty() {
            break;
        }
        for (name, k) in dropped {
            if let Some(m) = candidates.get_mut(&name) {
                m[k] = false;
            }
        }
        candidates.retain(|_, m| m.iter().any(|&b| b));
        if candidates.is_empty() {
            return HashMap::new();
        }
    }
    candidates
}

/// Compute scalar-array parameters of `holder_mut_field_release` functions
/// whose only uses are direct field stores `r.xs = ys` into a proven holder
/// parameter (which lowering always snapshots with `rt_array_copy`) or direct
/// forwarding to another such parameter.
fn compute_holder_mut_copied_array_args(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    holder_mut: &HashMap<String, Vec<bool>>,
) -> HashMap<String, Vec<Option<TypeId>>> {
    if holder_mut.is_empty() {
        return HashMap::new();
    }
    let mut by_name: HashMap<&str, &HirFunction> = HashMap::new();
    for func in functions {
        if holder_mut.contains_key(&func.name) {
            by_name.insert(func.name.as_str(), func);
        }
    }
    let scalar_elem = |ty: TypeId| match registry.get(ty) {
        Some(HirType::Array { element, .. }) if is_release_scalar(*element) => Some(*element),
        _ => None,
    };
    let mut table: HashMap<String, Vec<Option<TypeId>>> = HashMap::new();
    for (name, marks) in holder_mut {
        let Some(&def) = by_name.get(name.as_str()) else {
            continue;
        };
        let mut row = vec![None; def.params.len()];
        let mut any = false;
        for (q, param) in def.params.iter().enumerate() {
            if marks.get(q).copied().unwrap_or(false) || param.is_mutable() {
                continue;
            }
            if let Some(elem) = scalar_elem(param.ty) {
                row[q] = Some(elem);
                any = true;
            }
        }
        if any {
            table.insert(name.clone(), row);
        }
    }
    if table.is_empty() {
        return table;
    }

    fn check_expr(
        e: &HirExpr,
        q: usize,
        elem: TypeId,
        marks: &[bool],
        registry: &TypeRegistry,
        table: &HashMap<String, Vec<Option<TypeId>>>,
        holder_mut: &HashMap<String, Vec<bool>>,
        ok: &mut bool,
    ) {
        if !*ok {
            return;
        }
        match &e.kind {
            HirExprKind::Local(idx) if *idx == q => {
                *ok = false;
            }
            HirExprKind::Call { func, args } => {
                let cname = match &func.kind {
                    HirExprKind::Global(n) => Some(n.as_str()),
                    _ => None,
                };
                check_expr(func, q, elem, marks, registry, table, holder_mut, ok);
                for (pos, a) in args.iter().enumerate() {
                    if let Some(cn) = cname {
                        if matches!(a.kind, HirExprKind::Local(idx) if idx == q)
                            && table
                                .get(cn)
                                .is_some_and(|row| row.len() == args.len() && row.get(pos) == Some(&Some(elem)))
                        {
                            continue;
                        }
                    }
                    check_expr(a, q, elem, marks, registry, table, holder_mut, ok);
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                if let Some(skip) = borrowed_mut_writeback_skip_indices(stmts, &|cn, pos, nargs| {
                    holder_mut
                        .get(cn)
                        .is_some_and(|m| m.len() == nargs && m.get(pos).copied().unwrap_or(false))
                }) {
                    for (idx, s) in stmts.iter().enumerate() {
                        if !skip.contains(&idx) {
                            check_stmts(std::slice::from_ref(s), q, elem, marks, registry, table, holder_mut, ok);
                        }
                    }
                } else {
                    check_stmts(stmts, q, elem, marks, registry, table, holder_mut, ok);
                }
            }
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => {
                let mut locals = HashSet::new();
                collect_locals_expr(e, &mut locals);
                if locals.contains(&q) {
                    *ok = false;
                }
            }
            HirExprKind::LetIn { value, body, .. } => {
                check_expr(value, q, elem, marks, registry, table, holder_mut, ok);
                check_expr(body, q, elem, marks, registry, table, holder_mut, ok);
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    check_expr(c, q, elem, marks, registry, table, holder_mut, ok);
                }
            }
        }
    }

    fn check_stmts(
        stmts: &[HirStmt],
        q: usize,
        elem: TypeId,
        marks: &[bool],
        registry: &TypeRegistry,
        table: &HashMap<String, Vec<Option<TypeId>>>,
        holder_mut: &HashMap<String, Vec<bool>>,
        ok: &mut bool,
    ) {
        for stmt in stmts {
            if !*ok {
                return;
            }
            match stmt {
                HirStmt::Assign { target, value } => {
                    if let (
                        HirExprKind::FieldAccess { receiver, .. },
                        HirExprKind::Local(val_idx),
                    ) = (&target.kind, &value.kind)
                    {
                        let target_same_elem = matches!(
                            registry.get(target.ty),
                            Some(HirType::Array { element, .. }) if *element == elem
                        );
                        if *val_idx == q
                            && matches!(receiver.kind, HirExprKind::Local(p) if marks.get(p).copied().unwrap_or(false))
                            && target_same_elem
                        {
                            continue;
                        }
                    }
                    check_expr(target, q, elem, marks, registry, table, holder_mut, ok);
                    check_expr(value, q, elem, marks, registry, table, holder_mut, ok);
                }
                HirStmt::Let { value: Some(v), .. } | HirStmt::Expr(v) | HirStmt::Return(Some(v)) => {
                    check_expr(v, q, elem, marks, registry, table, holder_mut, ok);
                }
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    check_expr(condition, q, elem, marks, registry, table, holder_mut, ok);
                    check_stmts(then_block, q, elem, marks, registry, table, holder_mut, ok);
                    if let Some(eb) = else_block {
                        check_stmts(eb, q, elem, marks, registry, table, holder_mut, ok);
                    }
                }
                HirStmt::While { condition, body, .. } | HirStmt::For { iterable: condition, body, .. } => {
                    check_expr(condition, q, elem, marks, registry, table, holder_mut, ok);
                    check_stmts(body, q, elem, marks, registry, table, holder_mut, ok);
                }
                HirStmt::Loop { body, .. } => {
                    check_stmts(body, q, elem, marks, registry, table, holder_mut, ok);
                }
                HirStmt::Defer { .. } => {
                    *ok = false;
                    return;
                }
                HirStmt::Return(None)
                | HirStmt::Break
                | HirStmt::Continue
                | HirStmt::Let { value: None, .. }
                | HirStmt::ProofHint { .. } => {}
                _ => {
                    *ok = false;
                    return;
                }
            }
        }
    }

    loop {
        let mut dropped = Vec::new();
        for (name, row) in &table {
            let def = by_name[name.as_str()];
            let marks = &holder_mut[name];
            for (q, slot) in row.iter().enumerate() {
                let Some(elem) = *slot else {
                    continue;
                };
                let mut ok = true;
                check_stmts(&def.body, q, elem, marks, registry, &table, holder_mut, &mut ok);
                if !ok {
                    dropped.push((name.clone(), q));
                }
            }
        }
        if dropped.is_empty() {
            break;
        }
        for (name, q) in dropped {
            if let Some(row) = table.get_mut(&name) {
                row[q] = None;
            }
        }
        table.retain(|_, row| row.iter().any(Option::is_some));
    }
    table
}

fn is_non_escaping_runtime_call(name: &str) -> bool {
    matches!(
        name,
        "rt_is_some"
            | "rt_is_none"
            | "rt_is_present"
            | "rt_is_none_variant"
            | "rt_enum_discriminant"
            | "rt_enum_id"
            | "rt_enum_check_variant"
            | "rt_enum_check_discriminant"
            | "rt_struct_check_type"
            | "rt_struct_type_id"
            | "rt_try_is_absent"
            | "rt_option_float_bits"
            | "rt_option_float_tag"
            | "rt_option_float_tagged"
            | "rt_opt_f64_to_string"
            | "rt_opt_f64_value_to_string"
            | "rt_opt_value_to_string"
            | "rt_opt_i64_to_string"
            | "rt_opt_bool_to_string"
            | "rt_value_as_float"
            | "rt_float_array_numeric_input"
            | "rt_value_as_int"
            | "rt_value_as_bool"
            | "rt_value_is_float"
            | "rt_value_is_bool"
            | "rt_value_is_nil"
            | "rt_value_truthy"
            | "rt_to_string"
            | "rt_value_compare"
            | "rt_value_eq"
            | "rt_native_eq"
            | "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "rt_print"
            | "rt_println"
            | "rt_eprint"
            | "rt_eprintln"
    )
}

fn is_tracked_alias_init(value: &HirExpr, tracked: &HashSet<usize>) -> bool {
    match &value.kind {
        HirExprKind::Local(id) => tracked.contains(id),
        HirExprKind::BuiltinCall { name, args }
            if matches!(name.as_str(), "rt_unwrap_or_self" | "rt_enum_payload") && args.len() == 1 =>
        {
            matches!(&args[0].kind, HirExprKind::Local(id) if tracked.contains(id))
        }
        _ => false,
    }
}

fn count_writes_in_expr(e: &HirExpr, write_counts: &mut HashMap<usize, usize>) {
    match &e.kind {
        HirExprKind::LetIn { local_idx, value, body } => {
            *write_counts.entry(*local_idx).or_insert(0) += 1;
            count_writes_in_expr(value, write_counts);
            count_writes_in_expr(body, write_counts);
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            count_writes_in_stmts(stmts, write_counts);
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                count_writes_in_expr(child, write_counts);
            }
        }
    }
}

fn count_writes_in_stmts(stmts: &[HirStmt], write_counts: &mut HashMap<usize, usize>) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { local_index, .. } => {
                *write_counts.entry(*local_index).or_insert(0) += 1;
            }
            HirStmt::Assign {
                target: HirExpr {
                    kind: HirExprKind::Local(id),
                    ..
                },
                ..
            } => {
                *write_counts.entry(*id).or_insert(0) += 1;
            }
            HirStmt::For {
                pattern_local: Some(id),
                ..
            } => {
                *write_counts.entry(*id).or_insert(0) += 1;
            }
            _ => {}
        }
        for expr in stmt_direct_exprs(stmt) {
            count_writes_in_expr(expr, write_counts);
        }
        for child_list in child_stmt_lists(stmt) {
            count_writes_in_stmts(child_list, write_counts);
        }
    }
}

fn collect_tracked_aliases_in_expr(
    e: &HirExpr,
    write_counts: &HashMap<usize, usize>,
    tracked: &mut HashSet<usize>,
    changed: &mut bool,
) {
    match &e.kind {
        HirExprKind::LetIn { local_idx, value, body } => {
            if write_counts.get(local_idx).copied().unwrap_or(0) == 1
                && !tracked.contains(local_idx)
                && is_tracked_alias_init(value, tracked)
            {
                tracked.insert(*local_idx);
                *changed = true;
            }
            collect_tracked_aliases_in_expr(value, write_counts, tracked, changed);
            collect_tracked_aliases_in_expr(body, write_counts, tracked, changed);
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            collect_tracked_aliases_in_stmts(stmts, write_counts, tracked, changed);
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                collect_tracked_aliases_in_expr(child, write_counts, tracked, changed);
            }
        }
    }
}

fn collect_tracked_aliases_in_stmts(
    stmts: &[HirStmt],
    write_counts: &HashMap<usize, usize>,
    tracked: &mut HashSet<usize>,
    changed: &mut bool,
) {
    for stmt in stmts {
        if let HirStmt::Let {
            local_index,
            value: Some(value),
            ..
        } = stmt
        {
            if write_counts.get(local_index).copied().unwrap_or(0) == 1
                && !tracked.contains(local_index)
                && is_tracked_alias_init(value, tracked)
            {
                tracked.insert(*local_index);
                *changed = true;
            }
        }
        for expr in stmt_direct_exprs(stmt) {
            collect_tracked_aliases_in_expr(expr, write_counts, tracked, changed);
        }
        for child_list in child_stmt_lists(stmt) {
            collect_tracked_aliases_in_stmts(child_list, write_counts, tracked, changed);
        }
    }
}

/// What happens to the value of an expression in the borrow proof.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    /// Only read, or dropped.
    Read,
    /// The result of the function: the caller can compare it with its box.
    Returned,
    /// Stored or handed on: it may outlive the call.
    Kept,
}

impl Position {
    fn kept_if(kept: bool) -> Self {
        if kept { Position::Kept } else { Position::Read }
    }
}

struct UseContext<'a> {
    table: &'a HashMap<String, Vec<bool>>,
    excluded: &'a dyn Fn(&str) -> bool,
    /// What a `return` does to its value.
    returned: Position,
    /// The parameter is an option. Returning the option itself would keep the
    /// float box in it alive, so only its unwrapped payload may be returned.
    param_is_option: bool,
}

fn expr_uses_tracked_safely(
    e: &HirExpr,
    position: Position,
    tracked: &HashSet<usize>,
    cx: &UseContext<'_>,
) -> bool {
    match &e.kind {
        HirExprKind::Local(id) => match position {
            Position::Read => true,
            Position::Kept => !tracked.contains(id),
            Position::Returned => !tracked.contains(id) || !cx.param_is_option,
        },
        HirExprKind::Binary { left, right, .. } => {
            expr_uses_tracked_safely(left, Position::Read, tracked, cx)
                && expr_uses_tracked_safely(right, Position::Read, tracked, cx)
        }
        HirExprKind::Unary { operand, .. } => expr_uses_tracked_safely(operand, Position::Read, tracked, cx),
        HirExprKind::Cast { expr, target } => {
            // Only a cast to a native scalar reads the box and yields a new
            // word. Any other target (`any as i64?`, text, a class) is the
            // same word under another type.
            let reads_scalar = matches!(
                *target,
                TypeId::BOOL
                    | TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::F32
                    | TypeId::F64
            );
            let inner_escapes = if reads_scalar { Position::Read } else { position };
            expr_uses_tracked_safely(expr, inner_escapes, tracked, cx)
        }
        // A deferred body runs after this frame, and its captures are not
        // expression children; a suspension point hands the frame out. Either
        // may outlive the call, whatever the body does with the value.
        HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. }
        | HirExprKind::Yield(_)
        | HirExprKind::Await(_) => tracked.is_empty(),
        HirExprKind::BuiltinCall { name, args } => {
            let unboxed_reader = matches!(
                name.as_str(),
                "rt_unwrap_or_self" | "rt_unwrap_or_trap" | "rt_expect_or_trap"
            ) && matches!(
                e.ty,
                TypeId::F32 | TypeId::F64 | TypeId::I64 | TypeId::I32 | TypeId::BOOL
            );
            let forwarding_reader = matches!(
                name.as_str(),
                "rt_unwrap_or_self" | "rt_unwrap_or_trap" | "rt_expect_or_trap" | "rt_enum_payload"
            );
            let arg_escapes = if is_non_escaping_runtime_call(name) || unboxed_reader {
                Position::Read
            } else if forwarding_reader {
                // Returning the payload of a tracked option: the caller compares it.
                match (position, args.as_slice()) {
                    (Position::Returned, [HirExpr { kind: HirExprKind::Local(_), .. }]) => Position::Read,
                    _ => position,
                }
            } else {
                Position::Kept
            };
            args.iter()
                .all(|a| expr_uses_tracked_safely(a, arg_escapes, tracked, cx))
        }
        HirExprKind::Call { func, args } => {
            if let HirExprKind::Global(callee) = &func.kind {
                if is_non_escaping_runtime_call(callee) {
                    return args
                        .iter()
                        .all(|a| expr_uses_tracked_safely(a, Position::Read, tracked, cx));
                }
                if !(cx.excluded)(callee) {
                    // A callee of the answered table may hand the argument
                    // back, so a kept result keeps the argument.
                    let may_answer = cx.returned == Position::Returned && position == Position::Kept;
                    return args.iter().enumerate().all(|(j, a)| {
                        let borrows_pos = !may_answer
                            && matches!(&a.kind, HirExprKind::Local(id) if tracked.contains(id))
                            && cx.table
                                .get(callee)
                                .is_some_and(|marks| marks.len() == args.len() && marks.get(j).copied().unwrap_or(false));
                        expr_uses_tracked_safely(a, Position::kept_if(!borrows_pos), tracked, cx)
                    });
                }
            }
            expr_uses_tracked_safely(func, Position::Kept, tracked, cx)
                && args
                    .iter()
                    .all(|a| expr_uses_tracked_safely(a, Position::Kept, tracked, cx))
        }
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            expr_uses_tracked_safely(condition, Position::Read, tracked, cx)
                && expr_uses_tracked_safely(then_branch, position, tracked, cx)
                && else_branch
                    .as_ref()
                    .is_none_or(|b| expr_uses_tracked_safely(b, position, tracked, cx))
        }
        HirExprKind::LetIn { local_idx, value, body } => {
            let init = Position::kept_if(!(tracked.contains(local_idx) && is_tracked_alias_init(value, tracked)));
            expr_uses_tracked_safely(value, init, tracked, cx)
                && expr_uses_tracked_safely(body, position, tracked, cx)
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_use_tracked_safely(stmts, position, tracked, cx)
        }
        // No wildcard: a new expression kind must state how it treats a
        // tracked value. These hand every child on as escaping.
        HirExprKind::Integer { .. }
        | HirExprKind::Float { .. }
        | HirExprKind::String { .. }
        | HirExprKind::Bool { .. }
        | HirExprKind::Nil
        | HirExprKind::Global { .. }
        | HirExprKind::ConstGeneric { .. }
        | HirExprKind::ContractResult
        | HirExprKind::MethodCall { .. }
        | HirExprKind::TypeParamStaticCall { .. }
        | HirExprKind::FieldAccess { .. }
        | HirExprKind::Index { .. }
        | HirExprKind::Tuple { .. }
        | HirExprKind::Array { .. }
        | HirExprKind::ArrayRepeat { .. }
        | HirExprKind::VecLiteral { .. }
        | HirExprKind::StructInit { .. }
        | HirExprKind::Dict { .. }
        | HirExprKind::Ref { .. }
        | HirExprKind::Deref { .. }
        | HirExprKind::PointerNew { .. }
        | HirExprKind::ContractOld { .. }
        | HirExprKind::GpuIntrinsic { .. }
        | HirExprKind::NeighborAccess { .. } => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .all(|c| expr_uses_tracked_safely(c, Position::Kept, tracked, cx))
        }
    }
}

fn stmts_use_tracked_safely(
    stmts: &[HirStmt],
    tail: Position,
    tracked: &HashSet<usize>,
    cx: &UseContext<'_>,
) -> bool {
    for (i, stmt) in stmts.iter().enumerate() {
        let tail = if i + 1 == stmts.len() { tail } else { Position::Read };
        let ok = match stmt {
            HirStmt::Let {
                local_index,
                value: Some(value),
                ..
            } => {
                let init = Position::kept_if(!(tracked.contains(local_index) && is_tracked_alias_init(value, tracked)));
                expr_uses_tracked_safely(value, init, tracked, cx)
            }
            HirStmt::Let { value: None, .. } => true,
            HirStmt::Assign { target, value } => {
                if let HirExprKind::Local(id) = &target.kind {
                    if tracked.contains(id) {
                        return false;
                    }
                }
                expr_uses_tracked_safely(target, Position::Kept, tracked, cx)
                    && expr_uses_tracked_safely(value, Position::Kept, tracked, cx)
            }
            HirStmt::Return(Some(e)) => expr_uses_tracked_safely(e, cx.returned, tracked, cx),
            HirStmt::Return(None) | HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } => true,
            HirStmt::Expr(e) => expr_uses_tracked_safely(e, tail, tracked, cx),
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                expr_uses_tracked_safely(condition, Position::Read, tracked, cx)
                    && stmts_use_tracked_safely(then_block, tail, tracked, cx)
                    && else_block
                        .as_ref()
                        .is_none_or(|b| stmts_use_tracked_safely(b, tail, tracked, cx))
            }
            HirStmt::While { condition, body, .. } => {
                expr_uses_tracked_safely(condition, Position::Read, tracked, cx)
                    && stmts_use_tracked_safely(body, Position::Read, tracked, cx)
            }
            HirStmt::Loop { body, .. } => stmts_use_tracked_safely(body, Position::Read, tracked, cx),
            HirStmt::For { iterable, body, .. } => {
                expr_uses_tracked_safely(iterable, Position::Kept, tracked, cx)
                    && stmts_use_tracked_safely(body, Position::Read, tracked, cx)
            }
            HirStmt::Assert { condition, .. } | HirStmt::Assume { condition, .. } | HirStmt::Admit { condition, .. } => {
                expr_uses_tracked_safely(condition, Position::Read, tracked, cx)
            }
            HirStmt::Calc { .. } | HirStmt::InlineAsm { .. } => stmt_direct_exprs(stmt)
                .into_iter()
                .all(|e| expr_uses_tracked_safely(e, Position::Kept, tracked, cx)),
            // A deferred body runs at scope exit, after the tail value is
            // taken: like a lambda body, it is an escape of every tracked
            // parameter. (`errdefer` is the same node.)
            HirStmt::Defer { .. } => tracked.is_empty(),
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Compute per-function masks of untyped (`TypeId::ANY`) parameters whose
/// value never escapes across ANY co-compiled definition of that function.
pub(super) fn compute_non_escaping_any_params(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
) -> HashMap<String, Vec<bool>> {
    compute_non_escaping_params_matching(functions, excluded, &|f, pos| f.params[pos].ty == TypeId::ANY, None)
}

/// Compute per-function masks of typed `f64?`/`f32?` (and `TypeId::ANY`)
/// parameters whose value never escapes across ANY co-compiled definition.
pub(crate) fn compute_non_escaping_float_opt_params(
    functions: &[HirFunction],
    registry: &crate::hir::TypeRegistry,
    excluded: &dyn Fn(&str) -> bool,
) -> HashMap<String, Vec<bool>> {
    compute_non_escaping_params_matching(functions, excluded, &|f, pos| {
        let ty = f.params[pos].ty;
        ty == TypeId::ANY || crate::mir::float_option_inline::is_float_option_type(registry, ty)
    }, None)
}

/// Per-function masks of `A` and `A?` parameters of a type parameter that a
/// function with an erased result only reads or answers: `x ?? d`. The caller
/// may free the float box it made for one, unless the box is the result.
/// `is_erased_option` recognises `A?`.
/// seed_jit_float_option_into_type_parameter_leaks_2026-12-24
pub(super) fn compute_answered_params(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    is_erased_option: &dyn Fn(TypeId) -> bool,
) -> HashMap<String, Vec<bool>> {
    compute_non_escaping_params_matching(
        functions,
        excluded,
        &|f, pos| {
            f.return_type == TypeId::ANY && (f.params[pos].ty == TypeId::ANY || is_erased_option(f.params[pos].ty))
        },
        Some(is_erased_option),
    )
}

/// Per-function masks of `A?` parameters of a type parameter that an `A?`-returning
/// function only reads or forwards in its return value (e.g. `fn opt<A>(x: A?) -> A?: x`).
/// Never escapes the option into storage; when its result flows directly into a
/// non-escaping/answered consumer like `first(opt(h), 1.0)`, the consumer can
/// release the coercion boxes created for `opt`'s argument.
pub(super) fn compute_option_answered_params(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    is_erased_option: &dyn Fn(TypeId) -> bool,
) -> HashMap<String, Vec<bool>> {
    compute_non_escaping_params_matching(
        functions,
        excluded,
        &|f, pos| is_erased_option(f.return_type) && is_erased_option(f.params[pos].ty),
        Some(&|_| false),
    )
}

fn compute_non_escaping_params_matching(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    param_matches: &dyn Fn(&HirFunction, usize) -> bool,
    // Also admit generic functions, and a parameter that is returned.
    answered: Option<&dyn Fn(TypeId) -> bool>,
) -> HashMap<String, Vec<bool>> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut table: HashMap<String, Vec<bool>> = HashMap::new();
    for (name, defs) in &by_name {
        if excluded(name) {
            continue;
        }
        let Some(first) = defs.first() else {
            continue;
        };
        let arity = first.params.len();
        if arity == 0 || !defs.iter().all(|f| f.params.len() == arity && borrow_def_ok_with(f, answered.is_some(), &|_| false)) {
            continue;
        }
        let marks: Vec<bool> = (0..arity)
            .map(|pos| defs.iter().all(|f| param_matches(f, pos)))
            .collect();
        if marks.iter().any(|&m| m) {
            table.insert((*name).to_string(), marks);
        }
    }

    let mut write_counts_by_fn: HashMap<*const HirFunction, HashMap<usize, usize>> = HashMap::new();
    for defs in by_name.values() {
        for func in defs {
            let mut counts = HashMap::new();
            count_writes_in_stmts(&func.body, &mut counts);
            write_counts_by_fn.insert(*func as *const HirFunction, counts);
        }
    }

    loop {
        let mut next = table.clone();
        for (name, marks) in next.iter_mut() {
            let Some(defs) = by_name.get(name.as_str()) else {
                continue;
            };
            for (pos, mark) in marks.iter_mut().enumerate() {
                if !*mark {
                    continue;
                }
                let ok = defs.iter().all(|func| {
                    let counts = &write_counts_by_fn[&(*func as *const HirFunction)];
                    if counts.get(&pos).copied().unwrap_or(0) > 0 {
                        return false;
                    }
                    let mut tracked = HashSet::from([pos]);
                    loop {
                        let mut changed = false;
                        collect_tracked_aliases_in_stmts(&func.body, counts, &mut tracked, &mut changed);
                        if !changed {
                            break;
                        }
                    }
                    let returned = if answered.is_some() { Position::Returned } else { Position::Kept };
                    let tail = if matches!(func.return_type, TypeId::VOID | TypeId::NIL) { Position::Read } else { returned };
                    let cx = UseContext {
                        table: &table,
                        excluded,
                        returned,
                        param_is_option: answered.is_some_and(|is_option| is_option(func.params[pos].ty)),
                    };
                    stmts_use_tracked_safely(&func.body, tail, &tracked, &cx)
                });
                if !ok {
                    *mark = false;
                }
            }
        }
        if next == table {
            table.retain(|_, marks| marks.iter().any(|&m| m));
            return table;
        }
        table = next;
    }
}

/// Result expressions of a function body: the trailing expression and every
/// `return` value, with an `if` expression split into its branches. `None`
/// when a result cannot be enumerated (no trailing value, a bare `return`,
/// an `if` without `else`).
pub(super) fn return_leaves(body: &[HirStmt]) -> Option<Vec<&HirExpr>> {
    return_leaves_impl(body, false)
}

/// Todo 1125: [`return_leaves`], and also a body that ends in an `if`
/// STATEMENT with an `else`, whose merged value is the result: the leaves
/// of each arm, recursively. An arm must itself end in a value expression
/// (or such an `if`) -- any other tail leaves the merge slot holding an
/// earlier value -- so the shape is refused. Text summary only
/// (`compute_fresh_texts`); the other summaries keep `return_leaves`.
pub(super) fn return_leaves_with_tail_if(body: &[HirStmt]) -> Option<Vec<&HirExpr>> {
    return_leaves_impl(body, true)
}

fn return_leaves_impl(body: &[HirStmt], tail_if: bool) -> Option<Vec<&HirExpr>> {
    fn split<'e>(e: &'e HirExpr, out: &mut Vec<&'e HirExpr>) -> bool {
        match &e.kind {
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => split(then_branch, out) && split(else_branch, out),
            HirExprKind::If { else_branch: None, .. } => false,
            _ => {
                out.push(e);
                true
            }
        }
    }
    fn in_stmts<'e>(stmts: &'e [HirStmt], out: &mut Vec<&'e HirExpr>) -> bool {
        stmts.iter().all(|stmt| match stmt {
            HirStmt::Return(Some(e)) => split(e, out) && in_expr(e, out),
            HirStmt::Return(None) => false,
            _ => {
                child_stmt_lists(stmt).into_iter().all(|list| in_stmts(list, out))
                    && stmt_direct_exprs(stmt).into_iter().all(|e| in_expr(e, out))
            }
        })
    }
    // `return` statements nested in block expressions (the lowered `?`).
    fn in_expr<'e>(e: &'e HirExpr, out: &mut Vec<&'e HirExpr>) -> bool {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => in_stmts(stmts, out),
            // A lambda's `return` leaves the lambda.
            HirExprKind::Lambda { .. } => true,
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().all(|c| in_expr(c, out))
            }
        }
    }
    // A tail list whose last statement leaves the value: an expression, or
    // (with `tail_if`) an `if`/`else` statement whose arms both do.
    fn in_tail<'e>(stmts: &'e [HirStmt], tail_if: bool, depth: usize, out: &mut Vec<&'e HirExpr>) -> bool {
        match stmts.split_last() {
            Some((HirStmt::Expr(tail), rest)) => {
                in_stmts(rest, out) && in_expr(tail, out) && split(tail, out)
            }
            Some((
                HirStmt::If {
                    condition,
                    then_block,
                    else_block: Some(else_block),
                    ..
                },
                rest,
            )) if tail_if && depth < 64 => {
                in_stmts(rest, out)
                    && in_expr(condition, out)
                    && in_tail(then_block, tail_if, depth + 1, out)
                    && in_tail(else_block, tail_if, depth + 1, out)
            }
            _ => false,
        }
    }
    let mut out = Vec::new();
    match body.split_last()? {
        (HirStmt::Return(Some(_)), _) => {
            if !in_stmts(body, &mut out) {
                return None;
            }
        }
        _ => {
            if !in_tail(body, tail_if, 0, &mut out) {
                return None;
            }
        }
    }
    Some(out)
}

/// S3 "returns a fresh array" summary (see `BorrowSummary::fresh_returns`).
/// `borrow` is the finished parameter summary: a result local may have been
/// lent to a borrowing callee.
fn compute_fresh_returns(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    excluded: &dyn Fn(&str) -> bool,
    borrow: &BorrowSummary,
) -> HashMap<String, TypeId> {
    let scalar_array = |ty: TypeId| match registry.get(ty) {
        Some(HirType::Array { element, .. }) if is_release_scalar(*element) => Some(*element),
        _ => None,
    };
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh: HashMap<String, TypeId> = HashMap::new();
    // name -> the functions whose results it returns or binds to a result local.
    let mut deps: HashMap<String, Vec<String>> = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let Some(elem) = scalar_array(defs[0].return_type) else {
            continue;
        };
        let mut calls: Vec<String> = Vec::new();
        for def in defs {
            if !borrow_summary_def_ok(def) || scalar_array(def.return_type) != Some(elem) {
                continue 'names;
            }
            let Some(leaves) = return_leaves(&def.body) else {
                continue 'names;
            };
            let mut a = Analysis {
                registry,
                inject_functions,
                type_value_kinds,
                nparams: def.params.len(),
                local_tys: def.params.iter().chain(def.locals.iter()).map(|l| l.ty).collect(),
                disqualified: HashSet::new(),
                let_counts: HashMap::new(),
                struct_arg_counts: HashMap::new(),
                field_store_counts: HashMap::new(),
                closure_locals: HashSet::new(),
                handed_over: HashSet::new(),
                release_bad: HashSet::new(),
                copies: None,
                snapshot_holders: HashSet::new(),
                nested_owned: HashMap::new(),
                nested_read_roots: HashSet::new(),
                nested_snapshot_holders: HashSet::new(),
                field_mutations: HashSet::new(),
                poisoned: false,
                has_transient_scope: false,
                borrow: Some(borrow),
                span_lend: borrow.span_source_lend,
                text_lambdas: HashSet::new(),
            };
            a.scan_stmts(&def.body);
            if a.poisoned || a.has_transient_scope {
                continue 'names;
            }
            let mut result_locals: Vec<usize> = Vec::new();
            let mut exempt: HashSet<*const HirExpr> = HashSet::new();
            for leaf in leaves {
                if scalar_array(leaf.ty) != Some(elem) {
                    continue 'names;
                }
                match &leaf.kind {
                    HirExprKind::Array(items) if items.iter().all(|it| is_release_scalar(it.ty)) => {}
                    HirExprKind::ArrayRepeat { value, .. } if is_release_scalar(value.ty) => {}
                    HirExprKind::Call { func, .. } => match &func.kind {
                        HirExprKind::Global(callee) => calls.push(callee.clone()),
                        _ => continue 'names,
                    },
                    HirExprKind::Local(idx) => {
                        result_locals.push(*idx);
                        exempt.insert(leaf as *const HirExpr);
                    }
                    _ => continue 'names,
                }
            }
            let mut scan = ReleaseScan {
                a: &a,
                bad: HashSet::new(),
                init_ok: HashSet::new(),
                obj_init_ok: HashSet::new(),
                literal_objects_only: false,
                deps: None,
                fresh: Some(FreshScan {
                    exempt,
                    init: HashMap::new(),
                    stored: HashSet::new(),
                }),
                push_copies: None,
            };
            scan.stmts(&def.body);
            let fresh_scan = scan.fresh.take().unwrap_or_default();
            for idx in result_locals {
                // The local must hold a buffer made right here (a literal, a
                // repeat or a fresh call -- never a place, whose copy only
                // lowering can confirm), reach no other holder, and never be
                // the source of a field store, which may hand it over.
                let ok = idx >= a.nparams
                    && scalar_array(a.local_ty(idx)) == Some(elem)
                    && !scan.bad.contains(&idx)
                    && !a.closure_locals.contains(&idx)
                    && !fresh_scan.stored.contains(&idx)
                    && a.let_counts.get(&idx) == Some(&1);
                match fresh_scan.init.get(&idx) {
                    Some(None) if ok => {}
                    Some(Some(callee)) if ok => calls.push(callee.clone()),
                    _ => continue 'names,
                }
            }
        }
        fresh.insert(name.to_string(), elem);
        deps.insert(name.to_string(), calls);
    }
    // Greatest fixpoint: a function whose result comes from a call that is
    // not (or no longer) fresh is dropped. Whatever remains bottoms out in
    // literals on every path, recursion included.
    loop {
        let dropped: Vec<String> = fresh
            .iter()
            .filter(|(name, elem)| deps[*name].iter().any(|callee| fresh.get(callee) != Some(*elem)))
            .map(|(name, _)| name.clone())
            .collect();
        if dropped.is_empty() {
            break;
        }
        for name in dropped {
            fresh.remove(&name);
        }
    }
    fresh
}

/// Todo 1125 "borrows its text parameter" summary (see
/// `BorrowSummary::text_params`). A text parameter qualifies when every
/// definition of the name (same arity, `borrow_summary_def_ok`, no `defer`)
/// only reads it (`text_locals_only_read`: scalar text queries no user
/// function shadows, comparisons, `+`, print), never writes it, and passes
/// it bare only to parameters that are borrowed too (greatest fixpoint, so
/// recursion is admitted and any chain to a keeping use is not).
fn compute_text_borrows(functions: &[HirFunction], excluded: &dyn Fn(&str) -> bool) -> HashMap<String, Vec<bool>> {
    // A free `len` or a `text.len` may be what `s.len()` binds to, and it
    // may keep `s` (the lowering-side `is_fresh_text_temp_receiver` gate).
    let shadow_names = co_compiled_names(functions);
    let shadowed = |m: &str| shadow_names.contains(m);
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut table: HashMap<String, Vec<bool>> = HashMap::new();
    let mut deps: HashMap<(String, usize), Vec<(String, usize, usize)>> = HashMap::new();
    for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let arity = defs[0].params.len();
        if !defs.iter().all(|f| f.params.len() == arity && borrow_summary_def_ok(f)) {
            continue;
        }
        let mut marks: Vec<bool> = (0..arity)
            .map(|pos| defs.iter().all(|f| f.params[pos].ty == TypeId::STRING))
            .collect();
        let vars: Vec<usize> = (0..arity).filter(|pos| marks[*pos]).collect();
        if vars.is_empty() {
            continue;
        }
        let mut calls = Vec::new();
        for f in defs {
            for (k, ok) in text_locals_only_read(&f.body, &vars, &shadowed, Some(&mut calls))
                .into_iter()
                .enumerate()
            {
                if !ok {
                    marks[vars[k]] = false;
                }
            }
        }
        for (k, callee, pos, n) in calls {
            if marks[vars[k]] {
                deps.entry((name.to_string(), vars[k])).or_default().push((callee, pos, n));
            }
        }
        if marks.iter().any(|&m| m) {
            table.insert(name.to_string(), marks);
        }
    }
    loop {
        let dropped: Vec<(String, usize)> = deps
            .iter()
            .filter(|((name, pos), calls)| {
                table.get(name).is_some_and(|m| m[*pos])
                    && calls.iter().any(|(callee, j, n)| {
                        !table
                            .get(callee)
                            .is_some_and(|m| m.len() == *n && m.get(*j).copied().unwrap_or(false))
                    })
            })
            .map(|(k, _)| k.clone())
            .collect();
        if dropped.is_empty() {
            break;
        }
        for (name, pos) in dropped {
            if let Some(m) = table.get_mut(&name) {
                m[pos] = false;
            }
        }
    }
    table.retain(|_, m| m.iter().any(|&b| b));
    table
}

/// See `BorrowSummary::set_co_compiled`.
fn co_compiled_names(functions: &[HirFunction]) -> HashSet<String> {
    functions
        .iter()
        .filter_map(|f| match f.name.split_once('.') {
            None => Some(f.name.clone()),
            Some((owner, m)) if matches!(owner, "text" | "str" | "String" | "string") => Some(m.to_string()),
            Some(_) => None,
        })
        .collect()
}

/// Todo 1125 "returns a fresh text" summary (see `BorrowSummary::fresh_texts`).
///
/// Soundness: a function is admitted only when NO result can alias a value
/// some other holder keeps. A parameter, global, field, element, method
/// result (some hand back their receiver: `rt_slice_text_bytes` for the
/// whole string, `rt_string_trim_start_matches` on a non-text pattern; the
/// confirmed `trim` / `lower` / `upper` results are admitted only at a
/// caller, `is_fresh_text_method`) or generic conversion of a string is
/// never a leaf, so `fn id(s: text) -> text: s` and `fn name(o) -> text:
/// o.name` stay out. A `T.m` method is admitted under the fresh-object
/// method gates. Literals are admitted because
/// every literal evaluation is an interned, shared-flagged string that
/// `rt_string_free` refuses (a no-op drop, never a free).
fn compute_fresh_texts(
    functions: &[HirFunction],
    registry: &TypeRegistry,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    excluded: &dyn Fn(&str) -> bool,
    borrow: &BorrowSummary,
    method_static: &dyn Fn(&str, &str, usize) -> bool,
    local_refused: &mut bool,
) -> HashSet<String> {
    use super::object_borrow::{fresh_factory_name_ok, object_type_name, receiver_method_key};
    let tails = super::object_borrow::QualifiedTails::new(functions);
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh: HashSet<String> = HashSet::new();
    let mut deps: HashMap<String, Vec<String>> = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !fresh_factory_name_ok(name) || excluded(name) || (name.contains('.') && tails.conflicts(name)) {
            continue;
        }
        // `T.m` (todo 1125, as for `object_borrow::compute_fresh_objects`):
        // `T` names an object type; an instance method takes `self` of
        // exactly `T`, keyed the way a caller keys its receiver, and is
        // bound statically by lowering (no trait vtable). Lowering confirms
        // each call is the `MethodCallStatic` of that name.
        if let Some((owner, method)) = name.split_once('.') {
            if !registry.lookup(owner).is_some_and(|ty| object_type_name(registry, ty) == Some(owner)) {
                continue;
            }
            let has_self = |def: &HirFunction| def.params.first().is_some_and(|p| p.name == "self");
            let instance = has_self(defs[0]);
            for def in defs {
                if has_self(def) != instance
                    || super::returned_struct_free::has_transient_scope_control(&def.body)
                {
                    continue 'names;
                }
                if instance {
                    let self_ty = def.params[0].ty;
                    if object_type_name(registry, self_ty) != Some(owner)
                        || receiver_method_key(registry, self_ty, method).as_deref() != Some(*name)
                        || !method_static(owner, method, def.params.len() - 1)
                    {
                        continue 'names;
                    }
                }
            }
        }
        let mut calls: Vec<String> = Vec::new();
        for def in defs {
            if !borrow_summary_def_ok(def) || def.return_type != TypeId::STRING {
                continue 'names;
            }
            let Some(leaves) = return_leaves_with_tail_if(&def.body) else {
                continue 'names;
            };
            // Accumulator locals: computed only when a leaf needs them.
            let mut owned_locals: Option<HashSet<usize>> = None;
            for leaf in leaves {
                if leaf.ty != TypeId::STRING {
                    continue 'names;
                }
                match &leaf.kind {
                    HirExprKind::String(_) => {}
                    _ if is_fresh_string_expr(leaf) => {}
                    _ if is_fresh_text_method(leaf) => {
                        // `trim` / `lower` / `upper` / `replace` / `substring`
                        // lower to a runtime call whose result is never its
                        // receiver (confirmed at the call site via
                        // `fresh_text_call_regs`), unless shadowed.
                        let HirExprKind::MethodCall { method, .. } = &leaf.kind else {
                            unreachable!()
                        };
                        if borrow.shadows_fresh_text_method(method) {
                            continue 'names;
                        }
                    }
                    HirExprKind::Call { func, .. } => match &func.kind {
                        HirExprKind::Global(callee) => calls.push(callee.clone()),
                        _ => continue 'names,
                    },
                    HirExprKind::Local(idx) => {
                        let owned = owned_locals.get_or_insert_with(|| {
                            let mut a = Analysis {
                                registry,
                                inject_functions,
                                type_value_kinds,
                                nparams: def.params.len(),
                                local_tys: def.params.iter().chain(def.locals.iter()).map(|l| l.ty).collect(),
                                disqualified: HashSet::new(),
                                let_counts: HashMap::new(),
                                struct_arg_counts: HashMap::new(),
                                field_store_counts: HashMap::new(),
                                closure_locals: HashSet::new(),
                                handed_over: HashSet::new(),
                                release_bad: HashSet::new(),
                                copies: None,
                                snapshot_holders: HashSet::new(),
                                nested_owned: HashMap::new(),
                                nested_read_roots: HashSet::new(),
                                nested_snapshot_holders: HashSet::new(),
                                field_mutations: HashSet::new(),
                                poisoned: false,
                                has_transient_scope: false,
                                borrow: Some(borrow),
                                span_lend: borrow.span_source_lend,
                text_lambdas: HashSet::new(),
                            };
                            a.scan_stmts(&def.body);
                            // Every value such a local holds is a literal or a
                            // fresh string, and no other name ever reads it
                            // as a value: returning it hands the only holder
                            // over.
                            a.string_overwrite_locals(def).0
                        });
                        if !owned.contains(idx) {
                            *local_refused = true;
                            continue 'names;
                        }
                    }
                    _ => continue 'names,
                }
            }
        }
        fresh.insert(name.to_string());
        deps.insert(name.to_string(), calls);
    }
    // Greatest fixpoint, as in `compute_fresh_returns`.
    loop {
        let dropped: Vec<String> = fresh
            .iter()
            .filter(|name| deps[*name].iter().any(|callee| !fresh.contains(callee)))
            .cloned()
            .collect();
        if dropped.is_empty() {
            break;
        }
        for name in dropped {
            fresh.remove(&name);
        }
    }
    fresh
}

#[derive(Default)]
pub(super) struct FreshTextLambdas {
    pub results: HashSet<usize>,
    /// Prospective results until lowering checks the actual outlined slice call.
    pub slice_candidates: HashSet<usize>,
    pub borrowed: HashMap<usize, Vec<bool>>,
}

/// Todo 1125: locals bound exactly once, by `val f = \x: ...`, to a lambda
/// whose every result is a fresh string or an interned literal, and only
/// ever called afterwards (never reassigned, rebound or read as a value, so
/// every call `f(..)` runs that body). An untyped body `x + "!"` (typed `any`)
/// qualifies when an operand is statically text: `rt_any_add` then always
/// concatenates into a new string.
pub(super) fn fresh_text_lambda_locals(
    func: &HirFunction,
    borrow: Option<&BorrowSummary>,
) -> FreshTextLambdas {
    fn leaves<'e>(e: &'e HirExpr, out: &mut Vec<&'e HirExpr>) -> bool {
        match &e.kind {
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => leaves(then_branch, out) && leaves(else_branch, out),
            HirExprKind::If { else_branch: None, .. } => false,
            _ => {
                out.push(e);
                true
            }
        }
    }
    let leaf_fresh = |e: &HirExpr| match &e.kind {
        HirExprKind::String(_) => true,
        HirExprKind::Binary { op: crate::hir::BinOp::Add, left, right } if e.ty == TypeId::ANY => {
            left.ty == TypeId::STRING || right.ty == TypeId::STRING
        }
        // Not a text method: the lambda's caller cannot confirm how its
        // body dispatched one.
        _ => e.ty == TypeId::STRING && !is_fresh_text_method(e) && is_fresh_text_expr(e, borrow, None),
    };
    // Writes (`Let`, `Assign`, `for`, `LetIn`) and value reads of each local;
    // a callee position `f(..)` is neither.
    #[derive(Default)]
    struct Uses<'e> {
        writes: HashMap<usize, usize>,
        reads: HashSet<usize>,
        lambdas: Vec<(usize, &'e HirExpr)>,
    }
    fn walk_stmts<'e>(stmts: &'e [HirStmt], u: &mut Uses<'e>) {
        for stmt in stmts {
            match stmt {
                HirStmt::Let { local_index, value, .. } => {
                    *u.writes.entry(*local_index).or_default() += 1;
                    if let Some(v) = value {
                        if matches!(v.kind, HirExprKind::Lambda { .. }) {
                            u.lambdas.push((*local_index, v));
                        }
                    }
                }
                HirStmt::Assign { target, value } => {
                    // A local target is a write, not a read.
                    if let HirExprKind::Local(idx) = &target.kind {
                        *u.writes.entry(*idx).or_default() += 1;
                    } else {
                        walk_expr(target, u);
                    }
                    walk_expr(value, u);
                    continue;
                }
                HirStmt::For { pattern_local: Some(idx), .. } => {
                    *u.writes.entry(*idx).or_default() += 1;
                }
                _ => {}
            }
            for list in child_stmt_lists(stmt) {
                walk_stmts(list, u);
            }
            for e in stmt_direct_exprs(stmt) {
                walk_expr(e, u);
            }
        }
    }
    fn walk_expr<'e>(e: &'e HirExpr, u: &mut Uses<'e>) {
        match &e.kind {
            HirExprKind::Local(idx) => {
                u.reads.insert(*idx);
            }
            HirExprKind::Call { func, args } if matches!(func.kind, HirExprKind::Local(_)) => {
                for a in args {
                    walk_expr(a, u);
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => walk_stmts(stmts, u),
            HirExprKind::LetIn { local_idx, value, body } => {
                *u.writes.entry(*local_idx).or_default() += 1;
                walk_expr(value, u);
                walk_expr(body, u);
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    walk_expr(c, u);
                }
            }
        }
    }
    let mut u = Uses::default();
    walk_stmts(&func.body, &mut u);
    let nparams = func.params.len();
    let mut facts = FreshTextLambdas::default();
    for (idx, lambda) in &u.lambdas {
        let HirExprKind::Lambda {
            body,
            param_local_indices,
            ..
        } = &lambda.kind
        else {
            continue;
        };
        if *idx < nparams || u.writes.get(idx) != Some(&1) || u.reads.contains(idx) {
            continue;
        }
        let fresh_result = match &body.kind {
            HirExprKind::Block(stmts) if matches!(stmts.as_slice(), [HirStmt::Return(Some(_))]) => {
                // An explicit return can itself contain a branch or nested early return.
                // Every possible value must pass the same ownership test as an expression body.
                return_leaves(stmts).is_some_and(|ls| !ls.is_empty() && ls.into_iter().all(leaf_fresh))
            }
            _ => {
                let mut ls = Vec::new();
                leaves(body, &mut ls) && ls.into_iter().all(leaf_fresh)
            }
        };
        if fresh_result {
            facts.results.insert(*idx);
        } else if let HirExprKind::Block(stmts) = &body.kind {
            if let [HirStmt::Return(Some(slice))] = stmts.as_slice() {
                if matches!(&slice.kind, HirExprKind::MethodCall { receiver, method, args, .. }
                    if method == "substring" && receiver.ty == TypeId::STRING
                        && matches!(receiver.kind, HirExprKind::Local(_))
                        && !args.is_empty() && args.len() <= 2
                        && args.iter().all(|arg| matches!(arg.kind, HirExprKind::Integer(_))))
                    && slice.ty == TypeId::STRING
                    && borrow.is_some_and(|b| !b.shadows_fresh_text_method("substring"))
                {
                    facts.slice_candidates.insert(*idx);
                }
            }
        }
        if let Some(borrow) = borrow {
            let marks: Vec<bool> = param_local_indices
                .iter()
                .map(|&p| lambda_param_only_read(body, p, true, borrow))
                .collect();
            if marks.iter().any(|&m| m) {
                facts.borrowed.insert(*idx, marks);
            }
        }
    }
    facts
}

/// Todo 1125: for each once-bound, only-called lambda local, which of its
/// parameters are only READ by the lambda body (never written, aliased into a
/// local, returned, captured, stored, or passed to a keeping call), so a fresh
/// text argument in that position (`f(bang(x))`) dies with the call. On an
/// erased (`any`) parameter, a method receiver is admitted only for the
/// queries `is_bare_builtin_collection_method` routes to a tag-dispatching
/// runtime builtin before any name-suffix scan.
fn lambda_param_only_read(e: &HirExpr, p: usize, is_tail: bool, borrow: &BorrowSummary) -> bool {
    let read_or_visit = |e: &HirExpr| {
        matches!(&e.kind, HirExprKind::Local(idx) if *idx == p) || lambda_param_only_read(e, p, false, borrow)
    };
    match &e.kind {
        HirExprKind::Local(idx) => *idx != p,
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            lambda_param_only_read(condition, p, false, borrow)
                && lambda_param_only_read(then_branch, p, is_tail, borrow)
                && else_branch
                    .as_ref()
                    .map_or(true, |b| lambda_param_only_read(b, p, is_tail, borrow))
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            let last = stmts.len().saturating_sub(1);
            stmts.iter().enumerate().all(|(i, s)| match s {
                HirStmt::Expr(ex) if is_tail && i == last => lambda_param_only_read(ex, p, true, borrow),
                _ => lambda_stmt_only_read(s, p, borrow),
            })
        }
        HirExprKind::LetIn {
            local_idx,
            value,
            body,
        } => {
            *local_idx != p
                && lambda_param_only_read(value, p, false, borrow)
                && lambda_param_only_read(body, p, is_tail, borrow)
        }
        HirExprKind::Binary { op, left, right } => {
            matches!(
                op,
                crate::hir::BinOp::Add
                    | crate::hir::BinOp::Sub
                    | crate::hir::BinOp::Mul
                    | crate::hir::BinOp::Div
                    | crate::hir::BinOp::Mod
                    | crate::hir::BinOp::Eq
                    | crate::hir::BinOp::NotEq
                    | crate::hir::BinOp::Lt
                    | crate::hir::BinOp::LtEq
                    | crate::hir::BinOp::Gt
                    | crate::hir::BinOp::GtEq
            ) && read_or_visit(left)
                && read_or_visit(right)
        }
        HirExprKind::Unary { operand, .. } => read_or_visit(operand),
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let typed_text_pure_scalar = receiver.ty == TypeId::STRING
                && !borrow.shadows(method)
                && is_pure_string_scalar_method(method.as_str(), args.len());
            let typed_text_fresh = receiver.ty == TypeId::STRING
                && !borrow.shadows(method)
                && is_fresh_text_method_name(method.as_str(), args.len())
                && fresh_text_method_runtime(method.as_str()).is_some_and(|rt| !borrow.shadows(rt))
                && !(method == "substring" && borrow.shadows("rt_slice_text_bytes"))
                && (method != "replace" || args.iter().all(|a| a.ty == TypeId::STRING));
            let recv_ok = if matches!(&receiver.kind, HirExprKind::Local(idx) if *idx == p) {
                typed_text_pure_scalar
                    || typed_text_fresh
                    || (!borrow.shadows(method)
                        && matches!(
                            (method.as_str(), args.len()),
                            ("len" | "length" | "is_empty" | "byte_len" | "char_count", 0)
                                | ("starts_with" | "ends_with" | "contains" | "index_of", 1)
                                | ("lower" | "upper", 0)
                        ))
            } else {
                lambda_param_only_read(receiver, p, false, borrow)
            };
            let args_ok = if typed_text_pure_scalar || typed_text_fresh {
                args.iter().all(|a| {
                    (a.ty == TypeId::STRING && matches!(&a.kind, HirExprKind::Local(idx) if *idx == p))
                        || lambda_param_only_read(a, p, false, borrow)
                })
            } else {
                args.iter().all(|a| lambda_param_only_read(a, p, false, borrow))
            };
            recv_ok && args_ok
        }
        HirExprKind::Call { func, args } => {
            if let HirExprKind::Global(name) = &func.kind {
                args.iter().enumerate().all(|(pos, a)| {
                    if matches!(&a.kind, HirExprKind::Local(idx) if *idx == p) {
                        borrow.text_param_borrows(name, pos, args.len())
                    } else {
                        lambda_param_only_read(a, p, false, borrow)
                    }
                })
            } else {
                !expr_mentions_local(e, p)
            }
        }
        HirExprKind::BuiltinCall { name, args }
            if name == "rt_value_format_string" && !args.is_empty() && !borrow.shadows(name) =>
        {
            read_or_visit(&args[0]) && args[1..].iter().all(|a| lambda_param_only_read(a, p, false, borrow))
        }
        HirExprKind::BuiltinCall { name, args } => {
            let pure_read = matches!(
                name.as_str(),
                "print"
                    | "println"
                    | "eprint"
                    | "eprintln"
                    | "print_raw"
                    | "eprint_raw"
                    | "dprint"
                    | "rt_print_value"
                    | "rt_println_value"
                    | "rt_string_concat"
            );
            (pure_read && !borrow.shadows(name) && args.iter().all(read_or_visit))
                || !expr_mentions_local(e, p)
        }
        _ => !expr_mentions_local(e, p),
    }
}

fn lambda_stmt_only_read(stmt: &HirStmt, p: usize, borrow: &BorrowSummary) -> bool {
    match stmt {
        HirStmt::Let { value, .. } => value
            .as_ref()
            .map_or(true, |v| lambda_param_only_read(v, p, false, borrow)),
        HirStmt::Assign { target, value } => {
            !expr_mentions_local(target, p) && lambda_param_only_read(value, p, false, borrow)
        }
        HirStmt::Return(ret) => ret.as_ref().map_or(true, |e| !expr_mentions_local(e, p)),
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            lambda_param_only_read(condition, p, false, borrow)
                && then_block.iter().all(|s| lambda_stmt_only_read(s, p, borrow))
                && else_block
                    .as_ref()
                    .map_or(true, |b| b.iter().all(|s| lambda_stmt_only_read(s, p, borrow)))
        }
        HirStmt::While {
            condition,
            invariants,
            body,
            ..
        } => {
            lambda_param_only_read(condition, p, false, borrow)
                && invariants.iter().all(|c| !expr_mentions_local(&c.condition, p))
                && body.iter().all(|s| lambda_stmt_only_read(s, p, borrow))
        }
        HirStmt::For {
            pattern_local,
            iterable,
            invariants,
            body,
            ..
        } => {
            *pattern_local != Some(p)
                && lambda_param_only_read(iterable, p, false, borrow)
                && invariants.iter().all(|c| !expr_mentions_local(&c.condition, p))
                && body.iter().all(|s| lambda_stmt_only_read(s, p, borrow))
        }
        // `stmt_direct_exprs` yields nothing for these two, so their bodies
        // must be walked here: `loop: kept.push(p)` and `defer: kept.push(p)`
        // keep the parameter (a deferred body runs before the lambda returns,
        // so reading it there is still only a read).
        // seed_array_move_defer_bodies_unaudited_in_stmt_walkers_2026-12-23
        HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
            body.iter().all(|s| lambda_stmt_only_read(s, p, borrow))
        }
        HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } => true,
        HirStmt::Expr(_)
        | HirStmt::Assert { .. }
        | HirStmt::Assume { .. }
        | HirStmt::Admit { .. }
        | HirStmt::Calc { .. }
        | HirStmt::InlineAsm { .. } => !stmt_direct_exprs(stmt).into_iter().any(|e| expr_mentions_local(e, p)),
    }
}

/// Todo 1125: `s.trim()`, `s.lower()` / `to_lower()`, `s.upper()` /
/// `to_upper()` and `s.replace(a, b)` (text `a`, `b`) on a text receiver.
/// The MIR lowering sends these to `rt_string_trim` / `_to_lower` /
/// `_to_upper` / `rt_string_replace`,
/// which never return a heap string they were given (an empty one yields the
/// shared cached ""), and records that call's result
/// (`fresh_text_call_regs`); any other dispatch is not confirmed and so
/// never freed.
pub(super) fn is_fresh_text_method(e: &HirExpr) -> bool {
    matches!(&e.kind, HirExprKind::MethodCall { receiver, method, args, .. }
        if e.ty == TypeId::STRING
            && receiver.ty == TypeId::STRING
            && is_fresh_text_method_name(method.as_str(), args.len())
            && (method != "replace" || args.iter().all(|a| a.ty == TypeId::STRING)))
}

/// Todo 1125: the runtime function the MIR emits for a text-producing
/// builtin method (see [`is_fresh_text_method_name`]).
pub(super) fn fresh_text_method_runtime(method: &str) -> Option<&'static str> {
    match method {
        "trim" => Some("rt_string_trim"),
        "lower" | "to_lower" => Some("rt_string_to_lower"),
        "upper" | "to_upper" => Some("rt_string_to_upper"),
        "replace" => Some("rt_string_replace"),
        "substring" => Some("rt_string_slice_fresh"),
        _ => None,
    }
}

/// Todo 1125: the text-producing builtins whose runtime function never
/// returns a heap string it was given: `trim` / `lower` / `upper`
/// (`rt_string_trim` / `_to_lower` / `_to_upper`), `replace(a, b)`
/// (`rt_string_replace`, a copy even when nothing matches) and `substring`
/// (`rt_string_slice_fresh`, emitted in the JIT release lane because
/// `rt_slice_text_bytes` returns the receiver itself for the whole string).
/// The MIR records a result only where it emits that function.
pub(super) fn is_fresh_text_method_name(method: &str, arg_count: usize) -> bool {
    match method {
        "trim" | "lower" | "to_lower" | "upper" | "to_upper" => arg_count == 0,
        "replace" => arg_count == 2,
        "substring" => matches!(arg_count, 1 | 2),
        _ => false,
    }
}

/// Todo 1125: [`is_fresh_string_expr`], or a direct call to a function whose
/// every result only the caller holds (`BorrowSummary::returns_fresh_text`).
/// Analysis only: lowering must also confirm the call lowered plain
/// (`MirLowerer::is_owned_fresh_text`).
pub(super) fn is_fresh_text_expr(e: &HirExpr, borrow: Option<&BorrowSummary>, registry: Option<&TypeRegistry>) -> bool {
    is_fresh_string_expr(e)
        || is_fresh_text_method(e)
        || (e.ty == TypeId::STRING
            && matches!(&e.kind, HirExprKind::Call { func, .. }
                if matches!(&func.kind, HirExprKind::Global(name) if borrow.is_some_and(|b| b.returns_fresh_text(name)))))
        || (e.ty == TypeId::STRING
            && matches!(&e.kind, HirExprKind::MethodCall { method, .. }
                if borrow.is_some_and(|b| b.fresh_text_methods.contains(method.as_str())))
            && registry
                .and_then(|r| super::object_borrow::method_factory_key(r, e))
                .is_some_and(|key| borrow.is_some_and(|b| b.returns_fresh_text(&key))))
}

pub(crate) fn compute_array_move_sites(
    func: &HirFunction,
    registry: Option<&TypeRegistry>,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    copies: Option<&HashSet<usize>>,
    borrow: Option<&BorrowSummary>,
) -> ArrayMoveSites {
    let Some(registry) = registry else {
        return ArrayMoveSites::default();
    };
    // Fixpoint: assume every `var` local is handed over at its struct-literal
    // uses, then drop each one with a use that is not proven dead and redo the
    // analysis -- a dropped local shares its buffer, which can disqualify
    // more. The candidate set only shrinks, so this terminates.
    let mut handed_over = var_locals_of(func);
    // Todo 1125: `val t = f(x)` of a text-typed fresh-text lambda; lowering
    // confirms the call's own register (`fresh_text_call_regs`).
    let lambda_facts = borrow.map(|b| fresh_text_lambda_locals(func, Some(b))).unwrap_or_default();
    let mut text_lambdas = lambda_facts.results;
    text_lambdas.extend(lambda_facts.slice_candidates);
    loop {
        let mut a = Analysis {
            registry,
            inject_functions,
            type_value_kinds,
            nparams: func.params.len(),
            local_tys: func.params.iter().chain(func.locals.iter()).map(|l| l.ty).collect(),
            disqualified: HashSet::new(),
            let_counts: HashMap::new(),
            struct_arg_counts: HashMap::new(),
            field_store_counts: HashMap::new(),
            closure_locals: HashSet::new(),
            handed_over: handed_over.clone(),
            release_bad: HashSet::new(),
            copies,
            snapshot_holders: HashSet::new(),
            nested_owned: HashMap::new(),
            nested_read_roots: HashSet::new(),
            nested_snapshot_holders: HashSet::new(),
            field_mutations: HashSet::new(),
            poisoned: false,
            has_transient_scope: false,
            borrow,
            span_lend: borrow.is_some_and(|b| b.span_source_lend),
            text_lambdas: text_lambdas.clone(),
        };
        // The body's trailing expression statement is the implicit return value.
        match func.body.split_last() {
            Some((HirStmt::Expr(tail), rest)) => {
                a.scan_stmts(rest);
                a.scan_expr_with_standalone(tail, Ctx::Return, true);
            }
            _ => a.scan_stmts(&func.body),
        }
        if a.poisoned {
            return ArrayMoveSites {
                captured_locals: a.closure_locals,
                ..ArrayMoveSites::default()
            };
        }
        if a.has_transient_scope {
            let empty = HashSet::new();
            let (block_release_locals, exit_release_locals, _, _) =
                a.block_release_locals(func, &empty, &empty, true);
            return ArrayMoveSites {
                captured_locals: a.closure_locals,
                block_release_locals,
                exit_release_locals,
                ..ArrayMoveSites::default()
            };
        }
        let mut sites = ArrayMoveSites::default();
        sites.captured_locals = a.closure_locals.clone();
        let mut proven: HashMap<usize, usize> = HashMap::new();
        a.find_sites(&func.body, &mut sites, &mut proven);
        // A hand-over is keyed by the local, so EVERY struct-literal use of it
        // must have been proven dead individually.
        let not_moved: Vec<usize> = a
            .struct_arg_counts
            .iter()
            .filter(|(o, n)| proven.get(o) != Some(n))
            .map(|(o, _)| *o)
            .collect();
        if not_moved.is_empty() {
            sites.field_store_locals = a.field_store_counts.keys().copied().collect();
            sites.field_release_structs = (a.nparams..a.local_tys.len())
                .filter(|idx| {
                    !a.release_bad.contains(idx)
                        && !a.closure_locals.contains(idx)
                        && a.let_counts.get(idx).is_some_and(|n| *n >= 1)
                        && a.release_struct_fields(a.local_ty(*idx)).is_some()
                })
                .collect();
            // Require the existing whole-function escape proof for every
            // write, including the initializer. Only release array payloads;
            // the object shell follows its own ownership protocol.
            //
            // A class local qualifies too (no struct header / refcount): rule
            // (3) of `release_bad` leaves only a local that was never aliased,
            // passed, used as a method receiver or captured, so it is the sole
            // reference to its object, and every write is a literal of its own
            // type whose array fields got private buffers (rule 1).
            let holders: Vec<usize> = a
                .snapshot_holders
                .union(&a.nested_snapshot_holders)
                .copied()
                .filter(|idx| sites.field_release_structs.contains(idx))
                .collect();
            for idx in holders {
                if a.let_counts[&idx] != 1 || a.field_mutations.contains(&idx) {
                    continue;
                }
                if let Some(fields) = a.release_struct_fields(a.local_ty(idx)) {
                    let mut owned = Vec::new();
                    for (index, (_, ty)) in fields.iter().enumerate() {
                        if matches!(registry.get(*ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element)) {
                            owned.push(super::object_borrow::OwnedField {
                                index,
                                ty: *ty,
                                kind: super::object_borrow::OwnedKind::Array,
                            });
                        }
                    }
                    if !a.nested_read_roots.contains(&idx) {
                        owned.extend(a.nested_owned.get(&idx).cloned().unwrap_or_default());
                    }
                    if !owned.is_empty() {
                        sites.replaced_snapshots.insert(idx, owned);
                    }
                }
            }
            // Snapshot evidence authorizes only a guarded whole-local
            // replacement. Do not extend the direct field-store free path.
            sites.field_release_structs.retain(|idx| !a.snapshot_holders.contains(idx));
            // Whole-module proven `mut`/`&mut` holder parameters may also free
            // replaced scalar-element array buffers on direct field stores
            // (bug seed_jit_list_stored_through_parameter_never_frees_old_list_2026-12-25).
            if let Some(b) = borrow {
                for p in 0..a.nparams {
                    if b.holder_mut_field_release(&func.name, p, a.nparams) {
                        sites.field_release_structs.insert(p);
                    }
                }
            }
            collect_take_sites(&a, &func.body, &mut sites);
            (
                sites.block_release_locals,
                sites.exit_release_locals,
                sites.field_store_move_stmts,
                sites.push_copy_lets,
            ) = a.block_release_locals(func, &sites.let_locals, &sites.field_store_locals, false);
            sites.block_release_owned_fields = a.owned_field_plans(func, &sites.block_release_locals);
            (sites.string_overwrite_locals, sites.string_final_drop_locals) = a.string_overwrite_locals(func);
            // An S1 block-release string local is already freed at its list's
            // end (`emit_array_release_of_local`); a second drop would double free.
            sites
                .string_final_drop_locals
                .retain(|idx| !sites.block_release_locals.contains(idx));
            return sites;
        }
        for o in not_moved {
            handed_over.remove(&o);
        }
    }
}

fn stmts_have_defer_or_suspend(stmts: &[HirStmt]) -> bool {
    fn expr_has_defer_or_suspend(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => false,
            HirExprKind::Yield(_) | HirExprKind::Await(_) => true,
            HirExprKind::Block(inner) | HirExprKind::UnsafeBlock { statements: inner, .. } => {
                stmts_have_defer_or_suspend(inner)
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(expr_has_defer_or_suspend)
            }
        }
    }
    stmts.iter().any(|s| {
        matches!(s, HirStmt::Defer { .. })
            || child_stmt_lists(s).into_iter().any(stmts_have_defer_or_suspend)
            || stmt_direct_exprs(s).into_iter().any(expr_has_defer_or_suspend)
    })
}

fn count_lets_and_mentions(body: &[HirStmt]) -> (HashMap<usize, usize>, HashMap<usize, usize>) {
    let mut let_counts: HashMap<usize, usize> = HashMap::new();
    let mut total_mentions: HashMap<usize, usize> = HashMap::new();
    for s in body {
        let mut uses = Vec::new();
        collect_local_uses_stmt(s, &mut uses);
        for u in uses {
            *total_mentions.entry(u).or_insert(0) += 1;
        }
    }
    fn count_lets(stmts: &[HirStmt], let_counts: &mut HashMap<usize, usize>) {
        for s in stmts {
            if let HirStmt::Let { local_index, .. } = s {
                *let_counts.entry(*local_index).or_insert(0) += 1;
            }
            for child in child_stmt_lists(s) {
                count_lets(child, let_counts);
            }
            for e in stmt_direct_exprs(s) {
                fn count_in_expr_blocks(e: &HirExpr, let_counts: &mut HashMap<usize, usize>) {
                    match &e.kind {
                        HirExprKind::Block(inner) | HirExprKind::UnsafeBlock { statements: inner, .. } => {
                            count_lets(inner, let_counts);
                        }
                        HirExprKind::Lambda { .. } => {}
                        _ => {
                            let mut children = Vec::new();
                            expr_children(e, &mut children);
                            for c in children {
                                count_in_expr_blocks(c, let_counts);
                            }
                        }
                    }
                }
                count_in_expr_blocks(e, let_counts);
            }
        }
    }
    count_lets(body, &mut let_counts);
    (let_counts, total_mentions)
}

fn stmt_has_any_control_exit(stmt: &HirStmt) -> bool {
    fn expr_has_control_exit(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => false,
            HirExprKind::Block(inner) | HirExprKind::UnsafeBlock { statements: inner, .. } => {
                inner.iter().any(stmt_has_any_control_exit)
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(expr_has_control_exit)
            }
        }
    }
    fn stmt_has_return_only(s: &HirStmt) -> bool {
        match s {
            HirStmt::Return(_) | HirStmt::Defer { .. } => true,
            _ => {
                child_stmt_lists(s)
                    .into_iter()
                    .any(|list| list.iter().any(stmt_has_return_only))
                    || stmt_direct_exprs(s).into_iter().any(expr_has_control_exit)
            }
        }
    }
    match stmt {
        HirStmt::Break | HirStmt::Continue | HirStmt::Return(_) | HirStmt::Defer { .. } => true,
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_has_control_exit(condition)
                || then_block.iter().any(stmt_has_any_control_exit)
                || else_block
                    .as_deref()
                    .is_some_and(|eb| eb.iter().any(stmt_has_any_control_exit))
        }
        // A nested loop owns its own break/continue, but a return inside it still exits the enclosing list.
        HirStmt::While { condition, body, .. } => {
            expr_has_control_exit(condition) || body.iter().any(stmt_has_return_only)
        }
        HirStmt::Loop { body, .. } => body.iter().any(stmt_has_return_only),
        HirStmt::For { iterable, body, .. } => {
            expr_has_control_exit(iterable) || body.iter().any(stmt_has_return_only)
        }
        _ => stmt_direct_exprs(stmt).into_iter().any(expr_has_control_exit),
    }
}

fn is_scalar_array_ty(registry: &TypeRegistry, ty: TypeId) -> bool {
    matches!(registry.get(ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
}

fn array_fresh_expr_ok(e: &HirExpr, fty: TypeId, registry: &TypeRegistry, borrow: &BorrowSummary) -> bool {
    matches!(
        e.kind,
        HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_)
    ) || fresh_array_call_name(e)
        .is_some_and(|name| borrow.returns_fresh(name) == registry.get_array_element(fty))
}

fn array_expr_is_discarded_in_place_mutation(
    e: &HirExpr,
    x: usize,
    copies: &HashSet<usize>,
    allow_copy_reads: bool,
    borrow: &BorrowSummary,
) -> bool {
    matches!(
        &e.kind,
        HirExprKind::MethodCall { receiver, method, args, .. }
            if matches!(receiver.kind, HirExprKind::Local(r) if r == x)
                && !borrow.shadows(method)
                && matches!(
                    method.as_str(),
                    "push"
                        | "pop"
                        | "clear"
                        | "reverse"
                        | "set"
                        | "insert"
                        | "remove"
                        | "remove_at"
                        | "swap"
                        | "truncate"
                        | "resize"
                        | "fill"
                        | "sort"
                )
                && args
                    .iter()
                    .all(|a| expr_uses_array_safely(a, x, copies, allow_copy_reads, borrow))
    )
}

fn expr_uses_array_safely(
    e: &HirExpr,
    x: usize,
    copies: &HashSet<usize>,
    allow_copy_reads: bool,
    borrow: &BorrowSummary,
) -> bool {
    if count_mentions_expr(e, x) == 0 {
        return true;
    }
    if allow_copy_reads && matches!(e.kind, HirExprKind::Local(r) if r == x) && copies.contains(&(e as *const HirExpr as usize)) {
        return true;
    }
    match &e.kind {
        HirExprKind::Local(r) if *r == x => false,
        HirExprKind::Index { receiver, index } if matches!(receiver.kind, HirExprKind::Local(r) if r == x) => {
            is_primitive(e.ty) && expr_uses_array_safely(index, x, copies, allow_copy_reads, borrow)
        }
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if matches!(receiver.kind, HirExprKind::Local(r) if r == x)
            && is_primitive(e.ty)
            && !borrow.shadows(method)
            && matches!(method.as_str(), "len" | "is_empty") =>
        {
            args.iter()
                .all(|a| expr_uses_array_safely(a, x, copies, allow_copy_reads, borrow))
        }
        HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. }
        | HirExprKind::Block(_)
        | HirExprKind::UnsafeBlock { .. } => false,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .all(|c| expr_uses_array_safely(c, x, copies, allow_copy_reads, borrow))
        }
    }
}

fn stmt_uses_array_safely(
    stmt: &HirStmt,
    x: usize,
    copies: &HashSet<usize>,
    allow_copy_reads: bool,
    borrow: &BorrowSummary,
) -> bool {
    if count_mentions_stmt(stmt, x) == 0 {
        return true;
    }
    match stmt {
        HirStmt::Assign { target, value } => {
            let target_ok = match &target.kind {
                HirExprKind::Index { receiver, index } if matches!(receiver.kind, HirExprKind::Local(r) if r == x) => {
                    is_primitive(target.ty) && expr_uses_array_safely(index, x, copies, allow_copy_reads, borrow)
                }
                _ => expr_uses_array_safely(target, x, copies, allow_copy_reads, borrow),
            };
            target_ok && expr_uses_array_safely(value, x, copies, allow_copy_reads, borrow)
        }
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_uses_array_safely(condition, x, copies, allow_copy_reads, borrow)
                && then_block
                    .iter()
                    .all(|s| stmt_uses_array_safely(s, x, copies, allow_copy_reads, borrow))
                && else_block
                    .as_deref()
                    .map_or(true, |eb| eb.iter().all(|s| stmt_uses_array_safely(s, x, copies, allow_copy_reads, borrow)))
        }
        HirStmt::While { condition, body, .. } => {
            expr_uses_array_safely(condition, x, copies, allow_copy_reads, borrow)
                && body
                    .iter()
                    .all(|s| stmt_uses_array_safely(s, x, copies, allow_copy_reads, borrow))
        }
        HirStmt::Loop { body, .. } => body
            .iter()
            .all(|s| stmt_uses_array_safely(s, x, copies, allow_copy_reads, borrow)),
        HirStmt::For { iterable, body, .. } => {
            expr_uses_array_safely(iterable, x, copies, allow_copy_reads, borrow)
                && body
                    .iter()
                    .all(|s| stmt_uses_array_safely(s, x, copies, allow_copy_reads, borrow))
        }
        HirStmt::Expr(e) => {
            array_expr_is_discarded_in_place_mutation(e, x, copies, allow_copy_reads, borrow)
                || expr_uses_array_safely(e, x, copies, allow_copy_reads, borrow)
        }
        HirStmt::Return(Some(e)) => expr_uses_array_safely(e, x, copies, allow_copy_reads, borrow),
        HirStmt::Let {
            local_index,
            value: Some(v),
            ..
        } if *local_index != x => expr_uses_array_safely(v, x, copies, allow_copy_reads, borrow),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_array_holder_stmts(
    stmts: &[HirStmt],
    is_tail: bool,
    buf: usize,
    ty: TypeId,
    source_set: &HashSet<usize>,
    let_locals: &HashSet<usize>,
    registry: &TypeRegistry,
    copies: &HashSet<usize>,
    borrow: &BorrowSummary,
    saw_let: &mut bool,
    buf_returned: &mut bool,
) -> bool {
    let last = stmts.len().saturating_sub(1);
    for (i, s) in stmts.iter().enumerate() {
        let tail = is_tail && i == last;
        if count_mentions_stmt(s, buf) == 0 {
            continue;
        }
        match s {
            HirStmt::Let {
                local_index,
                value: Some(init),
                ..
            } if *local_index == buf => {
                if count_mentions_expr(init, buf) > 0 {
                    return false;
                }
                let init_ok = array_fresh_expr_ok(init, ty, registry, borrow)
                    || (is_place(&init.kind) && !let_locals.contains(&buf));
                if !init_ok {
                    return false;
                }
                *saw_let = true;
            }
            HirStmt::Let {
                local_index,
                value: Some(v),
                ..
            } if *local_index != buf => {
                // `var a = buf` or `val snap = buf`: when `local_index` is in
                // `source_set` it is a validated round-trip source; otherwise
                // `HirStmt::Let` copies `buf` whenever `!let_locals.contains(local_index)`.
                if matches!(v.kind, HirExprKind::Local(r) if r == buf) {
                    if !source_set.contains(local_index) && let_locals.contains(local_index) {
                        return false;
                    }
                } else if !expr_uses_array_safely(v, buf, copies, true, borrow) {
                    return false;
                }
            }
            HirStmt::Assign { target, value } => match &target.kind {
                HirExprKind::Local(dst) if *dst == buf => match &value.kind {
                    HirExprKind::Local(src) if source_set.contains(src) || *src == buf => {}
                    _ if array_fresh_expr_ok(value, ty, registry, borrow)
                        && expr_uses_array_safely(value, buf, copies, true, borrow) => {}
                    _ => return false,
                },
                HirExprKind::Index { receiver, index } if matches!(receiver.kind, HirExprKind::Local(r) if r == buf) => {
                    if !is_primitive(target.ty)
                        || !expr_uses_array_safely(index, buf, copies, true, borrow)
                        || !expr_uses_array_safely(value, buf, copies, true, borrow)
                    {
                        return false;
                    }
                }
                _ => {
                    if !expr_uses_array_safely(target, buf, copies, true, borrow)
                        || !expr_uses_array_safely(value, buf, copies, true, borrow)
                    {
                        return false;
                    }
                }
            },
            HirStmt::Return(Some(e)) => {
                if matches!(e.kind, HirExprKind::Local(r) if r == buf) {
                    *buf_returned = true;
                } else if !expr_uses_array_safely(e, buf, copies, true, borrow) {
                    return false;
                }
            }
            HirStmt::Expr(e) => {
                if tail && matches!(e.kind, HirExprKind::Local(r) if r == buf) {
                    *buf_returned = true;
                } else if !tail && array_expr_is_discarded_in_place_mutation(e, buf, copies, true, borrow) {
                    // Non-tail discarded in-place array mutation on `buf`.
                } else if !expr_uses_array_safely(e, buf, copies, true, borrow) {
                    return false;
                }
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                if !expr_uses_array_safely(condition, buf, copies, true, borrow)
                    || !validate_array_holder_stmts(
                        then_block,
                        tail,
                        buf,
                        ty,
                        source_set,
                        let_locals,
                        registry,
                        copies,
                        borrow,
                        saw_let,
                        buf_returned,
                    )
                {
                    return false;
                }
                if let Some(eb) = else_block {
                    if !validate_array_holder_stmts(
                        eb,
                        tail,
                        buf,
                        ty,
                        source_set,
                        let_locals,
                        registry,
                        copies,
                        borrow,
                        saw_let,
                        buf_returned,
                    ) {
                        return false;
                    }
                }
            }
            HirStmt::While { condition, body, .. } => {
                if !expr_uses_array_safely(condition, buf, copies, true, borrow)
                    || !validate_array_holder_stmts(
                        body,
                        false,
                        buf,
                        ty,
                        source_set,
                        let_locals,
                        registry,
                        copies,
                        borrow,
                        saw_let,
                        buf_returned,
                    )
                {
                    return false;
                }
            }
            HirStmt::Loop { body, .. } => {
                if !validate_array_holder_stmts(
                    body,
                    false,
                    buf,
                    ty,
                    source_set,
                    let_locals,
                    registry,
                    copies,
                    borrow,
                    saw_let,
                    buf_returned,
                ) {
                    return false;
                }
            }
            HirStmt::For { iterable, body, .. } => {
                if !expr_uses_array_safely(iterable, buf, copies, true, borrow)
                    || !validate_array_holder_stmts(
                        body,
                        false,
                        buf,
                        ty,
                        source_set,
                        let_locals,
                        registry,
                        copies,
                        borrow,
                        saw_let,
                        buf_returned,
                    )
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Elide `rt_array_copy` on `var a = buf; ...; buf = a` round-trips when `buf`
/// is uniquely owned and every early exit between `var a = buf` and `buf = a`
/// is hoisted above `var a = buf` by `lower_loop_body` (or no exit exists
/// between them). Runs on both JIT and native lanes so hoisted scalar-step
/// array loops stay 0-copy and O(N) time/memory.
pub(crate) fn populate_hoisted_array_roundtrip_moves(
    func: &HirFunction,
    registry: Option<&TypeRegistry>,
    copies: &HashSet<usize>,
    hoisted_by_stmt: &HashMap<usize, Vec<usize>>,
    borrow: &BorrowSummary,
    sites: &mut ArrayMoveSites,
) {
    let Some(registry) = registry else {
        return;
    };
    if func.has_suspension
        || is_module_init_function(&func.name)
        || stmts_have_defer_or_suspend(&func.body)
        || stmts_have_bdd_example(&func.body)
        || super::returned_struct_free::has_transient_scope_control(&func.body)
    {
        return;
    }

    let nparams = func.params.len();
    let local_tys: Vec<TypeId> = func.params.iter().chain(func.locals.iter()).map(|l| l.ty).collect();
    let local_ty = |idx: usize| local_tys.get(idx).copied().unwrap_or(TypeId::ANY);
    let (let_counts, total_mentions) = count_lets_and_mentions(&func.body);

    let mut holder_to_sources: HashMap<usize, Vec<usize>> = HashMap::new();
    #[allow(clippy::too_many_arguments)]
    fn find_hoisted_array_moves(
        stmts: &[HirStmt],
        nparams: usize,
        local_ty: &dyn Fn(usize) -> TypeId,
        let_counts: &HashMap<usize, usize>,
        total_mentions: &HashMap<usize, usize>,
        sites: &ArrayMoveSites,
        registry: &TypeRegistry,
        copies: &HashSet<usize>,
        hoisted_by_stmt: &HashMap<usize, Vec<usize>>,
        borrow: &BorrowSummary,
        holder_to_sources: &mut HashMap<usize, Vec<usize>>,
    ) {
        for (i, stmt) in stmts.iter().enumerate() {
            if let HirStmt::Let {
                local_index: a,
                value: Some(init),
                ..
            } = stmt
            {
                let a = *a;
                if let HirExprKind::Local(buf) = init.kind {
                    let ty = local_ty(a);
                    if a >= nparams
                        && buf >= nparams
                        && a != buf
                        && let_counts.get(&a) == Some(&1)
                        && let_counts.get(&buf) == Some(&1)
                        && local_ty(buf) == ty
                        && is_scalar_array_ty(registry, ty)
                        && !sites.captured_locals.contains(&a)
                        && !sites.captured_locals.contains(&buf)
                        && !sites.block_release_locals.contains(&a)
                        && !sites.block_release_locals.contains(&buf)
                        && !sites.let_locals.contains(&a)
                        && !sites.let_locals.contains(&buf)
                    {
                        let later: usize = stmts[i + 1..].iter().map(|s| count_mentions_stmt(s, a)).sum();
                        if total_mentions.get(&a) == Some(&(later + 1)) {
                            let mut transfer_pos: Option<usize> = None;
                            for (k, s) in stmts[i + 1..].iter().enumerate() {
                                if let HirStmt::Assign { target, value } = s {
                                    if matches!((&target.kind, &value.kind), (HirExprKind::Local(d), HirExprKind::Local(v)) if *d == buf && *v == a)
                                    {
                                        transfer_pos = Some(i + 1 + k);
                                        break;
                                    }
                                }
                            }
                            if let Some(t_idx) = transfer_pos {
                                let dead_after_transfer =
                                    stmts[t_idx + 1..].iter().all(|s| count_mentions_stmt(s, a) == 0);
                                let let_addr = stmt as *const HirStmt as usize;
                                let hoisted = hoisted_by_stmt.get(&let_addr);
                                let window_ok = stmts[i + 1..t_idx].iter().all(|s| {
                                    let s_addr = s as *const HirStmt as usize;
                                    if hoisted.is_some_and(|hs| hs.contains(&s_addr)) {
                                        true
                                    } else {
                                        count_mentions_stmt(s, buf) == 0
                                            && !stmt_has_any_control_exit(s)
                                            && stmt_uses_array_safely(s, a, copies, false, borrow)
                                    }
                                });
                                if dead_after_transfer && window_ok {
                                    holder_to_sources.entry(buf).or_default().push(a);
                                }
                            }
                        }
                    }
                }
            }
            for child in child_stmt_lists(stmt) {
                find_hoisted_array_moves(
                    child,
                    nparams,
                    local_ty,
                    let_counts,
                    total_mentions,
                    sites,
                    registry,
                    copies,
                    hoisted_by_stmt,
                    borrow,
                    holder_to_sources,
                );
            }
        }
    }
    find_hoisted_array_moves(
        &func.body,
        nparams,
        &local_ty,
        &let_counts,
        &total_mentions,
        sites,
        registry,
        copies,
        hoisted_by_stmt,
        borrow,
        &mut holder_to_sources,
    );

    for (buf, sources) in holder_to_sources {
        let ty = local_ty(buf);
        let source_set: HashSet<usize> = sources.iter().copied().collect();
        let mut saw_let = false;
        let mut buf_returned = false;
        if validate_array_holder_stmts(
            &func.body,
            true,
            buf,
            ty,
            &source_set,
            &sites.let_locals,
            registry,
            copies,
            borrow,
            &mut saw_let,
            &mut buf_returned,
        ) && saw_let
        {
            for a in sources {
                sites.let_locals.insert(a);
            }
        }
    }
}

fn collect_scalar_fields(
    ty: TypeId,
    registry: &TypeRegistry,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    visiting: &mut HashSet<TypeId>,
    depth: usize,
) -> Option<Vec<super::object_borrow::OwnedField>> {
    if depth > 8 || !visiting.insert(ty) {
        return None;
    }
    let Some(name) = registry.get_type_name(ty) else {
        visiting.remove(&ty);
        return None;
    };
    if type_value_kinds.get(name) != Some(&true) || inject_functions.contains_key(&format!("{name}.new")) {
        visiting.remove(&ty);
        return None;
    }
    let Some(HirType::Struct {
        fields,
        is_generic_template: false,
        ..
    }) = registry.get(ty)
    else {
        visiting.remove(&ty);
        return None;
    };
    let mut owned = Vec::new();
    for (index, (_, fty)) in fields.iter().enumerate() {
        if is_scalar_array_ty(registry, *fty) {
            owned.push(super::object_borrow::OwnedField {
                index,
                ty: *fty,
                kind: super::object_borrow::OwnedKind::Array,
            });
        } else if let Some(sub) = collect_scalar_fields(
            *fty,
            registry,
            type_value_kinds,
            inject_functions,
            visiting,
            depth + 1,
        ) {
            owned.push(super::object_borrow::OwnedField {
                index,
                ty: *fty,
                kind: super::object_borrow::OwnedKind::Inline(sub),
            });
        }
    }
    visiting.remove(&ty);
    (!owned.is_empty()).then_some(owned)
}

fn owned_array_paths(fields: &[super::object_borrow::OwnedField]) -> Vec<Vec<usize>> {
    fn walk(
        fields: &[super::object_borrow::OwnedField],
        prefix: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        for f in fields {
            prefix.push(f.index);
            match &f.kind {
                super::object_borrow::OwnedKind::Array => out.push(prefix.clone()),
                super::object_borrow::OwnedKind::Inline(sub) => walk(sub, prefix, out),
                _ => {}
            }
            prefix.pop();
        }
    }
    let mut out = Vec::new();
    walk(fields, &mut Vec::new(), &mut out);
    out
}

fn extract_field_chain(e: &HirExpr, root: usize) -> Option<Vec<usize>> {
    let mut rev = Vec::new();
    let mut cur = e;
    loop {
        match &cur.kind {
            HirExprKind::Local(r) if *r == root => {
                rev.reverse();
                return Some(rev);
            }
            HirExprKind::FieldAccess { receiver, field_index } => {
                rev.push(*field_index);
                cur = receiver;
            }
            _ => return None,
        }
    }
}

fn lookup_owned_path<'a>(
    fields: &'a [super::object_borrow::OwnedField],
    path: &[usize],
) -> Option<&'a super::object_borrow::OwnedField> {
    let (&first, rest) = path.split_first()?;
    let field = fields.iter().find(|f| f.index == first)?;
    if rest.is_empty() {
        Some(field)
    } else if let super::object_borrow::OwnedKind::Inline(sub) = &field.kind {
        lookup_owned_path(sub, rest)
    } else {
        None
    }
}

fn is_owned_array_place(e: &HirExpr, root: usize, fields: &[super::object_borrow::OwnedField]) -> bool {
    let Some(path) = extract_field_chain(e, root) else {
        return false;
    };
    !path.is_empty()
        && matches!(
            lookup_owned_path(fields, &path),
            Some(super::object_borrow::OwnedField {
                kind: super::object_borrow::OwnedKind::Array,
                ..
            })
        )
}

fn is_owned_inline_place<'a>(
    e: &HirExpr,
    root: usize,
    fields: &'a [super::object_borrow::OwnedField],
) -> Option<&'a [super::object_borrow::OwnedField]> {
    let path = extract_field_chain(e, root)?;
    if path.is_empty() {
        return None;
    }
    match lookup_owned_path(fields, &path) {
        Some(super::object_borrow::OwnedField {
            kind: super::object_borrow::OwnedKind::Inline(sub),
            ..
        }) => Some(sub.as_slice()),
        _ => None,
    }
}

fn is_value_struct_field_chain(
    e: &HirExpr,
    root: usize,
    registry: &TypeRegistry,
    type_value_kinds: &HashMap<String, bool>,
) -> bool {
    let mut cur = e;
    let mut steps = 0usize;
    loop {
        match &cur.kind {
            HirExprKind::Local(r) if *r == root => return steps > 0,
            HirExprKind::FieldAccess { receiver, .. } => {
                let recv_ok = registry
                    .get_type_name(receiver.ty)
                    .is_some_and(|name| type_value_kinds.get(name) == Some(&true));
                if !recv_ok {
                    return false;
                }
                steps += 1;
                cur = receiver;
            }
            _ => return false,
        }
    }
}

fn struct_copy_covers_fields(
    e: &HirExpr,
    fields: &[super::object_borrow::OwnedField],
    struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
) -> bool {
    let Some(paths) = struct_copies.get(&(e as *const HirExpr as usize)) else {
        return false;
    };
    let needed = owned_array_paths(fields);
    !needed.is_empty() && needed.iter().all(|need| paths.iter().any(|p| p == need))
}

/// Populate `sites.transfer_*` and `sites.array_transfer_*` for sole-owner
/// value-struct (flat or nested) and scalar-element array accumulator loops
/// (`var acc = AccV(v: V(data: [], n: 0), n: 0); while ...: var nx = pack_v(acc.v, j);
/// nx.v.data.push(j); ...; if ...: break; acc = nx`, and
/// `var buf: [i64] = []; while ...: var a = buf; a.push(j); ...; if ...: break; buf = a`)
/// where a copy is kept per iteration so an early exit preserves value semantics
/// (Fable decision 2026-12-23 #8).
///
/// Frees replaced buffers (and value-struct blocks) on `acc = nx` / `buf = a`,
/// transfers `nx`/`a`'s owner token to `acc`/`buf`, and frees discarded copies
/// on early `break`/`continue`/`return` or fallthrough when the overwrite did
/// not run, keeping peak memory strictly O(N) at 64k+ iterations.
#[allow(clippy::too_many_arguments)]
pub(crate) fn populate_snapshot_transfer_sites(
    func: &HirFunction,
    registry: Option<&TypeRegistry>,
    type_value_kinds: &HashMap<String, bool>,
    inject_functions: &HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    copies: &HashSet<usize>,
    struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
    hir_functions: &HashMap<String, HirFunction>,
    private_dup_overloads: &HashMap<String, Vec<(Vec<TypeId>, String)>>,
    borrow: &BorrowSummary,
    sites: &mut ArrayMoveSites,
) {
    let Some(registry) = registry else {
        return;
    };
    if func.has_suspension
        || is_module_init_function(&func.name)
        || stmts_have_defer_or_suspend(&func.body)
        || stmts_have_bdd_example(&func.body)
        || super::returned_struct_free::has_transient_scope_control(&func.body)
    {
        return;
    }

    let nparams = func.params.len();
    let local_tys: Vec<TypeId> = func.params.iter().chain(func.locals.iter()).map(|l| l.ty).collect();
    let local_ty = |idx: usize| local_tys.get(idx).copied().unwrap_or(TypeId::ANY);

    let scalar_fields_of = |ty: TypeId| -> Option<Vec<super::object_borrow::OwnedField>> {
        let mut visiting = HashSet::new();
        collect_scalar_fields(ty, registry, type_value_kinds, inject_functions, &mut visiting, 0)
    };

    let fresh_array_arg_ok = |arg: &HirExpr, fty: TypeId| -> bool {
        if array_fresh_expr_ok(arg, fty, registry, borrow) {
            return true;
        }
        is_place(&arg.kind) && copies.contains(&(arg as *const HirExpr as usize))
    };

    let (let_counts, total_mentions) = count_lets_and_mentions(&func.body);

    #[allow(clippy::too_many_arguments)]
    fn struct_init_fields_fresh(
        expr: &HirExpr,
        ty: TypeId,
        fields: &[super::object_borrow::OwnedField],
        registry: &TypeRegistry,
        copies: &HashSet<usize>,
        struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
        hir_functions: &HashMap<String, HirFunction>,
        private_dup_overloads: &HashMap<String, Vec<(Vec<TypeId>, String)>>,
        borrow: &BorrowSummary,
        depth: usize,
    ) -> bool {
        if depth > 6 {
            return false;
        }
        let HirExprKind::StructInit {
            ty: lit_ty,
            fields: lit_fields,
        } = &expr.kind
        else {
            return false;
        };
        if *lit_ty != ty {
            return false;
        }
        fields.iter().all(|f| {
            let Some(fe) = lit_fields.get(f.index) else {
                return false;
            };
            match &f.kind {
                super::object_borrow::OwnedKind::Array => {
                    array_fresh_expr_ok(fe, f.ty, registry, borrow)
                        || (is_place(&fe.kind) && copies.contains(&(fe as *const HirExpr as usize)))
                }
                super::object_borrow::OwnedKind::Inline(sub) => {
                    struct_init_fields_fresh(
                        fe,
                        f.ty,
                        sub,
                        registry,
                        copies,
                        struct_copies,
                        hir_functions,
                        private_dup_overloads,
                        borrow,
                        depth + 1,
                    ) || (fe.ty == f.ty && struct_copy_covers_fields(fe, sub, struct_copies))
                        || matches!(&fe.kind, HirExprKind::Call { func, args }
                            if matches!(&func.kind, HirExprKind::Global(name)
                                if check_fresh_call_init_rec(
                                    name,
                                    args,
                                    f.ty,
                                    sub,
                                    registry,
                                    copies,
                                    struct_copies,
                                    hir_functions,
                                    private_dup_overloads,
                                    borrow,
                                    depth + 1,
                                )))
                }
                _ => false,
            }
        })
    }

    // Check whether a single-definition free function `callee` constructs a
    // fresh `StructInit` of type `ty` on every return leaf, placing fresh
    // literals or single-use forwarded parameters (scalar array or nested
    // value-struct) into every owned field.
    #[allow(clippy::too_many_arguments)]
    fn check_fresh_call_init_rec(
        callee_name: &str,
        args: &[HirExpr],
        ty: TypeId,
        fields: &[super::object_borrow::OwnedField],
        registry: &TypeRegistry,
        copies: &HashSet<usize>,
        struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
        hir_functions: &HashMap<String, HirFunction>,
        private_dup_overloads: &HashMap<String, Vec<(Vec<TypeId>, String)>>,
        borrow: &BorrowSummary,
        depth: usize,
    ) -> bool {
        if depth > 4 || private_dup_overloads.contains_key(callee_name) {
            return false;
        }
        let Some(callee) = hir_functions.get(callee_name) else {
            return false;
        };
        if !borrow_summary_def_ok(callee)
            || callee.return_type != ty
            || callee.params.iter().any(|p| p.name == "self" || p.is_mutable())
            || stmts_have_defer(&callee.body)
        {
            return false;
        }
        fn collect_return_leaves<'a>(stmts: &'a [HirStmt], is_tail: bool, out: &mut Vec<&'a HirExpr>) -> bool {
            let last = stmts.len().saturating_sub(1);
            for (i, s) in stmts.iter().enumerate() {
                let tail = is_tail && i == last;
                match s {
                    HirStmt::Return(Some(e)) => out.push(e),
                    HirStmt::Return(None) => return false,
                    HirStmt::Expr(e) if tail => out.push(e),
                    HirStmt::If {
                        then_block, else_block, ..
                    } => {
                        if !collect_return_leaves(then_block, tail, out) {
                            return false;
                        }
                        if let Some(eb) = else_block {
                            if !collect_return_leaves(eb, tail, out) {
                                return false;
                            }
                        } else if tail {
                            return false;
                        }
                    }
                    HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                        if !collect_return_leaves(body, false, out) {
                            return false;
                        }
                    }
                    _ => {
                        if stmt_direct_exprs(s).into_iter().any(expr_has_block) {
                            return false;
                        }
                    }
                }
            }
            true
        }
        let mut leaves = Vec::new();
        if !collect_return_leaves(&callee.body, true, &mut leaves) || leaves.is_empty() {
            return false;
        }
        let mut callee_mentions: HashMap<usize, usize> = HashMap::new();
        for s in &callee.body {
            let mut u = Vec::new();
            collect_local_uses_stmt(s, &mut u);
            for idx in u {
                *callee_mentions.entry(idx).or_insert(0) += 1;
            }
        }
        #[allow(clippy::too_many_arguments)]
        fn callee_leaf_fresh(
            leaf: &HirExpr,
            ty: TypeId,
            fields: &[super::object_borrow::OwnedField],
            single_leaf: bool,
            nparams: usize,
            args: &[HirExpr],
            callee_mentions: &HashMap<usize, usize>,
            registry: &TypeRegistry,
            copies: &HashSet<usize>,
            struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
            hir_functions: &HashMap<String, HirFunction>,
            private_dup_overloads: &HashMap<String, Vec<(Vec<TypeId>, String)>>,
            borrow: &BorrowSummary,
            depth: usize,
        ) -> bool {
            let HirExprKind::StructInit {
                ty: lit_ty,
                fields: lit_fields,
            } = &leaf.kind
            else {
                return false;
            };
            if *lit_ty != ty {
                return false;
            }
            fields.iter().all(|f| {
                let Some(fexpr) = lit_fields.get(f.index) else {
                    return false;
                };
                match &f.kind {
                    super::object_borrow::OwnedKind::Array => {
                        if matches!(
                            fexpr.kind,
                            HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_)
                        ) {
                            return true;
                        }
                        if let HirExprKind::Local(p) = fexpr.kind {
                            if p < nparams
                                && p < args.len()
                                && single_leaf
                                && callee_mentions.get(&p) == Some(&1)
                                && (array_fresh_expr_ok(&args[p], f.ty, registry, borrow)
                                    || (is_place(&args[p].kind)
                                        && copies.contains(&(&args[p] as *const HirExpr as usize))))
                            {
                                return true;
                            }
                        }
                        false
                    }
                    super::object_borrow::OwnedKind::Inline(sub) => {
                        if let HirExprKind::Local(p) = fexpr.kind {
                            if p < nparams
                                && p < args.len()
                                && single_leaf
                                && callee_mentions.get(&p) == Some(&1)
                                && ((args[p].ty == f.ty && struct_copy_covers_fields(&args[p], sub, struct_copies))
                                    || struct_init_fields_fresh(
                                        &args[p],
                                        f.ty,
                                        sub,
                                        registry,
                                        copies,
                                        struct_copies,
                                        hir_functions,
                                        private_dup_overloads,
                                        borrow,
                                        depth + 1,
                                    ))
                            {
                                return true;
                            }
                        }
                        callee_leaf_fresh(
                            fexpr,
                            f.ty,
                            sub,
                            single_leaf,
                            nparams,
                            args,
                            callee_mentions,
                            registry,
                            copies,
                            struct_copies,
                            hir_functions,
                            private_dup_overloads,
                            borrow,
                            depth + 1,
                        )
                    }
                    _ => false,
                }
            })
        }
        let single_leaf = leaves.len() == 1;
        leaves.iter().all(|leaf| {
            callee_leaf_fresh(
                leaf,
                ty,
                fields,
                single_leaf,
                callee.params.len(),
                args,
                &callee_mentions,
                registry,
                copies,
                struct_copies,
                hir_functions,
                private_dup_overloads,
                borrow,
                depth,
            )
        })
    }

    let _ = fresh_array_arg_ok;
    let classify_source_init =
        |init: &HirExpr, ty: TypeId, fields: &[super::object_borrow::OwnedField]| -> Option<TransferInitKind> {
            match &init.kind {
                HirExprKind::StructInit { .. } => struct_init_fields_fresh(
                    init,
                    ty,
                    fields,
                    registry,
                    copies,
                    struct_copies,
                    hir_functions,
                    private_dup_overloads,
                    borrow,
                    0,
                )
                .then_some(TransferInitKind::StructLit),
                HirExprKind::Call { func, args } => {
                    if let HirExprKind::Global(name) = &func.kind {
                        if check_fresh_call_init_rec(
                            name,
                            args,
                            ty,
                            fields,
                            registry,
                            copies,
                            struct_copies,
                            hir_functions,
                            private_dup_overloads,
                            borrow,
                            0,
                        ) {
                            return Some(TransferInitKind::FreshCall(name.clone()));
                        }
                    }
                    None
                }
                _ => {
                    if init.ty == ty && struct_copy_covers_fields(init, fields, struct_copies) {
                        return Some(TransferInitKind::WholeStructCopy);
                    }
                    None
                }
            }
        };

    // Allowed non-escaping use of a value-struct local `x` (either `nx` or `acc`)
    // whose scalar-element array fields (direct or nested) are owned:
    // - scalar field reads/writes (`x.n`, `x.v.n = v`)
    // - scalar-array methods (`x.items.push(v)`, `x.v.data.len()`, ...)
    // - scalar index read/write (`x.v.data[k]`, `x.v.data[k] = v`)
    // - plus, when `allow_snapshot_reads` is true (for `acc`), planned copy
    //   sites (`x.v.data` in `copies`, or `x` / `x.v` in `struct_copies`).
    #[allow(clippy::too_many_arguments)]
    fn expr_is_discarded_in_place_mutation(
        e: &HirExpr,
        x: usize,
        fields: &[super::object_borrow::OwnedField],
        registry: &TypeRegistry,
        type_value_kinds: &HashMap<String, bool>,
        copies: &HashSet<usize>,
        struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
        allow_snapshot_reads: bool,
        borrow: &BorrowSummary,
    ) -> bool {
        matches!(
            &e.kind,
            HirExprKind::MethodCall { receiver, method, args, .. }
                if is_owned_array_place(receiver, x, fields)
                    && !borrow.shadows(method)
                    && matches!(
                        method.as_str(),
                        "push"
                            | "pop"
                            | "clear"
                            | "reverse"
                            | "set"
                            | "insert"
                            | "remove"
                            | "remove_at"
                            | "swap"
                            | "truncate"
                            | "resize"
                            | "fill"
                            | "sort"
                    )
                    && args.iter().all(|a| {
                        expr_uses_struct_safely(
                            a,
                            x,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            allow_snapshot_reads,
                            borrow,
                        )
                    })
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn expr_uses_struct_safely(
        e: &HirExpr,
        x: usize,
        fields: &[super::object_borrow::OwnedField],
        registry: &TypeRegistry,
        type_value_kinds: &HashMap<String, bool>,
        copies: &HashSet<usize>,
        struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
        allow_snapshot_reads: bool,
        borrow: &BorrowSummary,
    ) -> bool {
        if count_mentions_expr(e, x) == 0 {
            return true;
        }
        if allow_snapshot_reads {
            if is_owned_array_place(e, x, fields) && copies.contains(&(e as *const HirExpr as usize)) {
                return true;
            }
            if let Some(sub) = is_owned_inline_place(e, x, fields) {
                if struct_copy_covers_fields(e, sub, struct_copies) {
                    return true;
                }
            }
            if matches!(e.kind, HirExprKind::Local(r) if r == x) && struct_copy_covers_fields(e, fields, struct_copies)
            {
                return true;
            }
        }
        match &e.kind {
            HirExprKind::Local(r) if *r == x => false,
            HirExprKind::FieldAccess { .. } if is_value_struct_field_chain(e, x, registry, type_value_kinds) => {
                is_primitive(e.ty)
            }
            HirExprKind::Index { receiver, index } if is_owned_array_place(receiver, x, fields) => {
                is_primitive(e.ty)
                    && expr_uses_struct_safely(
                        index,
                        x,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        allow_snapshot_reads,
                        borrow,
                    )
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if is_owned_array_place(receiver, x, fields)
                && is_primitive(e.ty)
                && !borrow.shadows(method)
                && matches!(method.as_str(), "len" | "is_empty") =>
            {
                args.iter().all(|a| {
                    expr_uses_struct_safely(
                        a,
                        x,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        allow_snapshot_reads,
                        borrow,
                    )
                })
            }
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. }
            | HirExprKind::Block(_)
            | HirExprKind::UnsafeBlock { .. } => false,
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().all(|c| {
                    expr_uses_struct_safely(
                        c,
                        x,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        allow_snapshot_reads,
                        borrow,
                    )
                })
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn stmt_uses_nx_safely(
        stmt: &HirStmt,
        nx: usize,
        fields: &[super::object_borrow::OwnedField],
        registry: &TypeRegistry,
        type_value_kinds: &HashMap<String, bool>,
        copies: &HashSet<usize>,
        struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
        borrow: &BorrowSummary,
    ) -> bool {
        if count_mentions_stmt(stmt, nx) == 0 {
            return true;
        }
        match stmt {
            HirStmt::Assign { target, value } => {
                let target_ok = match &target.kind {
                    HirExprKind::FieldAccess { .. }
                        if is_value_struct_field_chain(target, nx, registry, type_value_kinds) =>
                    {
                        is_primitive(target.ty)
                    }
                    HirExprKind::Index { receiver, index } if is_owned_array_place(receiver, nx, fields) => {
                        is_primitive(target.ty)
                            && expr_uses_struct_safely(
                                index,
                                nx,
                                fields,
                                registry,
                                type_value_kinds,
                                copies,
                                struct_copies,
                                false,
                                borrow,
                            )
                    }
                    _ => expr_uses_struct_safely(
                        target,
                        nx,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        false,
                        borrow,
                    ),
                };
                target_ok
                    && expr_uses_struct_safely(
                        value,
                        nx,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        false,
                        borrow,
                    )
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                expr_uses_struct_safely(
                    condition,
                    nx,
                    fields,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    false,
                    borrow,
                ) && then_block.iter().all(|s| {
                    stmt_uses_nx_safely(
                        s,
                        nx,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        borrow,
                    )
                }) && else_block.as_deref().map_or(true, |eb| {
                    eb.iter().all(|s| {
                        stmt_uses_nx_safely(
                            s,
                            nx,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            borrow,
                        )
                    })
                })
            }
            HirStmt::While { condition, body, .. } => {
                expr_uses_struct_safely(
                    condition,
                    nx,
                    fields,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    false,
                    borrow,
                ) && body.iter().all(|s| {
                    stmt_uses_nx_safely(
                        s,
                        nx,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        borrow,
                    )
                })
            }
            HirStmt::Loop { body, .. } => body.iter().all(|s| {
                stmt_uses_nx_safely(
                    s,
                    nx,
                    fields,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    borrow,
                )
            }),
            HirStmt::For { iterable, body, .. } => {
                expr_uses_struct_safely(
                    iterable,
                    nx,
                    fields,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    false,
                    borrow,
                ) && body.iter().all(|s| {
                    stmt_uses_nx_safely(
                        s,
                        nx,
                        fields,
                        registry,
                        type_value_kinds,
                        copies,
                        struct_copies,
                        borrow,
                    )
                })
            }
            HirStmt::Expr(e) => {
                expr_is_discarded_in_place_mutation(
                    e,
                    nx,
                    fields,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    false,
                    borrow,
                ) || expr_uses_struct_safely(
                    e,
                    nx,
                    fields,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    false,
                    borrow,
                )
            }
            HirStmt::Return(Some(e)) => expr_uses_struct_safely(
                e,
                nx,
                fields,
                registry,
                type_value_kinds,
                copies,
                struct_copies,
                false,
                borrow,
            ),
            HirStmt::Let {
                local_index,
                value: Some(v),
                ..
            } if *local_index != nx => expr_uses_struct_safely(
                v,
                nx,
                fields,
                registry,
                type_value_kinds,
                copies,
                struct_copies,
                false,
                borrow,
            ),
            _ => false,
        }
    }

    // Step 1: discover candidate value-struct transfer sources `nx -> (acc, fields, ty, init_kind)`.
    let mut cand_sources: HashMap<usize, (usize, Vec<super::object_borrow::OwnedField>, TypeId, TransferInitKind)> =
        HashMap::new();
    let mut holder_to_sources: HashMap<usize, Vec<usize>> = HashMap::new();
    #[allow(clippy::too_many_arguments)]
    fn find_transfer_sources(
        stmts: &[HirStmt],
        nparams: usize,
        local_ty: &dyn Fn(usize) -> TypeId,
        let_counts: &HashMap<usize, usize>,
        total_mentions: &HashMap<usize, usize>,
        sites: &ArrayMoveSites,
        registry: &TypeRegistry,
        type_value_kinds: &HashMap<String, bool>,
        copies: &HashSet<usize>,
        struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
        borrow: &BorrowSummary,
        scalar_fields_of: &dyn Fn(TypeId) -> Option<Vec<super::object_borrow::OwnedField>>,
        classify_source_init: &dyn Fn(&HirExpr, TypeId, &[super::object_borrow::OwnedField]) -> Option<TransferInitKind>,
        cand_sources: &mut HashMap<usize, (usize, Vec<super::object_borrow::OwnedField>, TypeId, TransferInitKind)>,
        holder_to_sources: &mut HashMap<usize, Vec<usize>>,
    ) {
        for (i, stmt) in stmts.iter().enumerate() {
            if let HirStmt::Let {
                local_index: nx,
                value: Some(init),
                ..
            } = stmt
            {
                let nx = *nx;
                let ty = local_ty(nx);
                if nx >= nparams
                    && let_counts.get(&nx) == Some(&1)
                    && !sites.captured_locals.contains(&nx)
                    && !sites.block_release_locals.contains(&nx)
                    && !sites.replaced_snapshots.contains_key(&nx)
                {
                    if let Some(fields) = scalar_fields_of(ty) {
                        if let Some(init_kind) = classify_source_init(init, ty, &fields) {
                            let later: usize = stmts[i + 1..].iter().map(|s| count_mentions_stmt(s, nx)).sum();
                            if total_mentions.get(&nx) == Some(&(later + 1)) {
                                // Find the single direct `acc = nx` transfer after which `nx` is dead.
                                let mut transfer_pos: Option<(usize, usize)> = None;
                                for (k, s) in stmts[i + 1..].iter().enumerate() {
                                    if let HirStmt::Assign { target, value } = s {
                                        if let (HirExprKind::Local(acc), HirExprKind::Local(v)) =
                                            (&target.kind, &value.kind)
                                        {
                                            if *v == nx && *acc >= nparams && *acc != nx && local_ty(*acc) == ty {
                                                transfer_pos = Some((i + 1 + k, *acc));
                                                break;
                                            }
                                        }
                                    }
                                }
                                if let Some((t_idx, acc)) = transfer_pos {
                                    let dead_after_transfer = stmts[t_idx + 1..]
                                        .iter()
                                        .all(|s| count_mentions_stmt(s, nx) == 0);
                                    let safe_before_transfer = stmts[i + 1..t_idx].iter().all(|s| {
                                        stmt_uses_nx_safely(
                                            s,
                                            nx,
                                            &fields,
                                            registry,
                                            type_value_kinds,
                                            copies,
                                            struct_copies,
                                            borrow,
                                        )
                                    });
                                    if dead_after_transfer && safe_before_transfer {
                                        cand_sources.insert(nx, (acc, fields, ty, init_kind));
                                        holder_to_sources.entry(acc).or_default().push(nx);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for child in child_stmt_lists(stmt) {
                find_transfer_sources(
                    child,
                    nparams,
                    local_ty,
                    let_counts,
                    total_mentions,
                    sites,
                    registry,
                    type_value_kinds,
                    copies,
                    struct_copies,
                    borrow,
                    scalar_fields_of,
                    classify_source_init,
                    cand_sources,
                    holder_to_sources,
                );
            }
        }
    }
    find_transfer_sources(
        &func.body,
        nparams,
        &local_ty,
        &let_counts,
        &total_mentions,
        sites,
        registry,
        type_value_kinds,
        copies,
        struct_copies,
        borrow,
        &scalar_fields_of,
        &classify_source_init,
        &mut cand_sources,
        &mut holder_to_sources,
    );

    // Step 2a: verify each candidate value-struct holder `acc` is uniquely owned
    // across the entire function and only initialized/overwritten by fresh
    // literals, fresh calls, whole-struct copies, or its admitted transfer sources.
    for (acc, sources) in holder_to_sources {
        let ty = local_ty(acc);
        if acc < nparams
            || let_counts.get(&acc) != Some(&1)
            || sites.captured_locals.contains(&acc)
            || sites.block_release_locals.contains(&acc)
            || sites.replaced_snapshots.contains_key(&acc)
            || sites.field_release_structs.contains(&acc)
        {
            continue;
        }
        let Some(fields) = scalar_fields_of(ty) else {
            continue;
        };
        let source_set: HashSet<usize> = sources.iter().copied().collect();
        let mut holder_init: Option<TransferInitKind> = None;
        let mut acc_returned = false;
        #[allow(clippy::too_many_arguments)]
        fn validate_holder_stmts(
            stmts: &[HirStmt],
            is_tail: bool,
            acc: usize,
            ty: TypeId,
            fields: &[super::object_borrow::OwnedField],
            source_set: &HashSet<usize>,
            registry: &TypeRegistry,
            type_value_kinds: &HashMap<String, bool>,
            copies: &HashSet<usize>,
            struct_copies: &HashMap<usize, Vec<Vec<usize>>>,
            hir_functions: &HashMap<String, HirFunction>,
            private_dup_overloads: &HashMap<String, Vec<(Vec<TypeId>, String)>>,
            borrow: &BorrowSummary,
            classify_source_init: &dyn Fn(&HirExpr, TypeId, &[super::object_borrow::OwnedField]) -> Option<TransferInitKind>,
            holder_init: &mut Option<TransferInitKind>,
            acc_returned: &mut bool,
        ) -> bool {
            let last = stmts.len().saturating_sub(1);
            for (i, s) in stmts.iter().enumerate() {
                let tail = is_tail && i == last;
                if count_mentions_stmt(s, acc) == 0 {
                    continue;
                }
                match s {
                    HirStmt::Let {
                        local_index,
                        value: Some(init),
                        ..
                    } if *local_index == acc => {
                        if count_mentions_expr(init, acc) > 0 {
                            return false;
                        }
                        let Some(kind) = classify_source_init(init, ty, fields) else {
                            return false;
                        };
                        *holder_init = Some(kind);
                    }
                    HirStmt::Let {
                        local_index,
                        value: Some(v),
                        ..
                    } if *local_index != acc => {
                        if !expr_uses_struct_safely(
                            v,
                            acc,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            true,
                            borrow,
                        ) {
                            return false;
                        }
                    }
                    HirStmt::Assign { target, value } => match &target.kind {
                        HirExprKind::Local(dst) if *dst == acc => match &value.kind {
                            HirExprKind::Local(src) if source_set.contains(src) || *src == acc => {}
                            HirExprKind::StructInit { .. } => {
                                if !struct_init_fields_fresh(
                                    value,
                                    ty,
                                    fields,
                                    registry,
                                    copies,
                                    struct_copies,
                                    hir_functions,
                                    private_dup_overloads,
                                    borrow,
                                    0,
                                ) || !expr_uses_struct_safely(
                                    value,
                                    acc,
                                    fields,
                                    registry,
                                    type_value_kinds,
                                    copies,
                                    struct_copies,
                                    true,
                                    borrow,
                                ) {
                                    return false;
                                }
                            }
                            _ => return false,
                        },
                        HirExprKind::FieldAccess { .. }
                            if is_value_struct_field_chain(target, acc, registry, type_value_kinds) =>
                        {
                            if !is_primitive(target.ty)
                                || !expr_uses_struct_safely(
                                    value,
                                    acc,
                                    fields,
                                    registry,
                                    type_value_kinds,
                                    copies,
                                    struct_copies,
                                    true,
                                    borrow,
                                )
                            {
                                return false;
                            }
                        }
                        HirExprKind::Index { receiver, index } if is_owned_array_place(receiver, acc, fields) => {
                            if !is_primitive(target.ty)
                                || !expr_uses_struct_safely(
                                    index,
                                    acc,
                                    fields,
                                    registry,
                                    type_value_kinds,
                                    copies,
                                    struct_copies,
                                    true,
                                    borrow,
                                )
                                || !expr_uses_struct_safely(
                                    value,
                                    acc,
                                    fields,
                                    registry,
                                    type_value_kinds,
                                    copies,
                                    struct_copies,
                                    true,
                                    borrow,
                                )
                            {
                                return false;
                            }
                        }
                        _ => {
                            if !expr_uses_struct_safely(
                                target,
                                acc,
                                fields,
                                registry,
                                type_value_kinds,
                                copies,
                                struct_copies,
                                true,
                                borrow,
                            ) || !expr_uses_struct_safely(
                                value,
                                acc,
                                fields,
                                registry,
                                type_value_kinds,
                                copies,
                                struct_copies,
                                true,
                                borrow,
                            ) {
                                return false;
                            }
                        }
                    },
                    HirStmt::Return(Some(e)) => {
                        if matches!(e.kind, HirExprKind::Local(r) if r == acc) {
                            *acc_returned = true;
                        } else if !expr_uses_struct_safely(
                            e,
                            acc,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            true,
                            borrow,
                        ) {
                            return false;
                        }
                    }
                    HirStmt::Expr(e) => {
                        if tail && matches!(e.kind, HirExprKind::Local(r) if r == acc) {
                            *acc_returned = true;
                        } else if !tail
                            && expr_is_discarded_in_place_mutation(
                                e,
                                acc,
                                fields,
                                registry,
                                type_value_kinds,
                                copies,
                                struct_copies,
                                true,
                                borrow,
                            )
                        {
                            // Non-tail discarded in-place array mutation on `acc`'s owned array field.
                        } else if !expr_uses_struct_safely(
                            e,
                            acc,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            true,
                            borrow,
                        ) {
                            return false;
                        }
                    }
                    HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        ..
                    } => {
                        if !expr_uses_struct_safely(
                            condition,
                            acc,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            true,
                            borrow,
                        ) || !validate_holder_stmts(
                            then_block,
                            tail,
                            acc,
                            ty,
                            fields,
                            source_set,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            hir_functions,
                            private_dup_overloads,
                            borrow,
                            classify_source_init,
                            holder_init,
                            acc_returned,
                        ) {
                            return false;
                        }
                        if let Some(eb) = else_block {
                            if !validate_holder_stmts(
                                eb,
                                tail,
                                acc,
                                ty,
                                fields,
                                source_set,
                                registry,
                                type_value_kinds,
                                copies,
                                struct_copies,
                                hir_functions,
                                private_dup_overloads,
                                borrow,
                                classify_source_init,
                                holder_init,
                                acc_returned,
                            ) {
                                return false;
                            }
                        }
                    }
                    HirStmt::While { condition, body, .. } => {
                        if !expr_uses_struct_safely(
                            condition,
                            acc,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            true,
                            borrow,
                        ) || !validate_holder_stmts(
                            body,
                            false,
                            acc,
                            ty,
                            fields,
                            source_set,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            hir_functions,
                            private_dup_overloads,
                            borrow,
                            classify_source_init,
                            holder_init,
                            acc_returned,
                        ) {
                            return false;
                        }
                    }
                    HirStmt::Loop { body, .. } => {
                        if !validate_holder_stmts(
                            body,
                            false,
                            acc,
                            ty,
                            fields,
                            source_set,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            hir_functions,
                            private_dup_overloads,
                            borrow,
                            classify_source_init,
                            holder_init,
                            acc_returned,
                        ) {
                            return false;
                        }
                    }
                    HirStmt::For { iterable, body, .. } => {
                        if !expr_uses_struct_safely(
                            iterable,
                            acc,
                            fields,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            true,
                            borrow,
                        ) || !validate_holder_stmts(
                            body,
                            false,
                            acc,
                            ty,
                            fields,
                            source_set,
                            registry,
                            type_value_kinds,
                            copies,
                            struct_copies,
                            hir_functions,
                            private_dup_overloads,
                            borrow,
                            classify_source_init,
                            holder_init,
                            acc_returned,
                        ) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            true
        }

        if !validate_holder_stmts(
            &func.body,
            true,
            acc,
            ty,
            &fields,
            &source_set,
            registry,
            type_value_kinds,
            copies,
            struct_copies,
            hir_functions,
            private_dup_overloads,
            borrow,
            &classify_source_init,
            &mut holder_init,
            &mut acc_returned,
        ) {
            continue;
        }
        let Some(init_kind) = holder_init else {
            continue;
        };
        sites.transfer_holders.insert(acc, (fields.clone(), ty, init_kind));
        if !acc_returned {
            sites.transfer_holder_final_drop.insert(acc, (fields.clone(), ty));
        }
        for nx in sources {
            if let Some(entry) = cand_sources.remove(&nx) {
                sites.transfer_sources.insert(nx, entry);
            }
        }
    }

    // Step 2b: discover and validate plain scalar-element array transfers
    // (`var buf: [i64] = []; while ...: var a = buf; a.push(j); ...; buf = a`)
    // where `var a = buf` kept its `rt_array_copy` (not elided in `let_locals`).
    let mut array_cand_sources: HashMap<usize, (usize, TypeId)> = HashMap::new();
    let mut array_holder_to_sources: HashMap<usize, Vec<usize>> = HashMap::new();
    #[allow(clippy::too_many_arguments)]
    fn find_array_transfer_sources(
        stmts: &[HirStmt],
        nparams: usize,
        local_ty: &dyn Fn(usize) -> TypeId,
        let_counts: &HashMap<usize, usize>,
        total_mentions: &HashMap<usize, usize>,
        sites: &ArrayMoveSites,
        registry: &TypeRegistry,
        copies: &HashSet<usize>,
        borrow: &BorrowSummary,
        cand_sources: &mut HashMap<usize, (usize, TypeId)>,
        holder_to_sources: &mut HashMap<usize, Vec<usize>>,
    ) {
        for (i, stmt) in stmts.iter().enumerate() {
            if let HirStmt::Let {
                local_index: a,
                value: Some(init),
                ..
            } = stmt
            {
                let a = *a;
                let ty = local_ty(a);
                let init_fresh = array_fresh_expr_ok(init, ty, registry, borrow) || is_place(&init.kind);
                if a >= nparams
                    && let_counts.get(&a) == Some(&1)
                    && is_scalar_array_ty(registry, ty)
                    && !sites.captured_locals.contains(&a)
                    && !sites.block_release_locals.contains(&a)
                    && !sites.let_locals.contains(&a)
                    && init_fresh
                {
                    let later: usize = stmts[i + 1..].iter().map(|s| count_mentions_stmt(s, a)).sum();
                    if total_mentions.get(&a) == Some(&(later + 1)) {
                        let mut transfer_pos: Option<(usize, usize)> = None;
                        for (k, s) in stmts[i + 1..].iter().enumerate() {
                            if let HirStmt::Assign { target, value } = s {
                                if let (HirExprKind::Local(buf), HirExprKind::Local(v)) = (&target.kind, &value.kind) {
                                    if *v == a && *buf >= nparams && *buf != a && local_ty(*buf) == ty {
                                        transfer_pos = Some((i + 1 + k, *buf));
                                        break;
                                    }
                                }
                            }
                        }
                        if let Some((t_idx, buf)) = transfer_pos {
                            let dead_after_transfer =
                                stmts[t_idx + 1..].iter().all(|s| count_mentions_stmt(s, a) == 0);
                            let safe_before_transfer = stmts[i + 1..t_idx]
                                .iter()
                                .all(|s| stmt_uses_array_safely(s, a, copies, false, borrow));
                            if dead_after_transfer && safe_before_transfer {
                                cand_sources.insert(a, (buf, ty));
                                holder_to_sources.entry(buf).or_default().push(a);
                            }
                        }
                    }
                }
            }
            for child in child_stmt_lists(stmt) {
                find_array_transfer_sources(
                    child,
                    nparams,
                    local_ty,
                    let_counts,
                    total_mentions,
                    sites,
                    registry,
                    copies,
                    borrow,
                    cand_sources,
                    holder_to_sources,
                );
            }
        }
    }
    find_array_transfer_sources(
        &func.body,
        nparams,
        &local_ty,
        &let_counts,
        &total_mentions,
        sites,
        registry,
        copies,
        borrow,
        &mut array_cand_sources,
        &mut array_holder_to_sources,
    );

    for (buf, sources) in array_holder_to_sources {
        let ty = local_ty(buf);
        if buf < nparams
            || let_counts.get(&buf) != Some(&1)
            || !is_scalar_array_ty(registry, ty)
            || sites.captured_locals.contains(&buf)
            || sites.block_release_locals.contains(&buf)
            || sites.let_locals.contains(&buf)
        {
            continue;
        }
        let source_set: HashSet<usize> = sources.iter().copied().collect();
        let mut saw_let = false;
        let mut buf_returned = false;
        if !validate_array_holder_stmts(
            &func.body,
            true,
            buf,
            ty,
            &source_set,
            &sites.let_locals,
            registry,
            copies,
            borrow,
            &mut saw_let,
            &mut buf_returned,
        ) || !saw_let
        {
            continue;
        }
        sites.array_transfer_holders.insert(buf, ty);
        if !buf_returned {
            sites.array_transfer_holder_final_drop.insert(buf, ty);
        }
        for a in sources {
            if let Some(entry) = array_cand_sources.remove(&a) {
                sites.array_transfer_sources.insert(a, entry);
            }
        }
    }

    if sites.transfer_sources.is_empty() && sites.array_transfer_sources.is_empty() {
        return;
    }

    // Step 3: record early exits (`break`/`continue`/`return`) that leave the
    // declaring list of an active `transfer_sources` / `array_transfer_sources`
    // local (or non-returned `*_holder_final_drop` local on `return` / loop exit).
    struct TransferExitWalk<'a> {
        sites: &'a mut ArrayMoveSites,
        // `(local_index, loop_depth, fields, ty)`
        active: Vec<(usize, usize, Vec<super::object_borrow::OwnedField>, TypeId)>,
        // `(local_index, loop_depth, ty)`
        active_arrays: Vec<(usize, usize, TypeId)>,
        loop_depth: usize,
    }
    impl TransferExitWalk<'_> {
        fn walk(&mut self, stmts: &[HirStmt]) {
            let mark = self.active.len();
            let array_mark = self.active_arrays.len();
            for stmt in stmts {
                match stmt {
                    HirStmt::Let {
                        local_index, value, ..
                    } => {
                        // Walk initializer BEFORE pushing `local_index` onto
                        // `self.active`: an exit inside `value` fires before
                        // `local_index` is bound.
                        if let Some(v) = value {
                            self.walk_expr(v);
                        }
                        if value.is_some() {
                            if let Some((_, fields, ty, _)) = self.sites.transfer_sources.get(local_index).cloned() {
                                self.active.push((*local_index, self.loop_depth, fields, ty));
                            } else if let Some((fields, ty)) =
                                self.sites.transfer_holder_final_drop.get(local_index).cloned()
                            {
                                self.active.push((*local_index, self.loop_depth, fields, ty));
                            }
                            if let Some((_, ty)) = self.sites.array_transfer_sources.get(local_index).copied() {
                                self.active_arrays.push((*local_index, self.loop_depth, ty));
                            } else if let Some(ty) =
                                self.sites.array_transfer_holder_final_drop.get(local_index).copied()
                            {
                                self.active_arrays.push((*local_index, self.loop_depth, ty));
                            }
                        }
                    }
                    HirStmt::Return(expr) => {
                        if let Some(e) = expr {
                            self.walk_expr(e);
                        }
                        let key = stmt as *const HirStmt as usize;
                        let leaving: Vec<_> = self
                            .active
                            .iter()
                            .rev()
                            .map(|(l, _, f, t)| (*l, f.clone(), *t))
                            .collect();
                        if !leaving.is_empty() {
                            self.sites.transfer_exit_locals.insert(key, leaving);
                        }
                        let leaving_arrays: Vec<_> = self.active_arrays.iter().rev().map(|(l, _, t)| (*l, *t)).collect();
                        if !leaving_arrays.is_empty() {
                            self.sites.array_transfer_exit_locals.insert(key, leaving_arrays);
                        }
                    }
                    HirStmt::Break | HirStmt::Continue => {
                        let depth = self.loop_depth;
                        let key = stmt as *const HirStmt as usize;
                        let leaving: Vec<_> = self
                            .active
                            .iter()
                            .rev()
                            .filter(|(_, d, _, _)| *d == depth)
                            .map(|(l, _, f, t)| (*l, f.clone(), *t))
                            .collect();
                        if !leaving.is_empty() {
                            self.sites.transfer_exit_locals.insert(key, leaving);
                        }
                        let leaving_arrays: Vec<_> = self
                            .active_arrays
                            .iter()
                            .rev()
                            .filter(|(_, d, _)| *d == depth)
                            .map(|(l, _, t)| (*l, *t))
                            .collect();
                        if !leaving_arrays.is_empty() {
                            self.sites.array_transfer_exit_locals.insert(key, leaving_arrays);
                        }
                    }
                    HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        ..
                    } => {
                        self.walk_expr(condition);
                        self.walk(then_block);
                        if let Some(eb) = else_block {
                            self.walk(eb);
                        }
                    }
                    HirStmt::While { condition, body, .. } => {
                        // `lower_stmt_kind` pushes the loop frame before lowering
                        // `condition`, so `break`/`continue` in `condition` target
                        // this loop, not an enclosing one.
                        self.loop_depth += 1;
                        self.walk_expr(condition);
                        self.walk(body);
                        self.loop_depth -= 1;
                    }
                    HirStmt::Loop { body, .. } => {
                        self.loop_depth += 1;
                        self.walk(body);
                        self.loop_depth -= 1;
                    }
                    HirStmt::For { iterable, body, .. } => {
                        // `iterable` is lowered before `push_loop`, so exits
                        // inside it target the enclosing loop.
                        self.walk_expr(iterable);
                        self.loop_depth += 1;
                        self.walk(body);
                        self.loop_depth -= 1;
                    }
                    HirStmt::Defer { .. } => {}
                    _ => {
                        for e in stmt_direct_exprs(stmt) {
                            self.walk_expr(e);
                        }
                    }
                }
            }
            self.active.truncate(mark);
            self.active_arrays.truncate(array_mark);
        }

        fn walk_expr(&mut self, expr: &HirExpr) {
            match &expr.kind {
                HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. } => {}
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                    self.walk(stmts);
                }
                _ => {
                    let mut children = Vec::new();
                    expr_children(expr, &mut children);
                    for c in children {
                        self.walk_expr(c);
                    }
                }
            }
        }
    }
    let mut walk = TransferExitWalk {
        sites,
        active: Vec::new(),
        active_arrays: Vec::new(),
        loop_depth: 0,
    };
    walk.walk(&func.body);
}

/// The "take" idiom on an array field (`r` a local or the `me` receiver):
///
/// ```text
/// var x = r.f      # (or `x = r.f`) read the field place
/// r.f = []         # IMMEDIATELY overwritten with a fresh empty literal
/// ...x mutated in place...
/// r.f = x          # stored back; x dead afterwards
/// ```
///
/// After the overwrite `r.f` no longer holds the old buffer, so a `Let` take
/// moves it into `x` instead of an `rt_array_copy`. Nothing frees that copy
/// on the JIT lane, and nothing frees the buffer the overwrite drops either.
/// The result equals mutating `r.f` in place, which compiled code already
/// does. (An `Assign` take already moves: assignment never copies.)
///
/// The store back hands `x` over (no `rt_array_copy`) when every value `x`
/// ever holds is a fresh literal or a take, and every other use of `x` is in
/// place (`stmt_uses_local_in_place`). It also needs the store back to be the
/// only one and the last use of `x`, outside any loop. `x`'s buffer then has
/// no other holder, so the field becomes its only owner.
///
/// Excluded: a root whose field stores may `rt_array_free` the replaced
/// buffer (`field_release_structs`), since `r.f = []` would then free the
/// buffer `x` now holds.
/// Bug: doc/08_tracking/bug/jit_take_field_array_idiom_copies_and_leaks_surface_2026-11-23.md
fn collect_take_sites(a: &Analysis<'_>, body: &[HirStmt], sites: &mut ArrayMoveSites) {
    let mut takes: Vec<(usize, *const HirStmt)> = Vec::new();
    find_takes(a, body, sites, &mut takes);
    let take_stmts: HashSet<*const HirStmt> = takes.iter().map(|(_, p)| *p).collect();
    let locals: HashSet<usize> = takes.iter().map(|(x, _)| *x).collect();
    for x in locals {
        if x < a.nparams || a.closure_locals.contains(&x) {
            continue;
        }
        let mut ev = TakeUses::default();
        if scan_take_uses(body, x, &take_stmts, 0, &mut ev) && ev.stores == [ev.count - 1] && !ev.store_in_loop {
            sites.field_store_locals.insert(x);
        }
    }
}

/// `x = r.f` / `Let x = r.f` immediately followed by `r.f = []`.
fn find_takes(a: &Analysis<'_>, stmts: &[HirStmt], sites: &mut ArrayMoveSites, out: &mut Vec<(usize, *const HirStmt)>) {
    for (i, stmt) in stmts.iter().enumerate() {
        for child in child_stmt_lists(stmt) {
            find_takes(a, child, sites, out);
        }
        let (x, value, is_let) = match stmt {
            HirStmt::Let {
                local_index,
                value: Some(value),
                ..
            } => (*local_index, value, true),
            HirStmt::Assign { target, value } => match target.kind {
                HirExprKind::Local(x) => (x, value, false),
                _ => continue,
            },
            _ => continue,
        };
        let HirExprKind::FieldAccess { receiver, field_index } = &value.kind else {
            continue;
        };
        let HirExprKind::Local(r) = receiver.kind else {
            continue;
        };
        if r == x || !a.let_is_array(x, value) || sites.field_release_structs.contains(&r) {
            continue;
        }
        let overwritten_empty = matches!(stmts.get(i + 1), Some(HirStmt::Assign { target, value })
            if matches!(&target.kind, HirExprKind::FieldAccess { receiver, field_index: g }
                    if *g == *field_index && matches!(receiver.kind, HirExprKind::Local(q) if q == r))
                && matches!(&value.kind, HirExprKind::Array(items) if items.is_empty()));
        if !overwritten_empty {
            continue;
        }
        if is_let && a.let_counts.get(&x) == Some(&1) && !a.closure_locals.contains(&x) {
            sites.let_locals.insert(x);
        }
        out.push((x, stmt as *const HirStmt));
    }
}

#[derive(Default)]
struct TakeUses {
    /// Statements mentioning `x`, in pre-order.
    count: usize,
    /// Event positions of `<field> = x` stores.
    stores: Vec<usize>,
    store_in_loop: bool,
}

/// Classify every mention of `x`; false when one is not allowed (see
/// `collect_take_sites`).
fn scan_take_uses(
    stmts: &[HirStmt],
    x: usize,
    takes: &HashSet<*const HirStmt>,
    loop_depth: usize,
    ev: &mut TakeUses,
) -> bool {
    let fresh = |v: &HirExpr| {
        matches!(&v.kind, HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. }) && count_mentions_expr(v, x) == 0
    };
    for stmt in stmts {
        if count_mentions_stmt(stmt, x) == 0 {
            continue;
        }
        let ok = match stmt {
            HirStmt::Let {
                local_index,
                value: Some(value),
                ..
            } if *local_index == x => fresh(value) || takes.contains(&(stmt as *const HirStmt)),
            HirStmt::Assign { target, value } if matches!(target.kind, HirExprKind::Local(t) if t == x) => {
                fresh(value) || takes.contains(&(stmt as *const HirStmt))
            }
            HirStmt::Assign { target, value }
                if matches!(target.kind, HirExprKind::FieldAccess { .. })
                    && matches!(value.kind, HirExprKind::Local(o) if o == x)
                    && count_mentions_expr(target, x) == 0 =>
            {
                ev.stores.push(ev.count);
                ev.store_in_loop |= loop_depth > 0;
                true
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                if !expr_uses_local_in_place(condition, x) {
                    return false;
                }
                if !scan_take_uses(then_block, x, takes, loop_depth, ev) {
                    return false;
                }
                if let Some(b) = else_block {
                    if !scan_take_uses(b, x, takes, loop_depth, ev) {
                        return false;
                    }
                }
                continue;
            }
            HirStmt::While { condition, body, .. } => {
                if !expr_uses_local_in_place(condition, x) || !scan_take_uses(body, x, takes, loop_depth + 1, ev) {
                    return false;
                }
                continue;
            }
            HirStmt::Loop { body, .. } => {
                if !scan_take_uses(body, x, takes, loop_depth + 1, ev) {
                    return false;
                }
                continue;
            }
            _ => stmt_uses_local_in_place(stmt, x),
        };
        if !ok {
            return false;
        }
        ev.count += 1;
    }
    true
}

/// Statement lists nested directly in `stmt` (not expression-embedded blocks).
pub(super) fn child_stmt_lists(stmt: &HirStmt) -> Vec<&[HirStmt]> {
    match stmt {
        HirStmt::If {
            then_block, else_block, ..
        } => {
            let mut out: Vec<&[HirStmt]> = vec![then_block];
            if let Some(b) = else_block {
                out.push(b);
            }
            out
        }
        HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } | HirStmt::Defer { body } => {
            vec![body]
        }
        _ => Vec::new(),
    }
}

/// Builtin array methods that read or mutate their receiver in place and
/// never retain it.
const IN_PLACE_ARRAY_METHODS: &[&str] = &[
    "write_span", "push", "pop", "len", "fill", "clear", "insert", "remove", "swap", "reverse", "truncate",
];

/// True when every mention of local `x` in `stmt` is in place: the receiver
/// of an `IN_PLACE_ARRAY_METHODS` call or the base of an index. A bare read,
/// a capture, a call/struct argument or any unrecognised statement is not.
fn stmt_uses_local_in_place(stmt: &HirStmt, x: usize) -> bool {
    if count_mentions_stmt(stmt, x) == 0 {
        return true;
    }
    match stmt {
        HirStmt::Expr(e) => expr_uses_local_in_place(e, x),
        HirStmt::Assign { target, value } => {
            let target_ok = match &target.kind {
                HirExprKind::Local(t) => *t != x,
                _ => expr_uses_local_in_place(target, x),
            };
            target_ok && expr_uses_local_in_place(value, x)
        }
        HirStmt::Let { local_index, value, .. } => {
            *local_index != x && value.as_ref().is_none_or(|v| expr_uses_local_in_place(v, x))
        }
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_uses_local_in_place(condition, x)
                && then_block.iter().all(|s| stmt_uses_local_in_place(s, x))
                && else_block
                    .as_ref()
                    .is_none_or(|b| b.iter().all(|s| stmt_uses_local_in_place(s, x)))
        }
        HirStmt::While { condition, body, .. } => {
            expr_uses_local_in_place(condition, x) && body.iter().all(|s| stmt_uses_local_in_place(s, x))
        }
        _ => false,
    }
}

fn expr_uses_local_in_place(e: &HirExpr, x: usize) -> bool {
    if count_mentions_expr(e, x) == 0 {
        return true;
    }
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if matches!(receiver.kind, HirExprKind::Local(r) if r == x)
            && IN_PLACE_ARRAY_METHODS.contains(&method.as_str()) =>
        {
            args.iter().all(|a| expr_uses_local_in_place(a, x))
        }
        // `other.write_span(x, ...)` copies elements out of `x`; it keeps no
        // reference to `x`'s buffer.
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if method == "write_span" && matches!(args.first().map(|a| &a.kind), Some(HirExprKind::Local(s)) if *s == x) => {
            expr_uses_local_in_place(receiver, x) && args[1..].iter().all(|a| expr_uses_local_in_place(a, x))
        }
        HirExprKind::Index { receiver, index } if matches!(receiver.kind, HirExprKind::Local(r) if r == x) => {
            expr_uses_local_in_place(index, x)
        }
        HirExprKind::Local(_)
        | HirExprKind::Lambda { .. }
        | HirExprKind::LetIn { .. }
        | HirExprKind::Block(_)
        | HirExprKind::UnsafeBlock { .. } => false,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().all(|c| expr_uses_local_in_place(c, x))
        }
    }
}

fn var_locals_of(func: &HirFunction) -> HashSet<usize> {
    let nparams = func.params.len();
    func.locals
        .iter()
        .enumerate()
        .filter(|(_, l)| l.is_mutable())
        .map(|(i, _)| nparams + i)
        .collect()
}

fn is_place(kind: &HirExprKind) -> bool {
    matches!(
        kind,
        HirExprKind::Local(_) | HirExprKind::Global(_) | HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. }
    )
}

fn is_primitive(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::VOID
            | TypeId::BOOL
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::F32
            | TypeId::F64
            | TypeId::STRING
            | TypeId::NIL
    )
}

impl<'a> Analysis<'a> {
    fn is_array(&self, ty: TypeId) -> bool {
        self.registry.get_array_element(ty).is_some()
    }

    /// Mirrors the `is_array_place_alias` type test in `lowering_stmt.rs`
    /// (declared slot type, then initializer type).
    fn let_is_array(&self, local_index: usize, value: &HirExpr) -> bool {
        self.is_array(self.local_ty(local_index)) || self.is_array(value.ty)
    }

    fn is_value_struct(&self, ty: TypeId) -> bool {
        let Some(name) = self.registry.get_type_name(ty) else {
            return false;
        };
        self.type_value_kinds.get(name) == Some(&true) && matches!(self.registry.get(ty), Some(HirType::Struct { .. }))
    }

    /// A literal of this type may lower to an `@inject` constructor call that
    /// stores its arguments uncopied; treat its arguments as escaping.
    fn has_inject_ctor(&self, ty: TypeId) -> bool {
        self.registry
            .get_type_name(ty)
            .is_some_and(|name| self.inject_functions.contains_key(&format!("{name}.new")))
    }

    fn array_slot(&self, struct_ty: TypeId, index: usize, arg: &HirExpr) -> bool {
        self.is_array(arg.ty) || self.struct_field_ty(struct_ty, index).is_some_and(|t| self.is_array(t))
    }

    /// Primitive argument into a primitive (or undeclared) slot: no buffer.
    fn primitive_slot(&self, struct_ty: TypeId, index: usize, arg: &HirExpr) -> bool {
        is_primitive(arg.ty) && self.struct_field_ty(struct_ty, index).map_or(true, is_primitive)
    }

    fn struct_field_ty(&self, struct_ty: TypeId, index: usize) -> Option<TypeId> {
        match self.registry.get(struct_ty) {
            Some(HirType::Struct { fields, .. }) => fields.get(index).map(|(_, t)| *t),
            _ => None,
        }
    }

    fn local_ty(&self, idx: usize) -> TypeId {
        self.local_tys.get(idx).copied().unwrap_or(TypeId::ANY)
    }

    fn disqualify(&mut self, idx: usize) {
        self.disqualified.insert(idx);
        self.release_bad.insert(idx);
    }

    /// Disqualify `idx` as a move source only; field release has its own
    /// write rules (`release_write_ok`, `release_field_store_ok`).
    fn disqualify_move_only(&mut self, idx: usize) {
        self.disqualified.insert(idx);
    }

    /// Declared fields of a concrete (non-generic) struct/class type.
    fn release_struct_fields(&self, ty: TypeId) -> Option<&'a [(String, TypeId)]> {
        match self.registry.get(ty) {
            Some(HirType::Struct {
                fields,
                is_generic_template: false,
                ..
            }) => Some(fields.as_slice()),
            _ => None,
        }
    }

    /// Rule (1): a write to a field-release candidate must be a full struct
    /// literal of its own type whose array-typed fields all get private buffers.
    fn release_write_ok(&mut self, idx: usize, value: Option<&HirExpr>) -> bool {
        let Some(value) = value else { return false };
        let Some(decl) = self.release_struct_fields(self.local_ty(idx)) else {
            return false;
        };
        let ok = match &value.kind {
            HirExprKind::StructInit { ty, fields } => {
                *ty == self.local_ty(idx)
                    && !self.has_inject_ctor(*ty)
                    && fields.len() == decl.len()
                    && fields.iter().zip(decl).all(|(f, (_, fty))| {
                        if !self.is_array(*fty) || struct_arg_gets_private_buffer(&f.kind, true, &self.handed_over) {
                            return true;
                        }
                        if matches!(self.registry.get(*fty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
                            && fresh_array_call_name(f).is_some_and(|name| {
                                let elem = self.registry.get_array_element(*fty);
                                self.borrow.and_then(|b| b.returns_fresh(name)) == elem
                            })
                        {
                            return true;
                        }
                        if self.is_planned_scalar_snapshot(f, *fty) {
                            self.snapshot_holders.insert(idx);
                            return true;
                        }
                        false
                    })
            }
            _ => false,
        };
        if ok {
            // Nested inline value-struct literals (`O(s: S(buf: b, n: i))`):
            // their buffers are released only when EVERY write created them.
            let mut snapshot = false;
            let nested = self.inline_owned(value, false, &mut snapshot);
            if snapshot {
                self.nested_snapshot_holders.insert(idx);
            }
            let met = match self.nested_owned.get(&idx) {
                Some(prev) => super::object_borrow::meet_owned(prev, &nested),
                None => nested,
            };
            self.nested_owned.insert(idx, met);
        }
        ok
    }

    /// `f` is an array place the stored-copy planner snapshots into a
    /// scalar-element array slot `fty`: the slot gets a private buffer.
    fn is_planned_scalar_snapshot(&self, f: &HirExpr, fty: TypeId) -> bool {
        is_place(&f.kind)
            && matches!(self.registry.get(fty), Some(HirType::Array { element, .. }) if is_release_scalar(*element))
            && self
                .copies
                .is_some_and(|sites| sites.contains(&(f as *const HirExpr as usize)))
    }

    /// The buffers a struct literal creates inside its inline nested
    /// value-struct field literals: a field declared as a value struct with no
    /// `@inject` constructor, initialised by a literal of exactly that type
    /// (lowering builds it in place, `is_inline_struct_literal_block`), owns
    /// its scalar-array fields that get a private buffer (fresh literal,
    /// handed-over `var`, planned snapshot) and, recursively, its own inline
    /// nested literals. `own_arrays` is false at the root, whose array fields
    /// the caller already plans. Shells are never owned. `snapshot` records
    /// whether a planned snapshot was found.
    fn inline_owned(
        &self,
        value: &HirExpr,
        own_arrays: bool,
        snapshot: &mut bool,
    ) -> Vec<super::object_borrow::OwnedField> {
        use super::object_borrow::{OwnedField, OwnedKind};
        let HirExprKind::StructInit { ty, fields } = &value.kind else {
            return Vec::new();
        };
        let Some(decl) = self.release_struct_fields(*ty) else {
            return Vec::new();
        };
        if fields.len() != decl.len() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (index, (f, (_, fty))) in fields.iter().zip(decl).enumerate() {
            let scalar_array =
                matches!(self.registry.get(*fty), Some(HirType::Array { element, .. }) if is_release_scalar(*element));
            if scalar_array {
                if !own_arrays {
                    continue;
                }
                let fresh = struct_arg_gets_private_buffer(&f.kind, true, &self.handed_over);
                let snap = !fresh && self.is_planned_scalar_snapshot(f, *fty);
                if fresh || snap {
                    *snapshot |= snap;
                    out.push(OwnedField {
                        index,
                        ty: *fty,
                        kind: OwnedKind::Array,
                    });
                }
            } else if self.is_value_struct(*fty)
                && !self.has_inject_ctor(*fty)
                && matches!(&f.kind, HirExprKind::StructInit { ty: lit, .. } if lit == fty)
            {
                let sub = self.inline_owned(f, true, snapshot);
                if !sub.is_empty() {
                    out.push(OwnedField {
                        index,
                        ty: *fty,
                        kind: OwnedKind::Inline(sub),
                    });
                }
            }
        }
        out
    }

    /// Rule (2): what an `st.f = value` store into an array-typed field may be.
    fn release_field_store_ok(&self, target: &HirExpr, value: &HirExpr) -> bool {
        matches!(
            value.kind,
            HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_)
        ) || field_store_source(self, target, value).is_some()
            || is_place(&value.kind)
            || matches!(self.registry.get(target.ty), Some(HirType::Array { element, .. }) if is_release_scalar(*element)
                && fresh_array_call_name(value)
                    .is_some_and(|name| self.borrow.and_then(|b| b.returns_fresh(name)) == Some(*element)))
    }

    fn owned(&self, idx: usize) -> bool {
        if idx < self.nparams || self.disqualified.contains(&idx) {
            return false;
        }
        let ty = self.local_ty(idx);
        self.is_array(ty) || self.is_value_struct(ty)
    }

    /// A write keeps `idx` uniquely owned only when it produces a fresh or
    /// privately owned buffer.
    fn write_keeps_unique(&self, idx: usize, value: &HirExpr, is_let: bool) -> bool {
        if idx < self.nparams {
            return false;
        }
        let local_is_array = self.is_array(self.local_ty(idx));
        match &value.kind {
            HirExprKind::StructInit { ty, fields } => {
                // Every non-primitive slot must get a private buffer: an
                // `Any`/generic slot can hold an array the literal does not
                // copy, and a nested aggregate is not tracked (accepted loss).
                self.is_value_struct(*ty)
                    && !self.has_inject_ctor(*ty)
                    && fields.iter().enumerate().all(|(i, f)| {
                        self.primitive_slot(*ty, i, f)
                            || struct_arg_gets_private_buffer(&f.kind, self.array_slot(*ty, i, f), &self.handed_over)
                    })
            }
            HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_) => local_is_array,
            // Only a `Let` copies an array place (lowering_stmt.rs); `Assign`
            // stores the handle as is.
            kind if is_place(kind) => is_let && local_is_array,
            _ => false,
        }
    }

    // ---- pass 1: ownership -------------------------------------------------

    fn scan_stmts(&mut self, stmts: &[HirStmt]) {
        self.scan_stmts_with_standalone(stmts, true);
    }

    fn scan_stmts_with_standalone(&mut self, stmts: &[HirStmt], standalone_ok: bool) {
        for stmt in stmts {
            self.scan_stmt_with_standalone(stmt, standalone_ok);
        }
    }

    fn scan_stmt_with_standalone(&mut self, stmt: &HirStmt, standalone_ok: bool) {
        match stmt {
            HirStmt::Let { local_index, value, .. } => {
                *self.let_counts.entry(*local_index).or_insert(0) += 1;
                if !self.release_write_ok(*local_index, value.as_ref()) {
                    self.release_bad.insert(*local_index);
                }
                if let Some(value) = value {
                    if !self.write_keeps_unique(*local_index, value, true) {
                        self.disqualify_move_only(*local_index);
                    }
                    let array_place = is_place(&value.kind) && self.let_is_array(*local_index, value);
                    self.scan_expr_with_standalone(
                        value,
                        if array_place { Ctx::PlaceInit } else { Ctx::Bare },
                        standalone_ok,
                    );
                }
            }
            HirStmt::Assign { target, value } => {
                let rhs_standalone = standalone_ok
                    && matches!(&target.kind, HirExprKind::Local(dst) if count_mentions_expr(value, *dst) == 0);
                match &target.kind {
                    HirExprKind::Local(idx) => {
                        if !self.release_write_ok(*idx, Some(value)) {
                            self.release_bad.insert(*idx);
                        }
                        if !self.write_keeps_unique(*idx, value, false) {
                            self.disqualify_move_only(*idx);
                        }
                    }
                    HirExprKind::FieldAccess { receiver, .. } => {
                        // `s.f = arr` makes `s.f` share `arr`'s buffer.
                        if !is_primitive(value.ty) {
                            if let Some(root) = root_local(receiver) {
                                self.disqualify_move_only(root);
                                self.field_mutations.insert(root);
                                let direct = matches!(receiver.kind, HirExprKind::Local(r) if r == root);
                                if direct
                                    && self.is_array(target.ty)
                                    && (!standalone_ok || !self.release_field_store_ok(target, value))
                                {
                                    self.release_bad.insert(root);
                                }
                            }
                        }
                        self.scan_expr(receiver, Ctx::ProjectionBase);
                    }
                    HirExprKind::Index { receiver, index } => {
                        self.scan_expr(receiver, Ctx::ProjectionBase);
                        self.scan_expr(index, Ctx::Bare);
                    }
                    _ => self.scan_expr(target, Ctx::Bare),
                }
                if let Some(o) = field_store_source(self, target, value) {
                    *self.struct_arg_counts.entry(o).or_insert(0) += 1;
                    *self.field_store_counts.entry(o).or_insert(0) += 1;
                    self.scan_expr(value, Ctx::StructArg);
                } else {
                    self.scan_expr_with_standalone(value, Ctx::Bare, rhs_standalone);
                }
            }
            HirStmt::Expr(e) => self.scan_expr_with_standalone(e, Ctx::Stmt, standalone_ok),
            HirStmt::Return(Some(e)) => self.scan_expr_with_standalone(e, Ctx::Return, standalone_ok),
            HirStmt::Return(None) | HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } => {}
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                self.scan_expr(condition, Ctx::Bare);
                self.scan_stmts_with_standalone(then_block, standalone_ok);
                if let Some(else_block) = else_block {
                    self.scan_stmts_with_standalone(else_block, standalone_ok);
                }
            }
            HirStmt::While { condition, body, .. } => {
                self.scan_expr(condition, Ctx::Bare);
                self.scan_stmts_with_standalone(body, standalone_ok);
            }
            HirStmt::Loop { body, .. } => self.scan_stmts_with_standalone(body, standalone_ok),
            HirStmt::For {
                pattern_local,
                iterable,
                body,
                ..
            } => {
                if let Some(idx) = pattern_local {
                    self.disqualify(*idx);
                }
                self.scan_expr(iterable, Ctx::Bare);
                self.scan_stmts_with_standalone(body, standalone_ok);
            }
            HirStmt::Assert { condition, .. }
            | HirStmt::Assume { condition, .. }
            | HirStmt::Admit { condition, .. } => self.scan_expr(condition, Ctx::Bare),
            HirStmt::Calc { steps } => {
                for step in steps {
                    self.scan_expr(&step.expr, Ctx::Bare);
                }
            }
            HirStmt::InlineAsm { operands, .. } => {
                for op in operands {
                    self.scan_expr(&op.expr, Ctx::Bare);
                }
            }
            // Deferred code runs at every exit and is not ordered with the
            // forward scan; give up on the whole function.
            HirStmt::Defer { .. } => self.poisoned = true,
        }
    }

    fn scan_expr(&mut self, e: &HirExpr, ctx: Ctx) {
        self.scan_expr_with_standalone(e, ctx, false);
    }

    fn scan_expr_with_standalone(&mut self, e: &HirExpr, ctx: Ctx, standalone: bool) {
        match &e.kind {
            HirExprKind::Local(idx) => {
                if matches!(ctx, Ctx::Bare | Ctx::Stmt) {
                    self.disqualify(*idx);
                }
            }
            HirExprKind::FieldAccess { receiver, .. } => {
                if let HirExprKind::Local(idx) = &receiver.kind {
                    if matches!(ctx, Ctx::Bare | Ctx::Stmt) && !is_primitive(e.ty) {
                        self.disqualify(*idx);
                    }
                } else {
                    // A nested place read (`o.s.buf`) can become a second
                    // holder of a buffer an inline nested literal owns
                    // (`inline_owned`): rule (3) for those buffers only.
                    if matches!(ctx, Ctx::Bare | Ctx::Stmt) && !is_primitive(e.ty) {
                        if let Some(root) = root_local(receiver) {
                            self.nested_read_roots.insert(root);
                        }
                    }
                    self.scan_expr(receiver, Ctx::ProjectionBase);
                }
            }
            HirExprKind::Index { receiver, index } => {
                self.scan_expr(receiver, Ctx::ProjectionBase);
                self.scan_expr(index, Ctx::Bare);
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                // `Ctx::Stmt` also reaches the trailing expression statement of
                // a `Block` expression, whose value is NOT discarded. That is
                // safe only because no NON_ESCAPING_ARRAY_METHODS entry returns
                // its receiver; adding one that does (e.g. a chaining `push`)
                // would let `val x = { o.m() }` alias `o` here.
                let non_escaping = self.is_array(receiver.ty)
                    && NON_ESCAPING_ARRAY_METHODS.contains(&method.as_str())
                    && (ctx == Ctx::Stmt || is_primitive(e.ty));
                self.scan_expr(receiver, if non_escaping { Ctx::MethodRecv } else { Ctx::Bare });
                for arg in args {
                    self.scan_expr(arg, Ctx::Bare);
                }
            }
            HirExprKind::StructInit { ty, fields } => {
                let inject_ctor = self.has_inject_ctor(*ty);
                for (i, f) in fields.iter().enumerate() {
                    let array_slot = self.array_slot(*ty, i, f);
                    // Only an argument that gets a private buffer is a
                    // non-escaping read; an uncopied place shares its buffer.
                    if !inject_ctor
                        && array_slot
                        && matches!(f.kind, HirExprKind::Local(_))
                        && struct_arg_gets_private_buffer(&f.kind, array_slot, &self.handed_over)
                    {
                        if let HirExprKind::Local(idx) = &f.kind {
                            *self.struct_arg_counts.entry(*idx).or_insert(0) += 1;
                        }
                        self.scan_expr(f, Ctx::StructArg);
                    } else {
                        self.scan_expr(f, Ctx::Bare);
                    }
                }
            }
            HirExprKind::Lambda { body, captures, .. } => {
                if super::returned_struct_free::expr_has_transient_scope_call(body) {
                    self.has_transient_scope = true;
                }
                for idx in captures {
                    self.closure_locals.insert(*idx);
                    self.disqualify(*idx);
                }
                self.disqualify_all_in_expr(body);
            }
            HirExprKind::GeneratorCreate { body }
            | HirExprKind::FutureCreate { body }
            | HirExprKind::ActorSpawn { body } => {
                self.poisoned = true;
                self.disqualify_all_in_expr(body);
            }
            HirExprKind::Yield(inner) | HirExprKind::Await(inner) => {
                self.poisoned = true;
                self.scan_expr(inner, Ctx::Bare);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                if standalone {
                    if let Some(skip) = borrowed_mut_writeback_skip_indices(stmts, &|cname, pos, nargs| {
                        self.borrow
                            .is_some_and(|b| b.holder_mut_field_release(cname, pos, nargs))
                    }) {
                        for (idx, s) in stmts.iter().enumerate() {
                            if !skip.contains(&idx) {
                                self.scan_stmts_with_standalone(std::slice::from_ref(s), idx == 0);
                            }
                        }
                        return;
                    }
                }
                self.scan_stmts_with_standalone(stmts, false);
            }
            HirExprKind::LetIn { local_idx, value, body } => {
                self.disqualify(*local_idx);
                self.scan_expr(value, Ctx::Bare);
                self.scan_expr(body, Ctx::Bare);
            }
            HirExprKind::Call { func, args, .. } => {
                let callee_name = match &func.kind {
                    HirExprKind::Global(name) => Some(name.as_str()),
                    _ => None,
                };
                if let Some(name) = callee_name {
                    if super::returned_struct_free::is_transient_scope_call(name) {
                        self.has_transient_scope = true;
                    }
                }
                self.scan_expr(func, Ctx::Bare);
                for (pos, arg) in args.iter().enumerate() {
                    if let Some(cname) = callee_name {
                        if standalone
                            && self
                                .borrow
                                .is_some_and(|b| b.holder_mut_field_release(cname, pos, args.len()))
                        {
                            if let Some(arg_idx) = unwrap_mut_arg_local(arg) {
                                if holder_arg_disjoint_from_siblings(args, pos, arg_idx) {
                                    self.disqualify_move_only(arg_idx);
                                    self.field_mutations.insert(arg_idx);
                                    continue;
                                }
                            }
                        }
                        if let HirExprKind::FieldAccess { receiver, .. } = &arg.kind {
                            if let HirExprKind::Local(root) = &receiver.kind {
                                if let Some(HirType::Array { element, .. }) = self.registry.get(arg.ty) {
                                    if is_release_scalar(*element)
                                        && holder_arg_disjoint_from_siblings(args, pos, *root)
                                        && self.borrow.is_some_and(|b| {
                                            b.param_borrows(cname, pos, args.len(), *element)
                                                || b.holder_mut_copied_array_arg(cname, pos, args.len(), *element)
                                        })
                                    {
                                        self.disqualify_move_only(*root);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    self.scan_expr(arg, Ctx::Bare);
                }
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for child in children {
                    self.scan_expr(child, Ctx::Bare);
                }
            }
        }
    }

    fn disqualify_all_in_expr(&mut self, e: &HirExpr) {
        let mut locals = HashSet::new();
        collect_locals_expr(e, &mut locals);
        self.closure_locals.extend(locals.iter().copied());
        self.disqualified.extend(locals);
    }

    // ---- pass 2: move sites ------------------------------------------------

    fn find_sites(&self, stmts: &[HirStmt], sites: &mut ArrayMoveSites, proven: &mut HashMap<usize, usize>) {
        for (i, stmt) in stmts.iter().enumerate() {
            // Site A: array `Let` from a place rooted at an owned local.
            if let HirStmt::Let {
                local_index,
                value: Some(value),
                ..
            } = stmt
            {
                let array_let = self.let_is_array(*local_index, value);
                let source = match &value.kind {
                    HirExprKind::Local(s) => Some(*s),
                    HirExprKind::FieldAccess { receiver, .. } => match &receiver.kind {
                        HirExprKind::Local(s) => Some(*s),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(s) = source {
                    if array_let
                        && self.let_counts.get(local_index) == Some(&1)
                        && s != *local_index
                        && !self.closure_locals.contains(local_index)
                        && self.owned(s)
                        && dead_after(stmts, i, s)
                    {
                        sites.let_locals.insert(*local_index);
                    }
                }
            }

            // Site B: struct-literal field argument `Local(o)`.
            // Only statements whose expressions run once per execution; a
            // loop condition re-runs and would hand one buffer to two structs.
            let mut args = Vec::new();
            if matches!(
                stmt,
                HirStmt::Let { .. } | HirStmt::Assign { .. } | HirStmt::Expr(_) | HirStmt::Return(Some(_))
            ) {
                for e in stmt_direct_exprs(stmt) {
                    struct_arg_locals(self, e, &mut args);
                }
                if let HirStmt::Assign { target, value } = stmt {
                    if let Some(o) = field_store_source(self, target, value) {
                        args.push(o);
                    }
                }
            }
            // A `return` ends the frame, so nothing after it can observe `o`.
            let is_return = matches!(stmt, HirStmt::Return(Some(_)));
            for o in args {
                if !self.closure_locals.contains(&o)
                    && self.owned(o)
                    && self.is_array(self.local_ty(o))
                    && count_mentions_stmt(stmt, o) == 1
                    && (is_return || dead_after(stmts, i, o))
                {
                    *proven.entry(o).or_insert(0) += 1;
                }
            }

            // Recurse into nested statement lists.
            match stmt {
                HirStmt::If {
                    then_block, else_block, ..
                } => {
                    self.find_sites(then_block, sites, proven);
                    if let Some(else_block) = else_block {
                        self.find_sites(else_block, sites, proven);
                    }
                }
                HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                    self.find_sites(body, sites, proven)
                }
                _ => {}
            }
            for e in stmt_direct_exprs(stmt) {
                self.find_sites_in_expr(e, sites, proven);
            }
        }
    }

    fn find_sites_in_expr(&self, e: &HirExpr, sites: &mut ArrayMoveSites, proven: &mut HashMap<usize, usize>) {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.find_sites(stmts, sites, proven)
            }
            HirExprKind::Lambda { .. } => {}
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for child in children {
                    self.find_sites_in_expr(child, sites, proven);
                }
            }
        }
    }
}

// ---- S1 block-end release ----------------------------------------------------
//
// `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`, Option A
// slice S1. A local is released (`rt_array_free`) when its declaring statement
// list falls through, and only when every mention of it is on an ALLOWLIST.
// The `owned` predicate above is a move-source predicate and stays true for
// uses that leave a second holder (function result, struct-literal hand-over,
// move source), so it is deliberately not reused here.
//
// Slice S2 (design section 5a) widens the allowlist by one mention -- the
// local as an argument of a callee that only borrows it (`BorrowSummary`) --
// and releases on `return` / `break` / `continue` too (`ExitReleaseWalk`).

/// Element types whose arrays hold no heap values: a shallow free is exact.
/// `F32`/`F64` and `U64` are excluded: a float or u64 entering an array is
/// heap-boxed (`RuntimeValue::from_float` / `from_u64`, every value), so a
/// shallow free would leak every box. Measured: a 2,000,000-iteration
/// `[1.5, 2.5, 3.5]` loop peaks at 212 MB with the release against 39 MB for
/// the empty loop.
pub(super) fn is_release_scalar(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::BOOL
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
    )
}

pub(super) fn is_release_index_ty(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
    )
}

/// Functions that initialise module globals; never release there.
pub(super) fn is_module_init_function(name: &str) -> bool {
    name.starts_with("__module_init") || name.starts_with("__dyninit_part_")
}

trait StringReadScan {
    fn local_ty(&self, idx: usize) -> TypeId;
    fn mark_bad(&mut self, idx: usize);
    fn visit_expr(&mut self, e: &HirExpr);
    /// Todo 1125: a co-compiled function could be what a builtin or text
    /// method `name` binds to (`BorrowSummary::shadows`), so a call of it
    /// may keep its argument and is not a pure read. No summary: assume so.
    fn shadowed(&self, name: &str) -> bool;
}

fn is_pure_string_scalar_method(method: &str, arg_count: usize) -> bool {
    match method {
        "len" | "char_count" | "byte_len" | "is_empty" | "parse_int" | "parse_i32"
        | "parse_i64" | "parse_float" | "parse_f64" | "to_int" | "to_i64" | "to_f64"
        | "is_digit" | "is_numeric" => arg_count == 0,
        "starts_with" | "ends_with" | "contains" | "find" | "index_of" | "rfind"
        | "last_index_of" | "char_code_at" | "byte_at" | "count" => arg_count == 1,
        _ => false,
    }
}

fn is_pure_string_read_builtin(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "print_raw"
            | "eprint_raw"
            | "dprint"
            | "rt_print_value"
            | "rt_println_value"
            | "rt_print_str"
            | "rt_println_str"
            | "rt_eprint_value"
            | "rt_eprintln_value"
            | "rt_eprint_str"
            | "rt_eprintln_str"
            | "rt_string_concat"
            | "rt_value_to_string"
            | "rt_term_write"
    )
}

fn allow_typed_string_local<S: StringReadScan>(scan: &mut S, e: &HirExpr) {
    if let HirExprKind::Local(idx) = &e.kind {
        if e.ty == TypeId::STRING && scan.local_ty(*idx) == TypeId::STRING {
            return;
        }
    }
    scan.visit_expr(e);
}

fn scan_pure_string_consumer<S: StringReadScan>(scan: &mut S, e: &HirExpr) -> bool {
    match &e.kind {
        // Todo 1125: a text-producing builtin only reads its receiver and
        // text arguments; its result is a string of its own (see
        // `is_fresh_text_method_name`). Not when a co-compiled function could
        // be what the method or its runtime function binds to.
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if is_fresh_text_method(e)
            && !scan.shadowed(method)
            && fresh_text_method_runtime(method.as_str()).is_some_and(|rt| !scan.shadowed(rt))
            && !(method == "substring" && scan.shadowed("rt_slice_text_bytes")) =>
        {
            if let HirExprKind::Local(idx) = &receiver.kind {
                if scan.local_ty(*idx) != TypeId::STRING {
                    scan.mark_bad(*idx);
                }
            } else {
                scan.visit_expr(receiver);
            }
            for arg in args {
                allow_typed_string_local(scan, arg);
            }
            true
        }
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if receiver.ty == TypeId::STRING
            && is_pure_string_scalar_method(method.as_str(), args.len())
            && !scan.shadowed(method) =>
        {
            if let HirExprKind::Local(idx) = &receiver.kind {
                if scan.local_ty(*idx) != TypeId::STRING {
                    scan.mark_bad(*idx);
                }
            } else {
                scan.visit_expr(receiver);
            }
            for arg in args {
                allow_typed_string_local(scan, arg);
            }
            true
        }
        HirExprKind::Binary { op, left, right }
            if left.ty == TypeId::STRING
                && right.ty == TypeId::STRING
                && (matches!(
                    op,
                    crate::hir::BinOp::Eq
                        | crate::hir::BinOp::NotEq
                        | crate::hir::BinOp::Lt
                        | crate::hir::BinOp::LtEq
                        | crate::hir::BinOp::Gt
                        | crate::hir::BinOp::GtEq
                ) || (*op == crate::hir::BinOp::Add && e.ty == TypeId::STRING)) =>
        {
            allow_typed_string_local(scan, left);
            allow_typed_string_local(scan, right);
            true
        }
        HirExprKind::BuiltinCall { name, args } if is_pure_string_read_builtin(name.as_str()) && !scan.shadowed(name) => {
            for arg in args {
                allow_typed_string_local(scan, arg);
            }
            true
        }
        HirExprKind::BuiltinCall { name, args }
            if name == "rt_value_format_string" && !args.is_empty() && !scan.shadowed(name) =>
        {
            allow_typed_string_local(scan, &args[0]);
            for arg in &args[1..] {
                scan.visit_expr(arg);
            }
            true
        }
        _ => false,
    }
}

/// Todo 878: the text-typed loop variable `var` of a text loop is only READ
/// in `body` -- every mention is a pure string consumer
/// (`scan_pure_string_consumer`: scalar methods, comparisons, `+`, print),
/// so no binding, field, container, closure or result can still hold the
/// iteration's character string once the iteration ends. A `defer` in the
/// body is replayed after the iteration (the seed's defer stack is
/// function-wide), so any `defer` makes the answer false. `seen == total`
/// rejects a mention the statement walk does not reach.
pub(super) fn text_loop_var_only_read(body: &[HirStmt], var: usize, shadowed: &dyn Fn(&str) -> bool) -> bool {
    text_locals_only_read(body, &[var], shadowed, None)[0]
}

/// [`text_loop_var_only_read`] for each text local in `vars` (one walk of
/// `body` for all of them). A method `shadowed` names may bind to a user
/// body that keeps its receiver, so it is not a pure read. With `deps`
/// (todo 1125, `compute_text_borrows`), `vars[k]` passed bare as a text
/// argument of a direct call is allowed and recorded as `(k, callee,
/// position, argument count)`: the caller drops the verdict unless that
/// parameter is borrowed too.
fn text_locals_only_read(
    body: &[HirStmt],
    vars: &[usize],
    shadowed: &dyn Fn(&str) -> bool,
    deps: Option<&mut Vec<(usize, String, usize, usize)>>,
) -> Vec<bool> {
    if stmts_have_defer(body) {
        return vec![false; vars.len()];
    }
    struct Scan<'v, 's, 'd> {
        vars: &'v [usize],
        bad: Vec<bool>,
        seen: Vec<usize>,
        shadowed: &'s dyn Fn(&str) -> bool,
        deps: Option<&'d mut Vec<(usize, String, usize, usize)>>,
    }
    impl StringReadScan for Scan<'_, '_, '_> {
        fn local_ty(&self, idx: usize) -> TypeId {
            if self.vars.contains(&idx) {
                TypeId::STRING
            } else {
                TypeId::ANY
            }
        }
        fn mark_bad(&mut self, idx: usize) {
            if let Some(k) = self.vars.iter().position(|v| *v == idx) {
                self.bad[k] = true;
            }
        }
        fn visit_expr(&mut self, e: &HirExpr) {
            self.expr(e);
        }
        fn shadowed(&self, name: &str) -> bool {
            (self.shadowed)(name)
        }
    }
    impl Scan<'_, '_, '_> {
        /// `vars` slot of a bare text-typed mention of one of them.
        fn lent(&self, a: &HirExpr) -> Option<usize> {
            match a.kind {
                HirExprKind::Local(i) if a.ty == TypeId::STRING => self.vars.iter().position(|v| *v == i),
                _ => None,
            }
        }
        fn expr(&mut self, e: &HirExpr) {
            if self.deps.is_some() {
                if let HirExprKind::Call { func, args } = &e.kind {
                    if let HirExprKind::Global(callee) = &func.kind {
                        if args.iter().any(|a| self.lent(a).is_some()) {
                            for (pos, a) in args.iter().enumerate() {
                                match self.lent(a) {
                                    Some(k) => {
                                        if let Some(deps) = self.deps.as_deref_mut() {
                                            deps.push((k, callee.clone(), pos, args.len()));
                                        }
                                    }
                                    None => self.expr(a),
                                }
                            }
                            return;
                        }
                    }
                }
            }
            // `rt_value_to_string` hands a string argument back unchanged.
            let identity = matches!(&e.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_value_to_string");
            if !identity && scan_pure_string_consumer(self, e) {
                return;
            }
            match &e.kind {
                HirExprKind::Local(idx) => self.mark_bad(*idx),
                HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. } => {
                    let mut locals = Vec::new();
                    collect_local_uses_expr(e, &mut locals);
                    for l in locals {
                        self.mark_bad(l);
                    }
                }
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => self.stmts(stmts, false),
                _ => {
                    let mut children = Vec::new();
                    expr_children(e, &mut children);
                    for child in children {
                        self.expr(child);
                    }
                }
            }
        }
        /// `count`: a top-level list; a block expression's mentions were
        /// already counted with the expression that holds it.
        fn stmts(&mut self, stmts: &[HirStmt], count: bool) {
            for stmt in stmts {
                for e in stmt_direct_exprs(stmt) {
                    if count {
                        let mut locals = Vec::new();
                        collect_local_uses_expr(e, &mut locals);
                        for l in locals {
                            if let Some(k) = self.vars.iter().position(|v| *v == l) {
                                self.seen[k] += 1;
                            }
                        }
                    }
                    self.expr(e);
                }
                for child in child_stmt_lists(stmt) {
                    self.stmts(child, count);
                }
            }
        }
    }
    let mut scan = Scan {
        vars,
        bad: vec![false; vars.len()],
        seen: vec![0; vars.len()],
        shadowed,
        deps,
    };
    scan.stmts(body, true);
    let mut total = vec![0usize; vars.len()];
    let mut locals = Vec::new();
    for stmt in body {
        collect_local_uses_stmt(stmt, &mut locals);
    }
    for l in locals {
        if let Some(k) = vars.iter().position(|v| *v == l) {
            total[k] += 1;
        }
    }
    (0..vars.len()).map(|k| !scan.bad[k] && scan.seen[k] == total[k]).collect()
}

fn stmts_have_defer(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|s| match s {
        HirStmt::Defer { .. } => true,
        HirStmt::If {
            then_block,
            else_block,
            ..
        } => stmts_have_defer(then_block) || else_block.as_deref().is_some_and(stmts_have_defer),
        HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
            stmts_have_defer(body)
        }
        _ => stmt_direct_exprs(s).into_iter().any(expr_has_block),
    })
}

/// Allowlist scan: every `Local` mention that is not one of the three allowed
/// shapes lands in `bad`.
struct ReleaseScan<'x, 'a> {
    a: &'x Analysis<'a>,
    bad: HashSet<usize>,
    /// Locals whose (single) `Let` initializer is a fresh literal or a place.
    init_ok: HashSet<usize>,
    /// Struct/class locals whose `Let` initializer is a constructor literal
    /// of exactly the slot's type (`release_object_fields`). Kept apart from
    /// `init_ok` so no array verdict depends on them.
    obj_init_ok: HashSet<usize>,
    /// When true (transient-scope-controlling functions), admit only direct
    /// `StructInit` literals into `obj_init_ok`, never summarized factory calls
    /// whose transitive callees could end the scope before returning.
    literal_objects_only: bool,
    /// Summary mode (`compute_borrow_summary`): instead of consulting the
    /// summary, record each array local passed as a direct-call argument as
    /// `(local, callee, position, argument count)` and allow the mention.
    deps: Option<Vec<(usize, String, usize, usize)>>,
    /// Fresh-return summary mode (`compute_fresh_returns`).
    fresh: Option<FreshScan>,
    /// Todo 898 (a), release mode only (`block_release_locals`): see
    /// `ArrayMoveSites::push_copy_lets`.
    push_copies: Option<PushCopyScan>,
}

#[derive(Default)]
struct PushCopyScan {
    /// `Let`s of a pushed place's result in whose scope the place or the
    /// bound local may change.
    changes: HashSet<usize>,
    /// `Let`s granted `init_ok` because lowering will bind a private copy.
    lets: HashSet<usize>,
}

/// State of a `ReleaseScan` that analyses a function for
/// `BorrowSummary::fresh_returns`.
#[derive(Default)]
struct FreshScan {
    /// The function's result expressions that are a bare local: allowed.
    exempt: HashSet<*const HirExpr>,
    /// Locals whose `Let` initializer is a literal or repeat (`None`) or a
    /// direct call (`Some(callee)`, assumed fresh until the fixpoint).
    init: HashMap<usize, Option<String>>,
    /// Locals that are the source of a field store.
    stored: HashSet<usize>,
}

impl StringReadScan for ReleaseScan<'_, '_> {
    fn local_ty(&self, idx: usize) -> TypeId {
        self.a.local_ty(idx)
    }
    fn shadowed(&self, name: &str) -> bool {
        self.a.borrow.map_or(true, |b| b.shadows(name))
    }
    fn mark_bad(&mut self, idx: usize) {
        self.bad.insert(idx);
    }
    fn visit_expr(&mut self, e: &HirExpr) {
        self.expr(e);
    }
}

impl ReleaseScan<'_, '_> {
    /// The use site must see the local at its declared type: the `len` and
    /// index fast paths key on the expression type, and an `ANY`-typed
    /// mention may dispatch elsewhere.
    fn typed_as_local(&self, receiver: &HirExpr, idx: usize) -> bool {
        receiver.ty == self.a.local_ty(idx)
    }

    /// Declared fields of a struct/class type whose literal lowers to one
    /// `rt_alloc` block (`MirInst::StructInit`), else `None`. Generic
    /// templates and `#[snapshot]` types are excluded.
    fn release_object_fields(&self, ty: TypeId) -> Option<&[(String, TypeId)]> {
        if matches!(ty, TypeId::STRING | TypeId::I64 | TypeId::ANY) {
            return None;
        }
        match self.a.registry.get(ty) {
            Some(HirType::Struct {
                fields,
                has_snapshot: false,
                is_generic_template: false,
                ..
            }) => Some(fields.as_slice()),
            _ => None,
        }
    }

    /// Object release runs only in the plain release scan: the summary modes
    /// (`deps`, `fresh`) keep their exact pre-existing verdicts.
    fn object_mode(&self) -> bool {
        self.deps.is_none() && self.fresh.is_none()
    }

    /// A struct/class-typed local: none of the array/string allowances
    /// (`len`, scalar index) applies to it, since a user method or operator
    /// can retain `self`.
    fn is_object_local(&self, idx: usize) -> bool {
        self.release_object_fields(self.a.local_ty(idx)).is_some()
    }

    /// `p.f` read or written on a struct/class local at its declared type,
    /// with `f` a declared field of that exact type: the only mention an
    /// object release candidate may have besides its `Let`. Freeing the
    /// block later cannot invalidate the value read (fields are 8-byte
    /// slots; a heap field value is its own allocation).
    fn object_field_access(&self, e: &HirExpr) -> bool {
        let HirExprKind::FieldAccess { receiver, field_index } = &e.kind else {
            return false;
        };
        let HirExprKind::Local(idx) = &receiver.kind else {
            return false;
        };
        let ty = self.a.local_ty(*idx);
        self.object_mode()
            && receiver.ty == ty
            && self
                .release_object_fields(ty)
                .and_then(|fields| fields.get(*field_index))
                .is_some_and(|(_, field_ty)| *field_ty == e.ty)
    }

    /// Loop invariants are not lowered today; a local they mention is
    /// disqualified so a future lowering cannot read a released slot.
    fn poison_clauses(&mut self, clauses: &[HirContractClause]) {
        for clause in clauses {
            let mut locals = HashSet::new();
            collect_locals_expr(&clause.condition, &mut locals);
            self.bad.extend(locals);
        }
    }

    /// Element type of an array of scalars, else `None`. A literal's inferred
    /// type carries `size: Some(n)`; MIR and codegen never read `size`, and
    /// every array value is the same `rt_array_new`-family heap handle.
    fn scalar_array_elem(&self, ty: TypeId) -> Option<TypeId> {
        match self.a.registry.get(ty) {
            Some(HirType::Array { element, .. }) if is_release_scalar(*element) => Some(*element),
            _ => None,
        }
    }

    /// S2: `Local(idx)` as argument `pos` of a direct call to `name` is an
    /// allowed mention when the argument is the local at its declared
    /// scalar-array type and every definition of `name` only borrows that
    /// parameter (`BorrowSummary`).
    fn borrowed_call_arg(&mut self, name: &str, pos: usize, nargs: usize, arg: &HirExpr, idx: usize) -> bool {
        let ty = self.a.local_ty(idx);
        // Todo 611: a struct/class local lent to a parameter every definition
        // only borrows (`object_borrow`). Lowering re-checks the call
        // (`MirLowerer::check_object_lend`).
        if self.is_object_local(idx) {
            return self.object_mode()
                && arg.ty == ty
                && self.a.borrow.is_some_and(|b| b.object_param_borrows(name, pos, nargs, ty));
        }
        let Some(elem) = self.scalar_array_elem(ty).filter(|_| arg.ty == ty) else {
            return false;
        };
        if let Some(deps) = self.deps.as_mut() {
            deps.push((idx, name.to_string(), pos, nargs));
            return true;
        }
        self.a.borrow.is_some_and(|b| b.param_borrows(name, pos, nargs, elem))
    }

    /// Todo 611: `Local(idx).method(..)` on a struct/class local whose
    /// statically bound `T.method` only borrows `self` (`object_borrow`).
    /// Lowering re-checks the dispatch (`MirLowerer::check_object_lend`).
    fn lent_receiver(&self, receiver: &HirExpr, method: &str, nargs: usize, idx: usize) -> bool {
        let ty = self.a.local_ty(idx);
        self.object_mode()
            && self.typed_as_local(receiver, idx)
            && super::object_borrow::receiver_method_key(self.a.registry, ty, method)
                .is_some_and(|key| self.a.borrow.is_some_and(|b| b.object_param_borrows(&key, 0, nargs + 1, ty)))
    }

    /// Todo 611: `q.method(.., Local(idx), ..)` with a struct/class local as
    /// argument `pos`, where the receiver's static type binds `Q.method`
    /// statically and that parameter (`pos + 1`, after `self`) is only
    /// borrowed. Lowering re-checks the dispatch (`check_object_lend`).
    fn lent_method_arg(&self, receiver: &HirExpr, method: &str, pos: usize, nargs: usize, arg: &HirExpr, idx: usize) -> bool {
        let ty = self.a.local_ty(idx);
        self.object_mode()
            && self.is_object_local(idx)
            && arg.ty == ty
            && super::object_borrow::receiver_method_key(self.a.registry, receiver.ty, method)
                .is_some_and(|key| self.a.borrow.is_some_and(|b| b.object_param_borrows(&key, pos + 1, nargs + 1, ty)))
    }

    /// Todo 878: a scalar-array local of its declared type as argument `pos`
    /// of `recv.m(..)` whose statically bound `T.m` only borrows that
    /// parameter (`BorrowSummary::method_params`, `self` at 0). A caller's
    /// own lend only: while summarizing a body (`deps`) a parameter passed on
    /// to a method stays a keeping use. Lowering confirms the call
    /// (`MirLowerer::check_array_method_lend`).
    fn borrowed_method_array_arg(
        &self,
        receiver: &HirExpr,
        method: &str,
        pos: usize,
        nargs: usize,
        arg: &HirExpr,
        idx: usize,
    ) -> bool {
        let ty = self.a.local_ty(idx);
        if self.deps.is_some() || self.is_object_local(idx) || arg.ty != ty {
            return false;
        }
        let Some(elem) = self.scalar_array_elem(ty) else {
            return false;
        };
        super::object_borrow::receiver_method_key(self.a.registry, receiver.ty, method)
            .is_some_and(|key| self.a.borrow.is_some_and(|b| b.method_param_borrows(&key, pos + 1, nargs + 1, elem)))
    }

    /// Todo 878: a scalar-array local or parameter of its declared type as
    /// the source of `dst.write_span(src, dst_off, src_off, count)` on an
    /// array-typed receiver. The builtin copies elements out of the source
    /// and keeps no reference to it, so this is a lend in a summarized body
    /// as well as in a caller. Lowering confirms a caller's released local
    /// (`MirLowerer::check_array_method_lend`).
    fn span_source_lend(&self, receiver: &HirExpr, method: &str, pos: usize, nargs: usize, arg: &HirExpr, idx: usize) -> bool {
        let ty = self.a.local_ty(idx);
        self.a.span_lend
            && pos == 0
            && nargs == 4
            && method == "write_span"
            && !self.is_object_local(idx)
            && arg.ty == ty
            && self.scalar_array_elem(ty).is_some()
            && self.a.is_array(receiver.ty)
    }

    /// S3: `obj.f = Local(idx)` into a scalar-array field of a struct or
    /// class. Lowering stores a private `rt_array_copy` there (and refuses to
    /// lower the store any other way for a released local), so the field is
    /// not a second holder of the local's buffer. Parameters are excluded:
    /// nothing confirms the copy for them. A `var` the move pass hands over
    /// (`field_store_source`) is excluded: that store does not copy.
    fn copied_field_store(&self, target: &HirExpr, value: &HirExpr, idx: usize) -> bool {
        let HirExprKind::FieldAccess { receiver, .. } = &target.kind else {
            return false;
        };
        let ty = self.a.local_ty(idx);
        let elem = self.scalar_array_elem(ty);
        idx >= self.a.nparams
            && elem.is_some()
            && value.ty == ty
            && self.scalar_array_elem(target.ty) == elem
            && matches!(self.a.registry.get(receiver.ty), Some(HirType::Struct { .. }))
            && field_store_source(self.a, target, value).is_none()
            && count_mentions_expr(target, idx) == 0
    }

    /// Todo 878: `x = [..]` / `x = [v; n]` overwriting a scalar-array local
    /// at its declared type with a literal of scalars of the same element
    /// type, an empty literal, or the result of a plain call to a function
    /// that returns a fresh array of that element type. Every such write
    /// leaves the slot holding a fresh buffer; lowering
    /// frees the replaced one right after the store (`release_old_array` in
    /// the `Assign` arm), so the local stays the only holder. Plain release
    /// scan only: the summary modes keep their verdicts.
    fn fresh_array_overwrite(&self, target: &HirExpr, value: &HirExpr, idx: usize) -> bool {
        let Some(elem) = self.scalar_array_elem(self.a.local_ty(idx)) else {
            return false;
        };
        let same_elem = self.scalar_array_elem(value.ty) == Some(elem);
        let fresh = match &value.kind {
            // `x = []`: the empty literal holds no element, so its own
            // (unannotated) element type does not matter.
            HirExprKind::Array(items) if items.is_empty() => self.a.is_array(value.ty),
            HirExprKind::Array(items) => same_elem && items.iter().all(|it| is_release_scalar(it.ty)),
            HirExprKind::ArrayRepeat { value: item, .. } => same_elem && is_release_scalar(item.ty),
            // `x = b`: another array local the stored-copy planner snapshots
            // here (`stored_array_copy.rs`), so `x` receives a private
            // `rt_array_copy`. Not `x = x`. Lowering confirms the stored
            // register is that copy (the `Assign` arm, `array_copy_overwrite`).
            HirExprKind::Local(src) => {
                same_elem
                    && *src != idx
                    && self
                        .a
                        .copies
                        .is_some_and(|c| c.contains(&(value as *const HirExpr as usize)))
            }
            // `x = f(..)` where every definition of `f` returns a fresh
            // array of the slot's element type (`BorrowSummary::returns_fresh`).
            // Lowering confirms the stored register is that plain call's
            // result (the `Assign` arm, `value_plain_call`).
            _ => same_elem && fresh_array_call_name(value).is_some_and(|name| self.a.borrow.and_then(|b| b.returns_fresh(name)) == Some(elem)),
        };
        self.object_mode() && fresh && self.typed_as_local(target, idx)
    }

    /// Todo 878: `x.push(v)` as a statement on a scalar-array local at its
    /// declared type, with a scalar `v`. The push grows the local's own
    /// buffer in place (or stores the relocated header back into the slot),
    /// so the slot still holds the only handle. The statement leaves the
    /// array itself as the list value (`last_expr_value`), which flows out of
    /// `if` arms and loop bodies into a block value or a function's implicit
    /// return, so `stmt_list` admits a push only where that value is dead.
    fn statement_push(&mut self, stmt: &HirStmt) -> bool {
        let HirStmt::Expr(e) = stmt else {
            return false;
        };
        let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        else {
            return false;
        };
        let HirExprKind::Local(idx) = &receiver.kind else {
            return false;
        };
        let admitted = self.deps.is_none()
            && method == "push"
            && args.len() == 1
            && is_release_scalar(args[0].ty)
            && self.typed_as_local(receiver, *idx)
            && self.scalar_array_elem(self.a.local_ty(*idx)).is_some();
        if admitted {
            self.expr(&args[0]);
        }
        admitted
    }

    /// Todo 878: `for v in x` over a scalar-array local at its declared
    /// type. The loop only reads `x` (the elements are scalars, so `v` holds
    /// no part of the buffer). A body that may change `x` (a `push`, an
    /// overwrite that frees the replaced buffer) makes the JIT lane walk a
    /// private entry snapshot instead (`body_may_change_iterable` in the
    /// `For` arm of lowering, the same `block_array_release` lane), so
    /// nothing reads a buffer this proof frees. A `return` out of the body
    /// releases `x` only after the loop's last read.
    fn iterated_array_local(&self, iterable: &HirExpr) -> bool {
        let HirExprKind::Local(idx) = &iterable.kind else {
            return false;
        };
        self.object_mode()
            && !self.is_object_local(*idx)
            && self.typed_as_local(iterable, *idx)
            && self.scalar_array_elem(self.a.local_ty(*idx)).is_some()
    }

    fn stmts(&mut self, stmts: &[HirStmt]) {
        self.stmt_list(stmts, false, false);
    }

    /// Which statement values (`last_expr_value`) are never read. A value
    /// reaches the next `Expr` statement of its list (every `Expr` arm of
    /// lowering replaces it) or `return` (which leaves with its own value),
    /// or else the list end (`end_dead`: that value is never read); a
    /// `break` / `continue` before either carries it out of the innermost
    /// loop (`loop_dead`: that loop statement's value is never read).
    /// Block expressions and the body of a value-returning function are
    /// read; the body of a function that returns nothing is not.
    fn stmt_list(&mut self, stmts: &[HirStmt], end_dead: bool, loop_dead: bool) {
        for (i, stmt) in stmts.iter().enumerate() {
            let rest = &stmts[i + 1..];
            let reset = rest
                .iter()
                .position(|s| matches!(s, HirStmt::Expr(_) | HirStmt::Return(_)));
            let before_reset = &rest[..reset.unwrap_or(rest.len())];
            let exits_loop = before_reset.iter().any(stmt_has_loop_exit);
            let dead = (reset.is_some() || end_dead) && (!exits_loop || loop_dead);
            if dead && self.statement_push(stmt) {
                continue;
            }
            self.note_push_bind_changes(stmt, rest);
            self.stmt(stmt, dead, loop_dead);
        }
    }

    /// Todo 898 (a): `stmt` is `val s = p.push(x)` and `rest` is the scope of
    /// `s`. Records `s` when `rest` may change `p` or `s`: only then can the
    /// two be told apart, so only then is a private copy worth binding.
    fn note_push_bind_changes(&mut self, stmt: &HirStmt, rest: &[HirStmt]) {
        if self.push_copies.is_none() {
            return;
        }
        let HirStmt::Let {
            local_index,
            value: Some(value),
            ..
        } = stmt
        else {
            return;
        };
        let registry = self.a.registry;
        let Some(place) = pushed_array_place(value, &|ty| registry.get_array_element(ty).is_some()) else {
            return;
        };
        let borrow = self.a.borrow;
        let reads = |callee: &str, pos: usize, nargs: usize| borrow.is_some_and(|b| b.reads_param_only(callee, pos, nargs));
        let ro = CallFacts::reads_only(&reads);
        let bound = HirExpr {
            kind: HirExprKind::Local(*local_index),
            ty: value.ty,
        };
        let root_captured = place_root_local(place).is_some_and(|r| self.a.closure_locals.contains(&r));
        // An index place (`m[0].push(x)`) is not tracked by the change scan.
        let changes = matches!(place.kind, HirExprKind::Index { .. })
            || stmts_may_change_place_with_captures(rest, place, ro, root_captured)
            || stmts_may_change_place_with_captures(rest, &bound, ro, false);
        if changes {
            if let Some(push_copies) = self.push_copies.as_mut() {
                push_copies.changes.insert(*local_index);
            }
        }
    }

    /// `dead` / `loop_dead`: see `stmt_list`. An `if` arm's end value is the
    /// statement's value; a loop body's end value and its exits are the loop
    /// statement's.
    fn stmt(&mut self, stmt: &HirStmt, dead: bool, loop_dead: bool) {
        match stmt {
            HirStmt::Let { local_index, value, .. } => {
                let Some(value) = value else {
                    self.bad.insert(*local_index);
                    return;
                };
                let slot_ty = self.a.local_ty(*local_index);
                let elem = self.scalar_array_elem(slot_ty);
                // Todo 898 (a): the result of a pushed place is bound through
                // a private copy when the copy can matter (see
                // `note_push_bind_changes`; a chain always).
                let registry = self.a.registry;
                let is_array = |ty: TypeId| registry.get_array_element(ty).is_some();
                let push_copy = self.push_copies.as_ref().is_some_and(|p| {
                    (p.changes.contains(local_index) && pushed_array_place(value, &is_array).is_some())
                        || pushed_chain_head(value, &is_array).is_some()
                });
                let fresh = match &value.kind {
                    HirExprKind::Array(items) => items.iter().all(|it| is_release_scalar(it.ty)),
                    HirExprKind::ArrayRepeat { value: item, .. } => is_release_scalar(item.ty),
                    kind => is_place(kind) || push_copy,
                };
                let fresh_string = slot_ty == TypeId::STRING
                    && value.ty == TypeId::STRING
                    && (is_fresh_text_expr(value, self.a.borrow, Some(self.a.registry))
                        || matches!(&value.kind, HirExprKind::Call { func, .. }
                            if matches!(&func.kind, HirExprKind::Local(idx) if self.a.text_lambdas.contains(idx))));
                // S3: the result of a function that returns a fresh array of
                // the slot's element type. Slot and result are both plain
                // arrays, so nothing wraps the buffer on the way in.
                let callee = match &value.kind {
                    HirExprKind::Call { func, .. } => match &func.kind {
                        HirExprKind::Global(name) => Some(name),
                        _ => None,
                    },
                    _ => None,
                }
                .filter(|_| elem.is_some() && self.scalar_array_elem(value.ty) == elem);
                let fresh_call = callee.is_some_and(|name| {
                    self.fresh.is_some() || self.a.borrow.and_then(|b| b.returns_fresh(name)) == elem
                });
                // The initializer must be a plain array of the slot's element
                // type: no union, optional or `Any` wrapping between the
                // buffer and the slot. Compared by element, not `TypeId`:
                // each `[T]` annotation registers its own id, distinct from
                // the literal's (`size: Some(n)`), so `val a: [T] = [..]`
                // was never released (todo 878).
                let empty_array_lit =
                    matches!(&value.kind, HirExprKind::Array(items) if items.is_empty()) && self.a.is_array(value.ty);
                let literal = elem.is_some() && fresh && (self.scalar_array_elem(value.ty) == elem || empty_array_lit);
                if literal || fresh_call || fresh_string {
                    self.init_ok.insert(*local_index);
                }
                if literal && push_copy {
                    if let Some(push_copies) = self.push_copies.as_mut() {
                        push_copies.lets.insert(*local_index);
                    }
                }
                // A constructor literal of exactly the slot's type. Lowering
                // additionally confirms the stored register is that
                // `StructInit`'s result (not an `@inject` constructor call).
                if self.object_mode()
                    && matches!(&value.kind, HirExprKind::StructInit { ty, .. } if *ty == slot_ty)
                    && value.ty == slot_ty
                    && self.release_object_fields(slot_ty).is_some()
                {
                    self.obj_init_ok.insert(*local_index);
                }
                // Todo 611: the result of a class factory every definition of
                // which returns a fresh block of exactly the slot's type
                // (`object_borrow::compute_fresh_objects`). Lowering confirms
                // the stored register is that plain call's result. Excluded
                // under `literal_objects_only` (transient-scope-controlling
                // functions), where a factory's transitive helper could end
                // the scope before `rt_object_unscoped` runs in the caller.
                if self.object_mode()
                    && !self.literal_objects_only
                    && value.ty == slot_ty
                    && self.release_object_fields(slot_ty).is_some()
                    && matches!(&value.kind, HirExprKind::Call { func, .. }
                        if matches!(&func.kind, HirExprKind::Global(name)
                            if self.a.borrow.and_then(|b| b.returns_fresh_object(name)) == Some(slot_ty)))
                {
                    self.obj_init_ok.insert(*local_index);
                }
                // Todo 611: the result of a METHOD factory `recv.m(..)` whose
                // statically bound `T.m` returns a fresh block of exactly the
                // slot's type. Lowering confirms the stored register is the
                // `MethodCallStatic` of that name (`last_method_result`).
                if self.object_mode()
                    && !self.literal_objects_only
                    && value.ty == slot_ty
                    && self.release_object_fields(slot_ty).is_some()
                    && super::object_borrow::method_factory_key(self.a.registry, value)
                        .is_some_and(|key| self.a.borrow.and_then(|b| b.returns_fresh_object(&key)) == Some(slot_ty))
                {
                    self.obj_init_ok.insert(*local_index);
                }
                if let Some(fresh_scan) = self.fresh.as_mut() {
                    if literal && !is_place(&value.kind) {
                        fresh_scan.init.insert(*local_index, None);
                    } else if let Some(name) = callee {
                        fresh_scan.init.insert(*local_index, Some(name.clone()));
                    }
                }
                self.expr(value);
            }
            HirStmt::Assign { target, value } => {
                if let HirExprKind::Local(idx) = &target.kind {
                    if self.fresh_array_overwrite(target, value, *idx) {
                        self.expr(value);
                        return;
                    }
                }
                match &target.kind {
                    // `a[i] = scalar`
                    HirExprKind::Index { receiver, index } if matches!(receiver.kind, HirExprKind::Local(_)) => {
                        if let HirExprKind::Local(idx) = &receiver.kind {
                            if self.is_object_local(*idx)
                                || !(is_release_scalar(target.ty)
                                    && is_release_scalar(value.ty)
                                    && is_release_index_ty(index.ty)
                                    && self.typed_as_local(receiver, *idx))
                            {
                                self.bad.insert(*idx);
                            }
                        }
                        self.expr(index);
                    }
                    // A property-setter target (`p.m = v` kept as a `MethodCall`)
                    // lowers through a by-name store, not a summarized call.
                    HirExprKind::MethodCall { receiver, .. }
                        if matches!(receiver.kind, HirExprKind::Local(idx) if self.is_object_local(idx)) =>
                    {
                        if let HirExprKind::Local(idx) = &receiver.kind {
                            self.bad.insert(*idx);
                        }
                        self.expr(target);
                    }
                    _ => self.expr(target),
                }
                if let HirExprKind::Local(idx) = &value.kind {
                    if self.copied_field_store(target, value, *idx) {
                        if let Some(fresh_scan) = self.fresh.as_mut() {
                            fresh_scan.stored.insert(*idx);
                        }
                        return;
                    }
                }
                self.expr(value);
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                self.expr(condition);
                self.stmt_list(then_block, dead, loop_dead);
                if let Some(else_block) = else_block {
                    self.stmt_list(else_block, dead, loop_dead);
                }
            }
            HirStmt::While {
                condition,
                body,
                invariants,
                ..
            } => {
                self.poison_clauses(invariants);
                self.expr(condition);
                self.stmt_list(body, dead, dead);
            }
            HirStmt::Loop { body, .. } => self.stmt_list(body, dead, dead),
            HirStmt::Defer { body } => self.stmts(body),
            HirStmt::For {
                pattern_local,
                iterable,
                body,
                invariants,
                ..
            } => {
                self.poison_clauses(invariants);
                if let Some(idx) = pattern_local {
                    self.bad.insert(*idx);
                }
                if !self.iterated_array_local(iterable) {
                    self.expr(iterable);
                }
                self.stmt_list(body, dead, dead);
            }
            _ => {
                for e in stmt_direct_exprs(stmt) {
                    self.expr(e);
                }
            }
        }
    }

    fn expr(&mut self, e: &HirExpr) {
        if scan_pure_string_consumer(self, e) {
            return;
        }
        // A place taken by reference (`&p.f`, `new &T(p.f)`) may point into
        // the block and outlive its release.
        if let HirExprKind::Ref(inner) | HirExprKind::PointerNew { value: inner, .. } = &e.kind {
            if self.object_mode() {
                let mut locals = HashSet::new();
                collect_locals_expr(inner, &mut locals);
                for idx in locals {
                    if self.is_object_local(idx) {
                        self.bad.insert(idx);
                    }
                }
            }
        }
        if self.object_field_access(e) {
            return;
        }
        match &e.kind {
            HirExprKind::Local(idx) => {
                let result = self
                    .fresh
                    .as_ref()
                    .is_some_and(|f| f.exempt.contains(&(e as *const HirExpr)));
                if !result {
                    self.bad.insert(*idx);
                }
            }
            // `a[i]` read yielding a scalar.
            HirExprKind::Index { receiver, index } => {
                if let HirExprKind::Local(idx) = &receiver.kind {
                    if self.is_object_local(*idx)
                        || !(is_release_scalar(e.ty)
                            && is_release_index_ty(index.ty)
                            && self.typed_as_local(receiver, *idx))
                    {
                        self.bad.insert(*idx);
                    }
                } else {
                    self.expr(receiver);
                }
                self.expr(index);
            }
            // `a.len()`: lowered straight to `rt_array_len`, before any user
            // method lookup. The other NON_ESCAPING_ARRAY_METHODS are left to
            // a later stage (mutating ones can move the buffer; several
            // dispatch through `MethodCallStatic` with a user fallback).
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if let HirExprKind::Local(idx) = &receiver.kind {
                    let read_only_method = matches!(method.as_str(), "len" | "char_count" | "byte_len");
                    if self.is_object_local(*idx) {
                        if !self.lent_receiver(receiver, method, args.len(), *idx) {
                            self.bad.insert(*idx);
                        }
                    } else if !(read_only_method
                            && args.is_empty()
                            && is_release_index_ty(e.ty)
                            && self.typed_as_local(receiver, *idx))
                    {
                        self.bad.insert(*idx);
                    }
                } else {
                    self.expr(receiver);
                }
                for (pos, arg) in args.iter().enumerate() {
                    if let HirExprKind::Local(idx) = &arg.kind {
                        if self.lent_method_arg(receiver, method, pos, args.len(), arg, *idx)
                            || self.borrowed_method_array_arg(receiver, method, pos, args.len(), arg, *idx)
                            || self.span_source_lend(receiver, method, pos, args.len(), arg, *idx)
                        {
                            continue;
                        }
                    }
                    self.expr(arg);
                }
            }
            // S2: a direct call may borrow an array local (see
            // `borrowed_call_arg`); every other argument is scanned as usual.
            HirExprKind::Call { func, args } => {
                let callee = match &func.kind {
                    HirExprKind::Global(name) => Some(name.as_str()),
                    _ => None,
                };
                self.expr(func);
                for (pos, arg) in args.iter().enumerate() {
                    if let (Some(name), HirExprKind::Local(idx)) = (callee, &arg.kind) {
                        if self.borrowed_call_arg(name, pos, args.len(), arg, *idx) {
                            continue;
                        }
                    }
                    self.expr(arg);
                }
            }
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => {
                // Lambda bodies are lowered inside this function's local index
                // space (parameter indices included): none of them qualifies.
                let mut locals = HashSet::new();
                collect_locals_expr(e, &mut locals);
                self.bad.extend(locals);
            }
            HirExprKind::LetIn { local_idx, value, body } => {
                self.bad.insert(*local_idx);
                self.expr(value);
                self.expr(body);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => self.stmts(stmts),
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for child in children {
                    self.expr(child);
                }
            }
        }
    }
}

/// `return` / `break` / `continue` anywhere inside `stmt`, at any depth,
/// including expression blocks (`?` lowers to a `Return` inside a `Block`)
/// and lambda bodies (conservative).
fn stmt_has_exit(stmt: &HirStmt) -> bool {
    match stmt {
        HirStmt::Return(_) | HirStmt::Break | HirStmt::Continue => true,
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_has_exit(condition)
                || then_block.iter().any(stmt_has_exit)
                || else_block.as_ref().is_some_and(|b| b.iter().any(stmt_has_exit))
        }
        HirStmt::While { condition, body, .. } => expr_has_exit(condition) || body.iter().any(stmt_has_exit),
        HirStmt::Loop { body, .. } | HirStmt::Defer { body } => body.iter().any(stmt_has_exit),
        HirStmt::For { iterable, body, .. } => expr_has_exit(iterable) || body.iter().any(stmt_has_exit),
        _ => stmt_direct_exprs(stmt).into_iter().any(expr_has_exit),
    }
}

fn expr_has_exit(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts.iter().any(stmt_has_exit)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(expr_has_exit)
        }
    }
}

/// S2 exit-edge release sites. Walks the statement lists the block-end
/// release understands (`release_sites_in_stmts`: `if`/loop bodies and block
/// expressions; never a lambda body, whose `return` leaves the lambda) with a
/// stack of open lists, and records for each exit statement the released
/// locals already declared in the lists that exit leaves:
///
/// - `return` (also the lowered form of `?`): every open list;
/// - `break` / `continue`: the open lists up to and including the innermost
///   loop body.
///
/// A local joins its list only after its own `Let` (initializer included) has
/// been walked, so an exit that runs before the declaration never names it.
struct ExitReleaseWalk<'x> {
    released: &'x HashSet<usize>,
    /// The array locals among `released` (strings never release on an exit).
    exit_ok: &'x HashSet<usize>,
    /// S3 field-store hand-overs (statement address -> local): from that
    /// statement on the field owns the buffer, so no later exit releases it.
    moves: &'x HashMap<usize, usize>,
    /// Open lists, innermost last: (is a loop body, released locals declared so far).
    scopes: Vec<(bool, Vec<usize>)>,
    exits: HashMap<usize, Vec<usize>>,
    /// Locals in scope at an exit this walk cannot attribute to a loop.
    denied: HashSet<usize>,
}

/// Locals declared before each exit in precisely the lists it leaves.
pub(super) fn exit_release_sites(
    body: &[HirStmt],
    released: &HashSet<usize>,
    exit_ok: &HashSet<usize>,
    moves: &HashMap<usize, usize>,
) -> (HashMap<usize, Vec<usize>>, HashSet<usize>) {
    let mut walk = ExitReleaseWalk {
        released,
        exit_ok,
        moves,
        scopes: Vec::new(),
        exits: HashMap::new(),
        denied: HashSet::new(),
    };
    walk.list(body, false);
    if !walk.denied.is_empty() {
        for locals in walk.exits.values_mut() {
            locals.retain(|idx| !walk.denied.contains(idx));
        }
        walk.exits.retain(|_, locals| !locals.is_empty());
    }
    (walk.exits, walk.denied)
}

impl ExitReleaseWalk<'_> {
    fn list(&mut self, stmts: &[HirStmt], loop_body: bool) {
        // An inlined sspec example (`rt_bdd_it_start_rv` .. `rt_bdd_it_end`
        // spliced into this list): a `return` in its body jumps forward to
        // `rt_bdd_it_end` (MIR `lower_example_return`), past `Let`s this walk
        // assumes ran, so the list's block-end release would free a slot
        // that still holds an earlier iteration's (already freed) instance.
        // Deny the `Let`s declared directly in such a list: they are then
        // never released (they leak, as before S1). A `Let` in a nested list
        // is released at that list's own end or exits, which the jump skips,
        // so it can only leak, never be freed without having run.
        if stmts.iter().any(is_bdd_example_start) {
            for stmt in stmts {
                if let HirStmt::Let { local_index, .. } = stmt {
                    self.denied.insert(*local_index);
                }
            }
        }
        self.scopes.push((loop_body, Vec::new()));
        for stmt in stmts {
            self.stmt(stmt);
        }
        self.scopes.pop();
    }

    fn record(&mut self, stmt: &HirStmt, loop_exit: bool) {
        let mut locals = Vec::new();
        let mut found_loop = false;
        for (is_loop, declared) in self.scopes.iter().rev() {
            locals.extend(declared.iter().copied());
            if loop_exit && *is_loop {
                found_loop = true;
                break;
            }
        }
        if loop_exit && !found_loop {
            // A `break`/`continue` outside any walked loop body (a loop
            // condition or iterable): which loop it leaves is not modelled.
            self.denied.extend(locals);
            return;
        }
        if !locals.is_empty() {
            self.exits.insert(stmt as *const HirStmt as usize, locals);
        }
    }

    /// A loop header (`while` condition, `for` iterable) runs outside the
    /// loop's body list; a `break`/`continue` inside it is not attributed.
    fn header(&mut self, e: &HirExpr) {
        if expr_has_loop_exit(e) {
            for (_, declared) in &self.scopes {
                self.denied.extend(declared.iter().copied());
            }
        }
        self.expr(e);
    }

    fn stmt(&mut self, stmt: &HirStmt) {
        if let Some(moved) = self.moves.get(&(stmt as *const HirStmt as usize)) {
            // The statement is a member of the local's declaring list, which
            // is the innermost open one, and contains no exit itself.
            if let Some((_, declared)) = self.scopes.last_mut() {
                declared.retain(|idx| idx != moved);
            }
            return;
        }
        match stmt {
            HirStmt::Return(value) => {
                if let Some(value) = value {
                    self.expr(value);
                }
                self.record(stmt, false);
            }
            HirStmt::Break | HirStmt::Continue => self.record(stmt, true),
            HirStmt::Let { local_index, value, .. } => {
                if let Some(value) = value {
                    self.expr(value);
                }
                if self.released.contains(local_index) && self.exit_ok.contains(local_index) {
                    if let Some((_, declared)) = self.scopes.last_mut() {
                        declared.push(*local_index);
                    }
                }
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                self.expr(condition);
                self.list(then_block, false);
                if let Some(else_block) = else_block {
                    self.list(else_block, false);
                }
            }
            HirStmt::While { condition, body, .. } => {
                self.header(condition);
                self.list(body, true);
            }
            HirStmt::Loop { body, .. } => self.list(body, true),
            HirStmt::For { iterable, body, .. } => {
                self.header(iterable);
                self.list(body, true);
            }
            // A function with `defer` is poisoned as a whole.
            HirStmt::Defer { .. } => {}
            _ => {
                for e in stmt_direct_exprs(stmt) {
                    self.expr(e);
                }
            }
        }
    }

    fn expr(&mut self, e: &HirExpr) {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => self.list(stmts, false),
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. } => {}
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for child in children {
                    self.expr(child);
                }
            }
        }
    }
}

/// `break` / `continue` inside `e` that is not owned by a loop nested in `e`.
fn expr_has_loop_exit(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts.iter().any(stmt_has_loop_exit)
        }
        HirExprKind::Lambda { .. } => false,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(expr_has_loop_exit)
        }
    }
}

fn stmt_has_loop_exit(stmt: &HirStmt) -> bool {
    match stmt {
        HirStmt::Break | HirStmt::Continue => true,
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_has_loop_exit(condition)
                || then_block.iter().any(stmt_has_loop_exit)
                || else_block.as_ref().is_some_and(|b| b.iter().any(stmt_has_loop_exit))
        }
        // A nested loop owns the exits of its body; its header is conservative.
        HirStmt::While { condition, .. } => expr_has_loop_exit(condition),
        HirStmt::For { iterable, .. } => expr_has_loop_exit(iterable),
        HirStmt::Loop { .. } | HirStmt::Defer { .. } => false,
        _ => stmt_direct_exprs(stmt).into_iter().any(expr_has_loop_exit),
    }
}

impl Analysis<'_> {
    /// Todo 611 (heap fields): the owned-field plan of every released
    /// object local (see `ArrayMoveSites::block_release_owned_fields`).
    fn owned_field_plans(
        &self,
        func: &HirFunction,
        released: &HashSet<usize>,
    ) -> HashMap<usize, Vec<super::object_borrow::OwnedField>> {
        let mut plans = HashMap::new();
        if released.is_empty() {
            return plans;
        }
        let mut uses = Vec::new();
        for stmt in &func.body {
            collect_local_uses_stmt(stmt, &mut uses);
        }
        let gates = super::object_borrow::OwnedFieldGates {
            registry: self.registry,
            class_ok: &|ty| !self.is_value_struct(ty) && !self.has_inject_ctor(ty),
        };
        for &idx in released {
            let mentions = uses.iter().filter(|u| **u == idx).count();
            let fields = super::object_borrow::owned_fields_of_local(
                &func.body,
                idx,
                self.local_ty(idx),
                mentions,
                &gates,
                self.borrow,
            );
            if !fields.is_empty() {
                plans.insert(idx, fields);
            }
        }
        plans
    }

    /// S1 result set: see the section comment above. `moved` are the `Let`s
    /// lowering turns into moves (their slot does not hold a private copy).
    fn block_release_locals(
        &self,
        func: &HirFunction,
        moved: &HashSet<usize>,
        handed_over_stores: &HashSet<usize>,
        objects_only: bool,
    ) -> (
        HashSet<usize>,
        HashMap<usize, Vec<usize>>,
        HashMap<usize, usize>,
        HashSet<usize>,
    ) {
        let mut out = HashSet::new();
        // A module-init function only ASSIGNS globals (`module_pass.rs`
        // `lower_dynamic_init`: every module-level binding is an
        // `Assign { Global }`, never a `Let`), so its `Let`s come from
        // expressions inside a global's initializer (an `if`/block with a
        // loop). Object locals there get the ordinary proof, where storing
        // into a global is an escape (todo 611); array and string locals
        // keep the old gate. The same object-only filter applies when
        // `objects_only` is set (transient-scope-controlling functions): object
        // releases are individually guarded by `rt_object_unscoped` /
        // `rt_object_release_ok`, whereas array/string releases are not.
        let restrict_objects_only = objects_only || is_module_init_function(&func.name);
        let mut scan = ReleaseScan {
            a: self,
            bad: HashSet::new(),
            init_ok: HashSet::new(),
            obj_init_ok: HashSet::new(),
            literal_objects_only: objects_only,
            deps: None,
            fresh: None,
            push_copies: Some(PushCopyScan::default()),
        };
        // Todo 878: a function that returns nothing drops its body's tail
        // value (`lower_function` ends it with `Return(None)`), so a
        // statement `push` there leaves no reader of the array.
        scan.stmt_list(&func.body, func.return_type == TypeId::VOID, false);
        let mut total: HashMap<usize, usize> = HashMap::new();
        let mut uses = Vec::new();
        for stmt in &func.body {
            collect_local_uses_stmt(stmt, &mut uses);
        }
        for idx in uses {
            *total.entry(idx).or_insert(0) += 1;
        }
        // Object candidates (`obj_init_ok`) join the same proof: one `Let`,
        // no closure capture, and every other mention a field access
        // (`ReleaseScan::object_field_access`); any escape marks them `bad`.
        let candidates: HashSet<usize> = scan
            .init_ok
            .iter()
            .chain(scan.obj_init_ok.iter())
            .copied()
            .filter(|idx| {
                *idx >= self.nparams
                    && (!restrict_objects_only || (scan.obj_init_ok.contains(idx) && !scan.init_ok.contains(idx)))
                    && !scan.bad.contains(idx)
                    && !moved.contains(idx)
                    // A local the move pass hands to a field (no copy) is
                    // owned by that field afterwards.
                    && !handed_over_stores.contains(idx)
                    && !self.closure_locals.contains(idx)
                    && self.let_counts.get(idx) == Some(&1)
            })
            .collect();
        // Exit-edge release is an array rule; a string local keeps the S1
        // rule (no early exit from its `Let` onward).
        let exit_ok: HashSet<usize> = candidates
            .iter()
            .copied()
            .filter(|idx| self.local_ty(*idx) != TypeId::STRING)
            .collect();
        if !candidates.is_empty() {
            release_sites_in_stmts(&func.body, &candidates, &exit_ok, &total, &mut out);
        }
        let mut moves = HashMap::new();
        if !objects_only {
            field_store_moves_in_stmts(&func.body, &out, &exit_ok, &mut moves);
        }
        let (exit_sites, denied) = exit_release_sites(&func.body, &out, &exit_ok, &moves);
        out.retain(|idx| !denied.contains(idx));
        moves.retain(|_, idx| out.contains(idx));
        let push_copy_lets = if objects_only {
            HashSet::new()
        } else {
            scan.push_copies
                .map(|p| p.lets.into_iter().filter(|idx| out.contains(idx)).collect())
                .unwrap_or_default()
        };
        (out, exit_sites, moves, push_copy_lets)
    }

    /// Returns (`string_overwrite_locals`, `string_final_drop_locals`). A `Let` in a
    /// nested list (an `if` arm, a loop body) qualifies like a top-level one
    /// (todo 878): the slot is only reachable inside that list, and a `Let`
    /// re-run in a loop overwrites without freeing (a leak, never a double
    /// free).
    fn string_overwrite_locals(&self, func: &HirFunction) -> (HashSet<usize>, HashSet<usize>) {
        let mut out = HashSet::new();
        if is_module_init_function(&func.name) || self.poisoned || self.has_transient_scope {
            return (out, HashSet::new());
        }
        struct StringOverwriteScan<'a> {
            a: &'a Analysis<'a>,
            bad: HashSet<usize>,
            init_ok: HashSet<usize>,
            has_defer: bool,
            /// Locals handed out by `return x` or a tail `x`: never final-dropped.
            returned: HashSet<usize>,
        }
        impl StringReadScan for StringOverwriteScan<'_> {
            fn local_ty(&self, idx: usize) -> TypeId {
                self.a.local_ty(idx)
            }
            fn shadowed(&self, name: &str) -> bool {
                self.a.borrow.map_or(true, |b| b.shadows(name))
            }
            fn mark_bad(&mut self, idx: usize) {
                self.bad.insert(idx);
            }
            fn visit_expr(&mut self, e: &HirExpr) {
                self.expr(e);
            }
        }
        impl StringOverwriteScan<'_> {
            /// Todo 1125: or a direct call to a fresh-text function; lowering
            /// stores that call's own result or a private copy of it
            /// (`MirLowerer::own_fresh_text_write`).
            fn is_fresh_or_lit(&self, e: &HirExpr) -> bool {
                if e.ty == TypeId::STRING {
                    return matches!(e.kind, HirExprKind::String(_))
                        || is_fresh_text_expr(e, self.a.borrow, Some(self.a.registry));
                }
                // An untyped fresh-text lambda's `any` result is a fresh
                // string or a non-heap scalar (`fresh_text_lambda_locals`);
                // `Drop STRING` (`rt_string_release_fresh`) frees only a
                // registered heap string.
                e.ty == TypeId::ANY
                    && matches!(&e.kind, HirExprKind::Call { func, .. }
                        if matches!(&func.kind, HirExprKind::Local(idx) if self.a.text_lambdas.contains(idx)))
            }
            fn allow_direct_read(&mut self, e: &HirExpr) {
                if matches!(e.kind, HirExprKind::Local(_)) {
                    return;
                }
                self.expr(e);
            }
            fn stmts(&mut self, stmts: &[HirStmt], is_tail: bool) {
                let last = stmts.len().saturating_sub(1);
                for (i, s) in stmts.iter().enumerate() {
                    self.stmt(s, is_tail && i == last);
                }
            }
            fn stmt(&mut self, stmt: &HirStmt, is_tail: bool) {
                match stmt {
                    HirStmt::Let { local_index, value, .. } => {
                        let slot_ty = self.a.local_ty(*local_index);
                        if let Some(v) = value {
                            let slot_ok = slot_ty == TypeId::STRING
                                || (slot_ty == TypeId::ANY && v.ty == TypeId::ANY);
                            if slot_ok && self.is_fresh_or_lit(v) {
                                self.init_ok.insert(*local_index);
                            } else {
                                self.bad.insert(*local_index);
                            }
                            self.expr(v);
                        } else {
                            self.bad.insert(*local_index);
                        }
                    }
                    HirStmt::Assign { target, value } => {
                        if let HirExprKind::Local(idx) = &target.kind {
                            let slot_ty = self.a.local_ty(*idx);
                            let slot_ok = (slot_ty == TypeId::STRING && target.ty == TypeId::STRING)
                                || (slot_ty == TypeId::ANY && value.ty == TypeId::ANY);
                            if slot_ok
                                && self.is_fresh_or_lit(value)
                                && !expr_has_block(value)
                            {
                                // Safe overwriting assignment (including self-concats like `s = s + x`).
                            } else {
                                self.bad.insert(*idx);
                            }
                        } else {
                            self.expr(target);
                        }
                        self.expr(value);
                    }
                    HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        ..
                    } => {
                        self.expr(condition);
                        self.stmts(then_block, is_tail);
                        if let Some(b) = else_block {
                            self.stmts(b, is_tail);
                        }
                    }
                    HirStmt::While {
                        condition,
                        body,
                        invariants,
                        ..
                    } => {
                        for c in invariants {
                            self.expr(&c.condition);
                        }
                        self.expr(condition);
                        self.stmts(body, false);
                    }
                    HirStmt::Loop { body, .. } | HirStmt::Defer { body } => self.stmts(body, false),
                    HirStmt::For {
                        pattern_local,
                        iterable,
                        body,
                        invariants,
                        ..
                    } => {
                        for c in invariants {
                            self.expr(&c.condition);
                        }
                        if let Some(idx) = pattern_local {
                            self.bad.insert(*idx);
                        }
                        self.expr(iterable);
                        self.stmts(body, false);
                    }
                    HirStmt::Return(Some(e))
                        if !self.has_defer && matches!(e.kind, HirExprKind::Local(_)) && e.ty == TypeId::STRING =>
                    {
                        // Returning the final value does not alias any previously overwritten string.
                        if let HirExprKind::Local(idx) = &e.kind {
                            self.returned.insert(*idx);
                        }
                    }
                    HirStmt::Expr(e)
                        if is_tail
                            && !self.has_defer
                            && matches!(e.kind, HirExprKind::Local(_))
                            && e.ty == TypeId::STRING =>
                    {
                        // Function tail expression return does not alias any previously overwritten string.
                        if let HirExprKind::Local(idx) = &e.kind {
                            self.returned.insert(*idx);
                        }
                    }
                    _ => {
                        for e in stmt_direct_exprs(stmt) {
                            self.expr(e);
                        }
                    }
                }
            }
            fn expr(&mut self, e: &HirExpr) {
                // `rt_value_to_string` returns a string argument unchanged: its
                // result aliases the local, so it is not a pure read (todo 878,
                // as in `text_loop_var_only_read`).
                let identity = matches!(&e.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_value_to_string");
                if !identity && scan_pure_string_consumer(self, e) {
                    return;
                }
                match &e.kind {
                    HirExprKind::Local(idx) => {
                        self.bad.insert(*idx);
                    }
                    // Todo 1125: a text local passed bare to a parameter every
                    // definition of the callee only reads is not kept by the
                    // call (`BorrowSummary::text_param_borrows`).
                    HirExprKind::Call { func, args }
                        if matches!(&func.kind, HirExprKind::Global(callee)
                            if self.a.borrow.is_some_and(|b| b.has_text_borrows(callee))) =>
                    {
                        let HirExprKind::Global(callee) = &func.kind else {
                            unreachable!()
                        };
                        let borrow = self.a.borrow.expect("checked above");
                        for (pos, a) in args.iter().enumerate() {
                            let lent = a.ty == TypeId::STRING
                                && matches!(a.kind, HirExprKind::Local(idx) if self.a.local_ty(idx) == TypeId::STRING)
                                && borrow.text_param_borrows(callee, pos, args.len());
                            if !lent {
                                self.expr(a);
                            }
                        }
                    }
                    HirExprKind::MethodCall {
                        receiver, method, args, ..
                    } => {
                        if let HirExprKind::Local(idx) = &receiver.kind {
                            let local_ty = self.a.local_ty(*idx);
                            let typed_read = args.is_empty()
                                && matches!(method.as_str(), "len" | "char_count" | "byte_len" | "is_empty")
                                && receiver.ty == TypeId::STRING
                                && local_ty == TypeId::STRING;
                            let erased_builtin_read = local_ty == TypeId::ANY
                                && matches!(
                                    (method.as_str(), args.len()),
                                    ("len" | "length" | "is_empty", 0) | ("starts_with" | "ends_with" | "index_of", 1)
                                )
                                && !self.shadowed(method);
                            if !typed_read && !erased_builtin_read {
                                self.bad.insert(*idx);
                            }
                        } else {
                            self.expr(receiver);
                        }
                        for a in args {
                            self.expr(a);
                        }
                    }
                    HirExprKind::Binary {
                        op: crate::hir::BinOp::Eq | crate::hir::BinOp::NotEq,
                        left,
                        right,
                    } => {
                        self.allow_direct_read(left);
                        self.allow_direct_read(right);
                    }
                    HirExprKind::BuiltinCall { name, args }
                        if matches!(
                            name.as_str(),
                            "print"
                                | "println"
                                | "rt_print_value"
                                | "rt_println_value"
                                | "rt_print_str"
                                | "rt_println_str"
                        ) =>
                    {
                        for a in args {
                            self.allow_direct_read(a);
                        }
                    }
                    HirExprKind::Lambda { .. }
                    | HirExprKind::GeneratorCreate { .. }
                    | HirExprKind::FutureCreate { .. }
                    | HirExprKind::ActorSpawn { .. } => {
                        let mut locals = HashSet::new();
                        collect_locals_expr(e, &mut locals);
                        self.bad.extend(locals);
                    }
                    HirExprKind::LetIn { local_idx, value, body } => {
                        self.bad.insert(*local_idx);
                        self.expr(value);
                        self.expr(body);
                    }
                    HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                        self.stmts(stmts, false);
                    }
                    _ => {
                        let mut children = Vec::new();
                        expr_children(e, &mut children);
                        for c in children {
                            self.expr(c);
                        }
                    }
                }
            }
        }
        let mut scan = StringOverwriteScan {
            a: self,
            bad: HashSet::new(),
            init_ok: HashSet::new(),
            has_defer: stmts_have_defer(&func.body),
            returned: HashSet::new(),
        };
        scan.stmts(&func.body, true);
        for idx in scan.init_ok {
            if idx >= self.nparams
                && !scan.bad.contains(&idx)
                && !self.closure_locals.contains(&idx)
                && self.let_counts.get(&idx) == Some(&1)
            {
                out.insert(idx);
            }
        }
        // Final drop at the end of the declaring list: never for a returned
        // local, never with a `defer` (it runs after the list ends and may
        // read the slot), never with an inlined sspec example (its `return`
        // jumps past `Let`s to `rt_bdd_it_end` and on to the list's end, see
        // `ExitReleaseWalk::list`).
        let final_drop = if scan.has_defer || stmts_have_bdd_example(&func.body) {
            HashSet::new()
        } else {
            out.iter().copied().filter(|idx| !scan.returned.contains(idx)).collect()
        };
        (out, final_drop)
    }
}

/// Keep the candidates whose every mention lies in the declaring statement
/// list strictly after the `Let`. Early exits from the `Let` onward are
/// released on their own edge (`ExitReleaseWalk`) for the `exit_ok` locals
/// and disqualify the others.
fn release_sites_in_stmts(
    stmts: &[HirStmt],
    candidates: &HashSet<usize>,
    exit_ok: &HashSet<usize>,
    total: &HashMap<usize, usize>,
    out: &mut HashSet<usize>,
) {
    for (i, stmt) in stmts.iter().enumerate() {
        if let HirStmt::Let {
            local_index,
            value: Some(_),
            ..
        } = stmt
        {
            if candidates.contains(local_index) {
                let later: usize = stmts[i + 1..].iter().map(|s| count_mentions_stmt(s, *local_index)).sum();
                // The `Let` itself is one mention; a self-reference in the
                // initializer or any mention outside `stmts[i + 1..]` (an
                // earlier statement of a loop body, a sibling list) breaks
                // the equality.
                if total.get(local_index) == Some(&(later + 1))
                    && (exit_ok.contains(local_index) || !stmts[i..].iter().any(stmt_has_exit))
                {
                    out.insert(*local_index);
                }
            }
        }
        match stmt {
            HirStmt::If {
                then_block, else_block, ..
            } => {
                release_sites_in_stmts(then_block, candidates, exit_ok, total, out);
                if let Some(else_block) = else_block {
                    release_sites_in_stmts(else_block, candidates, exit_ok, total, out);
                }
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                release_sites_in_stmts(body, candidates, exit_ok, total, out)
            }
            _ => {}
        }
        for e in stmt_direct_exprs(stmt) {
            release_sites_in_expr(e, candidates, exit_ok, total, out);
        }
    }
}

/// S3: for each released array local, the `obj.f = x` statement that is a
/// direct member of its declaring list and after which the list never
/// mentions `x` again. The scan already proved that store is one lowering
/// copies (`ReleaseScan::copied_field_store`); handing the buffer over there
/// is indistinguishable from copying it and then releasing the local.
fn field_store_moves_in_stmts(
    stmts: &[HirStmt],
    released: &HashSet<usize>,
    exit_ok: &HashSet<usize>,
    out: &mut HashMap<usize, usize>,
) {
    for (i, stmt) in stmts.iter().enumerate() {
        if let HirStmt::Let { local_index, .. } = stmt {
            if released.contains(local_index) && exit_ok.contains(local_index) {
                let last = stmts[i + 1..]
                    .iter()
                    .rposition(|s| count_mentions_stmt(s, *local_index) > 0)
                    .map(|pos| &stmts[i + 1 + pos]);
                if let Some(store @ HirStmt::Assign { target, value }) = last {
                    if matches!(target.kind, HirExprKind::FieldAccess { .. })
                        && matches!(value.kind, HirExprKind::Local(x) if x == *local_index)
                        && count_mentions_stmt(store, *local_index) == 1
                        && !stmt_has_exit(store)
                    {
                        out.insert(store as *const HirStmt as usize, *local_index);
                    }
                }
            }
        }
        for child in child_stmt_lists(stmt) {
            field_store_moves_in_stmts(child, released, exit_ok, out);
        }
        for e in stmt_direct_exprs(stmt) {
            field_store_moves_in_expr(e, released, exit_ok, out);
        }
    }
}

fn field_store_moves_in_expr(
    e: &HirExpr,
    released: &HashSet<usize>,
    exit_ok: &HashSet<usize>,
    out: &mut HashMap<usize, usize>,
) {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            field_store_moves_in_stmts(stmts, released, exit_ok, out)
        }
        HirExprKind::Lambda { .. } => {}
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                field_store_moves_in_expr(child, released, exit_ok, out);
            }
        }
    }
}

fn release_sites_in_expr(
    e: &HirExpr,
    candidates: &HashSet<usize>,
    exit_ok: &HashSet<usize>,
    total: &HashMap<usize, usize>,
    out: &mut HashSet<usize>,
) {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            release_sites_in_stmts(stmts, candidates, exit_ok, total, out)
        }
        HirExprKind::Lambda { .. } => {}
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                release_sites_in_expr(child, candidates, exit_ok, total, out);
            }
        }
    }
}

/// `Local(o)` struct-literal array arguments reachable from `e` without
/// entering a nested statement list or lambda.
fn struct_arg_locals(a: &Analysis<'_>, e: &HirExpr, out: &mut Vec<usize>) {
    match &e.kind {
        HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. } | HirExprKind::Lambda { .. } => {}
        HirExprKind::StructInit { ty, fields } => {
            let inject_ctor = a.has_inject_ctor(*ty);
            for (i, f) in fields.iter().enumerate() {
                if let HirExprKind::Local(o) = &f.kind {
                    if !inject_ctor && struct_arg_gets_private_buffer(&f.kind, a.array_slot(*ty, i, f), &a.handed_over)
                    {
                        out.push(*o);
                    }
                } else {
                    struct_arg_locals(a, f, out);
                }
            }
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                struct_arg_locals(a, child, out);
            }
        }
    }
}

/// True when `s` is provably not read again after `stmts[pos]` before being
/// overwritten or going out of scope. Anything unclear answers false.
fn dead_after(stmts: &[HirStmt], pos: usize, s: usize) -> bool {
    for stmt in &stmts[pos + 1..] {
        if let HirStmt::Assign { target, value } = stmt {
            if matches!(target.kind, HirExprKind::Local(t) if t == s) && count_mentions_expr(value, s) == 0 {
                return true;
            }
        }
        if count_mentions_stmt(stmt, s) > 0 || has_loop_exit_at_depth0(stmt) {
            return false;
        }
    }
    // Fell off the list: dead only if this list re-declares (initializes) `s`
    // on every entry.
    stmts
        .iter()
        .any(|st| matches!(st, HirStmt::Let { local_index, value: Some(_), .. } if *local_index == s))
}

fn has_loop_exit_at_depth0(stmt: &HirStmt) -> bool {
    match stmt {
        HirStmt::Break | HirStmt::Continue => true,
        HirStmt::If {
            then_block, else_block, ..
        } => {
            then_block.iter().any(has_loop_exit_at_depth0)
                || else_block
                    .as_ref()
                    .is_some_and(|b| b.iter().any(has_loop_exit_at_depth0))
        }
        // A nested loop owns its own break/continue.
        HirStmt::While { .. } | HirStmt::Loop { .. } | HirStmt::For { .. } => false,
        // A Block expression could hide one; be conservative.
        _ => stmt_direct_exprs(stmt).iter().any(|e| expr_has_block(e)),
    }
}

fn expr_has_block(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. } => true,
        HirExprKind::Lambda { .. } => false,
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(expr_has_block)
        }
    }
}

fn root_local(e: &HirExpr) -> Option<usize> {
    match &e.kind {
        HirExprKind::Local(idx) => Some(*idx),
        HirExprKind::FieldAccess { receiver, .. } | HirExprKind::Index { receiver, .. } => root_local(receiver),
        _ => None,
    }
}

pub(super) fn stmt_direct_exprs(stmt: &HirStmt) -> Vec<&HirExpr> {
    match stmt {
        HirStmt::Let { value: Some(v), .. } => vec![v],
        HirStmt::Assign { target, value } => vec![target, value],
        HirStmt::Expr(e) | HirStmt::Return(Some(e)) => vec![e],
        HirStmt::If { condition, .. } | HirStmt::While { condition, .. } => vec![condition],
        HirStmt::For { iterable, .. } => vec![iterable],
        HirStmt::Assert { condition, .. } | HirStmt::Assume { condition, .. } | HirStmt::Admit { condition, .. } => {
            vec![condition]
        }
        HirStmt::Calc { steps } => steps.iter().map(|s| &s.expr).collect(),
        HirStmt::InlineAsm { operands, .. } => operands.iter().map(|o| &o.expr).collect(),
        _ => Vec::new(),
    }
}

pub(super) fn count_mentions_stmt(stmt: &HirStmt, s: usize) -> usize {
    let mut locals = Vec::new();
    collect_local_uses_stmt(stmt, &mut locals);
    locals.into_iter().filter(|l| *l == s).count()
}

fn count_mentions_expr(e: &HirExpr, s: usize) -> usize {
    let mut locals = Vec::new();
    collect_local_uses_expr(e, &mut locals);
    locals.into_iter().filter(|l| *l == s).count()
}

fn collect_locals_expr(e: &HirExpr, out: &mut HashSet<usize>) {
    let mut locals = Vec::new();
    collect_local_uses_expr(e, &mut locals);
    out.extend(locals);
}

/// Every local mentioned (read, written, captured, bound) by `stmt`.
pub(super) fn collect_local_uses_stmt(stmt: &HirStmt, out: &mut Vec<usize>) {
    uses_stmt(stmt, out, true);
}

pub(super) fn collect_local_uses_expr(e: &HirExpr, out: &mut Vec<usize>) {
    uses_expr(e, out, true);
}

/// Like `collect_local_uses_stmt`, but a lambda's capture list does not
/// count: only what its body names. A capture-all lambda (`\: ..`) lists
/// every local in scope, yet its body can reach a local only by naming it.
pub(super) fn collect_local_mentions_stmt(stmt: &HirStmt, out: &mut Vec<usize>) {
    uses_stmt(stmt, out, false);
}

fn uses_stmt(stmt: &HirStmt, out: &mut Vec<usize>, captures_count: bool) {
    match stmt {
        HirStmt::Let { local_index, value, .. } => {
            out.push(*local_index);
            if let Some(v) = value {
                uses_expr(v, out, captures_count);
            }
        }
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            uses_expr(condition, out, captures_count);
            for s in then_block {
                uses_stmt(s, out, captures_count);
            }
            if let Some(b) = else_block {
                for s in b {
                    uses_stmt(s, out, captures_count);
                }
            }
        }
        HirStmt::While {
            condition,
            invariants,
            body,
            ..
        } => {
            uses_expr(condition, out, captures_count);
            for c in invariants {
                uses_expr(&c.condition, out, captures_count);
            }
            for s in body {
                uses_stmt(s, out, captures_count);
            }
        }
        HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
            for s in body {
                uses_stmt(s, out, captures_count);
            }
        }
        HirStmt::For {
            pattern_local,
            iterable,
            invariants,
            body,
            ..
        } => {
            if let Some(idx) = pattern_local {
                out.push(*idx);
            }
            uses_expr(iterable, out, captures_count);
            for c in invariants {
                uses_expr(&c.condition, out, captures_count);
            }
            for s in body {
                uses_stmt(s, out, captures_count);
            }
        }
        _ => {
            for e in stmt_direct_exprs(stmt) {
                uses_expr(e, out, captures_count);
            }
        }
    }
}

fn uses_expr(e: &HirExpr, out: &mut Vec<usize>, captures_count: bool) {
    match &e.kind {
        HirExprKind::Local(idx) => out.push(*idx),
        HirExprKind::Lambda {
            body,
            captures,
            param_local_indices,
            ..
        } => {
            if captures_count {
                out.extend(captures.iter().copied());
            }
            out.extend(param_local_indices.iter().copied());
            uses_expr(body, out, captures_count);
        }
        HirExprKind::LetIn { local_idx, value, body } => {
            out.push(*local_idx);
            uses_expr(value, out, captures_count);
            uses_expr(body, out, captures_count);
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            for s in stmts {
                uses_stmt(s, out, captures_count);
            }
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for child in children {
                uses_expr(child, out, captures_count);
            }
        }
    }
}

/// Direct sub-expressions of `e` (statement-list and lambda bodies excluded;
/// callers that need them handle those variants first).
pub(super) fn expr_children<'e>(e: &'e HirExpr, out: &mut Vec<&'e HirExpr>) {
    match &e.kind {
        HirExprKind::Binary { left, right, .. } => {
            out.push(left);
            out.push(right);
        }
        HirExprKind::Unary { operand, .. } => out.push(operand),
        HirExprKind::Call { func, args } => {
            out.push(func);
            out.extend(args.iter());
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            out.push(receiver);
            out.extend(args.iter());
        }
        HirExprKind::FieldAccess { receiver, .. } => out.push(receiver),
        HirExprKind::Index { receiver, index } => {
            out.push(receiver);
            out.push(index);
        }
        HirExprKind::Tuple(items)
        | HirExprKind::Array(items)
        | HirExprKind::VecLiteral(items)
        | HirExprKind::StructInit { fields: items, .. }
        | HirExprKind::BuiltinCall { args: items, .. }
        | HirExprKind::GpuIntrinsic { args: items, .. }
        | HirExprKind::TypeParamStaticCall { args: items, .. } => out.extend(items.iter()),
        HirExprKind::ArrayRepeat { value, count } => {
            out.push(value);
            out.push(count);
        }
        HirExprKind::Dict(pairs) => {
            for (k, v) in pairs {
                out.push(k);
                out.push(v);
            }
        }
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            out.push(condition);
            out.push(then_branch);
            if let Some(b) = else_branch {
                out.push(b);
            }
        }
        HirExprKind::Ref(inner)
        | HirExprKind::Deref(inner)
        | HirExprKind::Yield(inner)
        | HirExprKind::Await(inner)
        | HirExprKind::ContractOld(inner) => out.push(inner),
        HirExprKind::PointerNew { value, .. } => out.push(value),
        HirExprKind::Cast { expr, .. } => out.push(expr),
        HirExprKind::GeneratorCreate { body }
        | HirExprKind::FutureCreate { body }
        | HirExprKind::ActorSpawn { body } => out.push(body),
        HirExprKind::LetIn { value, body, .. } => {
            out.push(value);
            out.push(body);
        }
        HirExprKind::NeighborAccess { array, .. } => out.push(array),
        HirExprKind::Lambda { body, .. } => out.push(body),
        HirExprKind::Integer(_)
        | HirExprKind::Float(_)
        | HirExprKind::String(_)
        | HirExprKind::Bool(_)
        | HirExprKind::Nil
        | HirExprKind::Local(_)
        | HirExprKind::Global(_)
        | HirExprKind::Block(_)
        | HirExprKind::UnsafeBlock { .. }
        | HirExprKind::ContractResult
        | HirExprKind::ConstGeneric(_) => {}
    }
}

/// Mentions [`local_escapes_except`] does not count as escapes: listed
/// expression nodes (a callee's own result leaves) and the one `Let` that
/// binds the local (`returned_struct_free`).
#[derive(Debug, Default)]
pub(super) struct EscapeExempt {
    pub exprs: HashSet<*const HirExpr>,
    pub let_stmt: Option<*const HirStmt>,
}

/// Free-on-exit / release gate: `true` unless every mention of local `p` is
/// the root of a pure `FieldAccess` chain or listed in `ex`. A bare mention
/// (returned, bound, passed, stored, method receiver, array element), a
/// lambda capture, any mention inside a deferred body (lambda, generator,
/// future, actor) or any suspension point (`yield` / `await`) means the outer
/// block may outlive the frame, so it must not be freed. Field reads only
/// hand out inner words (text, arrays, nested blocks), never the outer block.
/// Any other `Let`, `for` binding or `LetIn` of the local is an escape, so
/// with `ex.let_stmt` set the local is bound exactly once.
pub(super) fn local_escapes_except(body: &[HirStmt], p: usize, ex: &EscapeExempt) -> bool {
    body.iter().any(|s| stmt_param_escapes(s, p, ex))
}

pub(super) fn expr_escapes_except(e: &HirExpr, p: usize, ex: &EscapeExempt) -> bool {
    expr_param_escapes(e, p, ex)
}

fn stmt_param_escapes(stmt: &HirStmt, p: usize, ex: &EscapeExempt) -> bool {
    match stmt {
        HirStmt::Let { local_index, value, .. } => {
            (*local_index == p && ex.let_stmt != Some(stmt as *const HirStmt))
                || value.as_ref().is_some_and(|v| expr_param_escapes(v, p, ex))
        }
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_param_escapes(condition, p, ex)
                || then_block.iter().any(|s| stmt_param_escapes(s, p, ex))
                || else_block
                    .as_ref()
                    .is_some_and(|b| b.iter().any(|s| stmt_param_escapes(s, p, ex)))
        }
        HirStmt::While {
            condition,
            invariants,
            body,
            ..
        } => {
            expr_param_escapes(condition, p, ex)
                || invariants.iter().any(|c| expr_mentions_local(&c.condition, p))
                || body.iter().any(|s| stmt_param_escapes(s, p, ex))
        }
        HirStmt::Loop { body, .. } | HirStmt::Defer { body } => body.iter().any(|s| stmt_param_escapes(s, p, ex)),
        HirStmt::For {
            pattern_local,
            iterable,
            invariants,
            body,
            ..
        } => {
            *pattern_local == Some(p)
                || expr_param_escapes(iterable, p, ex)
                || invariants.iter().any(|c| expr_mentions_local(&c.condition, p))
                || body.iter().any(|s| stmt_param_escapes(s, p, ex))
        }
        HirStmt::Assign { .. }
        | HirStmt::Return(_)
        | HirStmt::Expr(_)
        | HirStmt::Assert { .. }
        | HirStmt::Assume { .. }
        | HirStmt::Admit { .. }
        | HirStmt::Calc { .. }
        | HirStmt::InlineAsm { .. } => stmt_direct_exprs(stmt)
            .into_iter()
            .any(|e| expr_param_escapes(e, p, ex)),
        HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } => false,
    }
}

fn expr_param_escapes(e: &HirExpr, p: usize, ex: &EscapeExempt) -> bool {
    if ex.exprs.contains(&(e as *const HirExpr)) {
        return false;
    }
    match &e.kind {
        HirExprKind::FieldAccess { .. } if place_root_local(e) == Some(p) => false,
        HirExprKind::Local(idx) => *idx == p,
        HirExprKind::Yield(_) | HirExprKind::Await(_) => true,
        // An address, raw pointer or cast may point INTO the outer block; a
        // deferred body (lambda, generator, future, actor) may outlive the frame.
        HirExprKind::Ref(_)
        | HirExprKind::Deref(_)
        | HirExprKind::PointerNew { .. }
        | HirExprKind::Cast { .. }
        | HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. } => count_mentions_expr(e, p) > 0,
        HirExprKind::LetIn { local_idx, value, body } => {
            *local_idx == p || expr_param_escapes(value, p, ex) || expr_param_escapes(body, p, ex)
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts.iter().any(|s| stmt_param_escapes(s, p, ex))
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| expr_param_escapes(c, p, ex))
        }
    }
}

/// Copy-elision gate: `p` is never mutated and never escapes in `body`.
///
/// Stricter than the scope-exit release gate ([`local_escapes_except`]): a
/// write through a field chain rooted at `p` (`p.x = 1`, `p.inner.x = 1`)
/// does not let `p` escape, so the release gate allows it, but without a
/// private copy that write would land in the aliased source slot (an array
/// element or tuple slot). Any `defer`, bare mention (return, call argument,
/// binding, method receiver, capture, `Ref`/`Cast`), suspension point or
/// rebinding also keeps the copy.
/// Bug: doc/08_tracking/bug/for_loop_struct_copy_per_iteration_alloc_2026-11-05.md
pub(super) fn local_never_mutated_or_escaping(body: &[HirStmt], p: usize, ex: &EscapeExempt) -> bool {
    if super::returned_struct_free::has_defer(body) || local_escapes_except(body, p, ex) {
        return false;
    }
    !stmts_assign_local(body, p)
}

pub(super) fn stmts_assign_local(stmts: &[HirStmt], p: usize) -> bool {
    stmts.iter().any(|stmt| {
        if let HirStmt::Assign { target, .. } = stmt {
            if expr_mentions_local(target, p) {
                return true;
            }
        }
        child_stmt_lists(stmt)
            .into_iter()
            .any(|list| stmts_assign_local(list, p))
            || stmt_direct_exprs(stmt).into_iter().any(|e| expr_assigns_local(e, p))
    })
}

pub(super) fn expr_assigns_local(e: &HirExpr, p: usize) -> bool {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts_assign_local(stmts, p),
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| expr_assigns_local(c, p))
        }
    }
}

/// True when any statement in `stmts` writes through the local `p`: an
/// assignment whose target is a `FieldAccess` chain rooted at `p` (`v = ...`,
/// `v.x = ...`, `v.inner.x = ...`; compound forms desugar to these). A mere
/// mention of `p` inside another place's target, such as `m[v] = x` using `v`
/// as a key, does not write `p`.
///
/// An `Index` target (`v.arr[i] = x`, `v.pts[i].x = 1`) does not write `p`:
/// the per-iteration copy is shallow, so it shares the indexed buffer with
/// the source element and protects nothing. The one exception is an `Index`
/// whose receiver `may_be_value_struct` (a value struct with an index-set
/// operator, or an unknown type): that is a write into the receiver's own
/// storage, so the walk continues through it.
pub(super) fn stmts_write_through_local(
    stmts: &[HirStmt],
    p: usize,
    may_be_value_struct: &dyn Fn(TypeId) -> bool,
) -> bool {
    stmts.iter().any(|stmt| {
        if let HirStmt::Assign { target, .. } = stmt {
            if write_root_local(target, may_be_value_struct) == Some(p) {
                return true;
            }
        }
        child_stmt_lists(stmt)
            .into_iter()
            .any(|list| stmts_write_through_local(list, p, may_be_value_struct))
            || stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| expr_writes_through_local(e, p, may_be_value_struct))
    })
}

fn expr_writes_through_local(e: &HirExpr, p: usize, may_be_value_struct: &dyn Fn(TypeId) -> bool) -> bool {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_write_through_local(stmts, p, may_be_value_struct)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .any(|c| expr_writes_through_local(c, p, may_be_value_struct))
        }
    }
}

/// Root local of an assignment target: [`place_root_local`], extended through
/// an `Index` only when the indexed receiver may be a value struct.
fn write_root_local(e: &HirExpr, may_be_value_struct: &dyn Fn(TypeId) -> bool) -> Option<usize> {
    match &e.kind {
        HirExprKind::Index { receiver, .. } if may_be_value_struct(receiver.ty) => {
            write_root_local(receiver, may_be_value_struct)
        }
        HirExprKind::FieldAccess { receiver, .. } => write_root_local(receiver, may_be_value_struct),
        _ => place_root_local(e),
    }
}

/// True when any statement in `stmts` calls a method on local `p` itself or on
/// a field chain of it whose type `is_value_struct` (`v.bump()`,
/// `v.inner.bump()`). The caller passes a conservative predicate that also
/// answers true for `ANY`, erased generic and unresolved types. The seed has no `me`/read-only marker on a method at MIR
/// time, so every such call counts as a possible write through the receiver.
/// A call on an array/text/dict field (`v.items.len()`) does not count: the
/// shallow per-iteration copy would share that field anyway.
pub(super) fn stmts_call_method_on_local(stmts: &[HirStmt], p: usize, is_value_struct: &dyn Fn(TypeId) -> bool) -> bool {
    stmts.iter().any(|stmt| {
        child_stmt_lists(stmt)
            .into_iter()
            .any(|list| stmts_call_method_on_local(list, p, is_value_struct))
            || stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| expr_calls_method_on_local(e, p, is_value_struct))
    })
}

fn expr_calls_method_on_local(e: &HirExpr, p: usize, is_value_struct: &dyn Fn(TypeId) -> bool) -> bool {
    match &e.kind {
        HirExprKind::MethodCall { receiver, .. }
            if matches!(receiver.kind, HirExprKind::Local(i) if i == p)
                || (place_root_local(receiver) == Some(p) && is_value_struct(receiver.ty)) =>
        {
            true
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_call_method_on_local(stmts, p, is_value_struct)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .any(|c| expr_calls_method_on_local(c, p, is_value_struct))
        }
    }
}

/// The storage place whose mutation could change the struct block a place
/// read (`arr[i]`, `s.f`, `arr[i].f`, or a bare `s`) loaded: the outermost
/// `Local` / `Global` / `FieldAccess` chain. `None` for computed shapes
/// (`if`, `let`, block), which keep their copy.
pub(super) fn place_storage_root(e: &HirExpr) -> Option<&HirExpr> {
    match &e.kind {
        HirExprKind::Local(_) | HirExprKind::Global(_) => Some(e),
        HirExprKind::FieldAccess { receiver, .. } | HirExprKind::Index { receiver, .. } => place_storage_root(receiver),
        _ => None,
    }
}

/// True when `stmts` mutates a struct element (or field of an element) stored under `local`
/// via field/index assignment or a method call whose receiver may be a value struct.
pub(super) fn stmts_mutate_struct_elem_of_local(
    stmts: &[HirStmt],
    local: usize,
    may_be_value_struct: &dyn Fn(TypeId) -> bool,
) -> bool {
    stmts.iter().any(|stmt| {
        if let HirStmt::Assign { target, .. } = stmt {
            if matches!(target.kind, HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. })
                && place_storage_root(target).and_then(place_root_local) == Some(local)
            {
                return true;
            }
        }
        child_stmt_lists(stmt)
            .into_iter()
            .any(|list| stmts_mutate_struct_elem_of_local(list, local, may_be_value_struct))
            || stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| expr_mutates_struct_elem_of_local(e, local, may_be_value_struct))
    })
}

fn expr_mutates_struct_elem_of_local(
    e: &HirExpr,
    local: usize,
    may_be_value_struct: &dyn Fn(TypeId) -> bool,
) -> bool {
    match &e.kind {
        HirExprKind::MethodCall { receiver, .. }
            if place_storage_root(receiver).and_then(place_root_local) == Some(local)
                && may_be_value_struct(receiver.ty) =>
        {
            true
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_mutate_struct_elem_of_local(stmts, local, may_be_value_struct)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .any(|c| expr_mutates_struct_elem_of_local(c, local, may_be_value_struct))
        }
    }
}

/// The statement the HIR emits to open an inlined sspec `it` or `describe` scope.
pub(super) fn is_bdd_example_start(stmt: &HirStmt) -> bool {
    matches!(stmt, HirStmt::Expr(HirExpr { kind: HirExprKind::BuiltinCall { name, .. }, .. }) if matches!(name.as_str(), "rt_bdd_it_start_rv" | "rt_bdd_describe_start_rv"))
}

/// Some statement list in `stmts` (nested ones and expression blocks
/// included) opens an inlined sspec example (`is_bdd_example_start`).
pub(super) fn stmts_have_bdd_example(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|s| {
        is_bdd_example_start(s)
            || child_stmt_lists(s).into_iter().any(stmts_have_bdd_example)
            || stmt_direct_exprs(s).into_iter().any(expr_has_bdd_example)
    })
}

fn expr_has_bdd_example(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts_have_bdd_example(stmts),
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(expr_has_bdd_example)
        }
    }
}

#[test]
fn indexed_leaf_writer_requires_two_plain_i64_arrays_and_a_final_borrow() {
    let mut registry = TypeRegistry::new();
    let mut array = |element, size| registry.register(HirType::Array { element, size });
    let param = array(TypeId::I64, None);
    let arg = array(TypeId::I64, None);
    assert_ne!(param, arg);
    let rejected = [
        array(TypeId::U64, None),
        array(TypeId::ANY, None),
        array(TypeId::UNKNOWN, None),
        array(TypeId::I64, Some(2)),
        TypeId::I64,
        TypeId::UNKNOWN,
        registry.register(HirType::Tuple(vec![TypeId::I64])),
    ];
    let mut summary = BorrowSummary::default();
    summary.indexed_leaf_writers.insert("write".into(), param);
    assert!(!summary.indexed_leaf_writer("write", arg, &registry));
    summary.params.insert("write".into(), vec![Some(TypeId::I64)]);
    assert!(summary.indexed_leaf_writer("write", arg, &registry));
    assert!(!summary.indexed_leaf_writer("other", arg, &registry));
    for ty in rejected {
        summary.indexed_leaf_writers.insert("write".into(), param);
        assert!(!summary.indexed_leaf_writer("write", ty, &registry));
        summary.indexed_leaf_writers.insert("write".into(), ty);
        assert!(!summary.indexed_leaf_writer("write", arg, &registry));
    }
}

#[cfg(test)]
mod fresh_text_lambda_borrow_tests {
    use super::*;

    fn local(idx: usize, ty: TypeId) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Local(idx),
            ty,
        }
    }

    fn text_lit(s: &str) -> HirExpr {
        HirExpr {
            kind: HirExprKind::String(s.to_string()),
            ty: TypeId::STRING,
        }
    }

    fn int_lit(n: i64) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Integer(n),
            ty: TypeId::I64,
        }
    }

    fn method_call(receiver: HirExpr, method: &str, args: Vec<HirExpr>, ty: TypeId) -> HirExpr {
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(receiver),
                method: method.to_string(),
                args,
                generic_args: vec![],
                dispatch: crate::hir::DispatchMode::Static,
            },
            ty,
        }
    }

    #[test]
    fn lambda_param_only_read_admits_typed_text_method_args_and_receivers() {
        let borrow = BorrowSummary::default();
        let p_str = local(0, TypeId::STRING);
        // "abc".count(s), "abc".replace("b", s), "abc".replace(s, "z")
        assert!(lambda_param_only_read(
            &method_call(text_lit("abc"), "count", vec![p_str.clone()], TypeId::I64),
            0,
            true,
            &borrow
        ));
        assert!(lambda_param_only_read(
            &method_call(
                text_lit("abc"),
                "replace",
                vec![text_lit("b"), p_str.clone()],
                TypeId::STRING
            ),
            0,
            true,
            &borrow
        ));
        assert!(lambda_param_only_read(
            &method_call(
                text_lit("abc"),
                "replace",
                vec![p_str.clone(), text_lit("z")],
                TypeId::STRING
            ),
            0,
            true,
            &borrow
        ));
        // Typed text receiver: s.count("a"), s.trim(), s.substring(0, 2)
        assert!(lambda_param_only_read(
            &method_call(p_str.clone(), "count", vec![text_lit("a")], TypeId::I64),
            0,
            true,
            &borrow
        ));
        assert!(lambda_param_only_read(
            &method_call(p_str.clone(), "trim", vec![], TypeId::STRING),
            0,
            true,
            &borrow
        ));
        assert!(lambda_param_only_read(
            &method_call(
                p_str.clone(),
                "substring",
                vec![int_lit(0), int_lit(2)],
                TypeId::STRING
            ),
            0,
            true,
            &borrow
        ));
        // rt_value_format_string(s, ...)
        let fmt_call = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_value_format_string".to_string(),
                args: vec![p_str.clone(), int_lit(0)],
            },
            ty: TypeId::STRING,
        };
        assert!(lambda_param_only_read(&fmt_call, 0, true, &borrow));
    }

    #[test]
    fn lambda_param_only_read_rejects_shadowed_and_untyped_receivers() {
        let mut shadowed = BorrowSummary::default();
        shadowed.co_compiled.insert("count".to_string());
        shadowed.co_compiled.insert("rt_string_replace".to_string());
        shadowed.co_compiled.insert("rt_slice_text_bytes".to_string());
        shadowed.co_compiled.insert("rt_value_format_string".to_string());

        let p_str = local(0, TypeId::STRING);
        assert!(!lambda_param_only_read(
            &method_call(text_lit("abc"), "count", vec![p_str.clone()], TypeId::I64),
            0,
            true,
            &shadowed
        ));
        assert!(!lambda_param_only_read(
            &method_call(
                text_lit("abc"),
                "replace",
                vec![text_lit("b"), p_str.clone()],
                TypeId::STRING
            ),
            0,
            true,
            &shadowed
        ));
        assert!(!lambda_param_only_read(
            &method_call(
                p_str.clone(),
                "substring",
                vec![int_lit(0), int_lit(2)],
                TypeId::STRING
            ),
            0,
            true,
            &shadowed
        ));
        let fmt_call = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_value_format_string".to_string(),
                args: vec![p_str.clone()],
            },
            ty: TypeId::STRING,
        };
        assert!(!lambda_param_only_read(&fmt_call, 0, true, &shadowed));

        // Non-STRING receiver (`ANY`) must not be admitted for `count` arg or `trim`/`substring` receiver.
        let clean = BorrowSummary::default();
        let p_any = local(0, TypeId::ANY);
        assert!(!lambda_param_only_read(
            &method_call(local(1, TypeId::ANY), "count", vec![p_str], TypeId::I64),
            0,
            true,
            &clean
        ));
        assert!(!lambda_param_only_read(
            &method_call(p_any.clone(), "trim", vec![], TypeId::STRING),
            0,
            true,
            &clean
        ));
        assert!(!lambda_param_only_read(
            &method_call(p_any, "substring", vec![int_lit(0), int_lit(2)], TypeId::STRING),
            0,
            true,
            &clean
        ));
    }

    #[test]
    fn expr_mentions_local_and_lambda_stmt_only_read_walk_block_and_unsafe_block() {
        let borrow = BorrowSummary::default();
        let p_str = local(0, TypeId::STRING);
        let kept = local(1, TypeId::ANY);
        let push_stmt = HirStmt::Expr(method_call(kept.clone(), "push", vec![p_str.clone()], TypeId::VOID));

        let unsafe_block = HirExpr {
            kind: HirExprKind::UnsafeBlock {
                statements: vec![push_stmt.clone()],
                capabilities: vec![],
            },
            ty: TypeId::VOID,
        };
        let plain_block = HirExpr {
            kind: HirExprKind::Block(vec![HirStmt::Loop {
                body: vec![push_stmt],
                simd_requested: false,
            }]),
            ty: TypeId::VOID,
        };
        let capture_lambda = HirExpr {
            kind: HirExprKind::Lambda {
                params: vec![],
                body: Box::new(int_lit(0)),
                captures: vec![0],
                param_local_indices: vec![],
            },
            ty: TypeId::ANY,
        };

        assert!(expr_mentions_local(&unsafe_block, 0));
        assert!(expr_mentions_local(&plain_block, 0));
        assert!(expr_mentions_local(&capture_lambda, 0));
        assert!(!expr_mentions_local(&unsafe_block, 99));

        // Non-tail UnsafeBlock / Block expr stmt, Return(UnsafeBlock), and Assign
        // target mentioning `p` inside an UnsafeBlock must NOT count as read-only.
        assert!(!lambda_stmt_only_read(&HirStmt::Expr(unsafe_block.clone()), 0, &borrow));
        assert!(!lambda_stmt_only_read(&HirStmt::Expr(plain_block), 0, &borrow));
        assert!(!lambda_stmt_only_read(
            &HirStmt::Return(Some(unsafe_block.clone())),
            0,
            &borrow
        ));
        let idx_target = HirExpr {
            kind: HirExprKind::Index {
                receiver: Box::new(kept),
                index: Box::new(unsafe_block),
            },
            ty: TypeId::ANY,
        };
        assert!(!lambda_stmt_only_read(
            &HirStmt::Assign {
                target: idx_target,
                value: int_lit(1),
            },
            0,
            &borrow
        ));

        // Control: an UnsafeBlock that does not mention `p` keeps read-only status.
        let unrelated_unsafe = HirExpr {
            kind: HirExprKind::UnsafeBlock {
                statements: vec![HirStmt::Expr(int_lit(7))],
                capabilities: vec![],
            },
            ty: TypeId::I64,
        };
        assert!(!expr_mentions_local(&unrelated_unsafe, 0));
        assert!(lambda_stmt_only_read(&HirStmt::Expr(unrelated_unsafe), 0, &borrow));
    }
}
