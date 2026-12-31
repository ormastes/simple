//! Free the OUTER block of a struct a call returned, when the caller provably
//! drops it.
//!
//! Native and JIT code never reclaimed a struct a function returned:
//! `fn relay(x: Memo) -> Memo: x` called 1M times retained ~73 MB. This pass
//! frees the returned block in two caller shapes:
//!
//! * (a) the call is an expression statement whose value nothing reads
//!   (see `collect_discarded_calls`: a later `Expr`/`return` in its list, or
//!   a list whose value is itself dead);
//! * (b) `val r = f(..)` where every other mention of `r` is the root of a
//!   pure `FieldAccess` chain (not returned, bound, passed, stored, captured,
//!   a method receiver, or under `Ref`/`Cast`), and every mention follows
//!   the `Let` in the same list. `r` is freed when its
//!   declaring statement list falls through, and before every `return`
//!   lexically after the `Let` in that list. `break`/`continue` edges leak
//!   (never a wrong free).
//!
//! Only the outer block is released. A field read may have handed out an
//! inner word (text, array, nested struct block), so nested blocks stay.
//!
//! Soundness rests on the callee: `Return` lowering makes no copy, so a
//! function that returns a global, a field, an array element, a `mut`
//! parameter or a stored parameter hands back storage someone else holds.
//! [`compute_fresh_struct_returns`] admits a function only when EVERY result
//! leaf is one of
//!
//! * a struct literal of the return type;
//! * a local bound by exactly one `Let` to such a literal, whose other
//!   mentions are only field chains;
//! * a non-`mut` parameter that receives the site-J entry copy
//!   (`MirLowerer::site_j_keeps_entry_copy` -- the SAME predicate the entry
//!   copy uses), whose other mentions are only field chains and which is
//!   never assigned. The copy is an `rt_alloc` block nobody else holds.
//!
//! Calls are NOT admitted as leaves (no transitive freshness yet), and
//! neither are generic, method or class results.
//!
//! `Result<S, E>` / `Option<S>` returns ([`compute_fresh_wrapped_returns`]):
//! every leaf is `Ok(p)` / `Some(p)` with `p` fresh by the rule above, a
//! scalar `Err(..)`, or `None`. The same two caller shapes apply; in (b) the
//! local may also be the argument of a variant test (`is_ok` ...) or of an
//! `unwrap()` that roots a field chain. The release reads the payload word,
//! frees the box through `rt_enum_release_fresh` (the box may be interned or
//! a singleton, which that call refuses), then frees the payload's outer
//! block behind the heap-tag check.
//!
//! Fresh call-argument temporaries (`f(g(x))`): a fresh struct passed by
//! value to a parameter the callee copies on entry and never keeps
//! ([`compute_entry_copy_params`]) is freed by the caller after the call.
//!
//! Bug: doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md
//! ("Fix (2026-12-01, Lane T)" and "Fresh call argument temporary" sections).

use std::collections::{HashMap, HashSet};

use crate::hir::{BinOp, HirExpr, HirExprKind, HirFunction, HirStmt, HirType, TypeId, TypeRegistry};

use super::array_move::{
    borrow_summary_def_ok, borrow_summary_def_ok_with, borrow_summary_name_ok, child_stmt_lists, count_mentions_stmt, expr_children,
    is_bdd_example_start, local_escapes_except, return_leaves, stmt_direct_exprs, EscapeExempt,
};
use super::lowering_core::MirLowerer;

/// Per-function release plan (see the module doc).
#[derive(Debug, Default, Clone)]
pub(crate) struct StructReturnReleases {
    /// (a) `HirStmt::Expr` statements (by address) that are a direct call to a
    /// fresh-struct function and are not the tail of their list.
    pub discarded_calls: HashSet<usize>,
    /// (b) locals whose single `Let` binds a fresh-struct call result and
    /// whose other mentions are only field chains.
    pub release_locals: HashSet<usize>,
    /// (b) exit edges: a `return` statement (by address) lexically after the
    /// `Let` of each listed local, in that local's declaring list.
    pub exit_releases: HashMap<usize, Vec<usize>>,
    /// The `release_locals` that hold a `Result`/`Option` from a
    /// `compute_fresh_wrapped_returns` callee (or an `Option` wrapper started
    /// at `None` and reassigned only to fresh wrapped calls / `None`).
    pub wrapped_locals: HashSet<usize>,
    /// Intersected inner value-struct fields for `wrapped_locals` across all
    /// fresh `Some`/`Ok` writes (empty unless every write guarantees the field).
    pub wrapped_inner_locals: HashMap<usize, Vec<InnerFree>>,
    /// Direct Some constructors whose scalar payload is separate from the box.
    pub scalar_option_locals: HashSet<usize>,
    /// `release_locals` whose callee has `fresh_inner_fields` and whose every
    /// mention is a field chain ending in a primitive scalar: the listed inner
    /// blocks are freed with the outer one (see `compute_fresh_inner_fields`).
    pub inner_locals: HashMap<usize, String>,
    /// Fresh call-argument temporaries: the consuming `Call` expression (by
    /// address) -> `(argument expression address, argument position)` of each
    /// argument that is a direct call to a fresh-struct function and lands in
    /// a parameter the callee copies on entry and never keeps
    /// ([`compute_entry_copy_params`]). The temporary is freed after the
    /// consuming call returns.
    pub arg_temp_consumers: HashMap<usize, Vec<(usize, usize)>>,
    /// The argument expressions (by address) listed in `arg_temp_consumers`.
    pub arg_temp_sources: HashSet<usize>,
    /// `release_locals` bound by their single `Let` to a struct literal of a
    /// value-struct type (the block that `StructInit` allocated, which no one
    /// else holds), with the inline inner literal blocks freed with it (empty
    /// unless every mention other than a lend is a scalar field chain).
    pub literal_locals: HashMap<usize, Vec<InnerFree>>,
    /// `literal_locals` members with no lends, no closure arguments, and every
    /// mention a primitive-scalar field chain (or unused): coerced `f64?`/float
    /// field boxes built solely for the literal die with the local.
    pub literal_coerced_locals: HashSet<usize>,
    /// Lends of a `literal_locals` member: `(Call expression address, local,
    /// callee, position)` of a bare argument at a `lend_params` position.
    /// Lowering must confirm each (`confirm_param_copy_lends`) before the
    /// local is released.
    pub literal_lends: Vec<(usize, usize, String, usize)>,
    /// `literal_locals` members whose single `Let` copies a place of the
    /// local's own value-struct type (`val x = m`, `var q = h.p`,
    /// `var q = a[i]`, `var q = other`, ...): the binding deep-copies
    /// (site G), so `x`/`q` is a private block unless copy-elided. Lowering
    /// confirms the `Let` emitted that `AggregateCopy` (`struct_release_ready`).
    /// The flag is true when every other mention is a scalar field chain (or a
    /// lend), so the copy's deep-copied inner blocks go with it (decided at
    /// release time from `entry_copy_deep_value_fields`, which this module
    /// cannot see).
    pub bind_locals: HashMap<usize, bool>,
    /// `release_locals` members whose single `Let` binds a FRESH ARRAY of
    /// structs: an array literal, or a direct call to a function in
    /// `fresh_array_returns`. The flag is true when every element is a block
    /// the array alone holds, so each element's outer block is freed with the
    /// buffer; false frees the buffer only (class elements, or a literal with
    /// an element that may alias). Every other mention of the local is a
    /// `.len()` or a scalar field read through an index
    /// ([`array_read_exempt`]). Lowering confirms the stored register is the
    /// `ArrayLit` or plain call result just emitted.
    pub array_locals: HashMap<usize, bool>,
    /// `array_locals` members declared by an array literal whose owned
    /// elements all carry the same inner value-struct blocks that only the
    /// element holds (every element is a struct literal, or a fresh-struct
    /// call, listing the field): the element type and the blocks freed below
    /// each element's outer block. Only recorded when every mention of the
    /// local is a `.len()` / scalar read, so no inner block is read out.
    pub array_inner: HashMap<usize, (TypeId, Vec<InnerFree>)>,
    /// (a) for arrays: `HirStmt::Expr` statements (by address) that are a
    /// direct call to a fresh-array function whose value nothing reads.
    pub discarded_array_calls: HashSet<usize>,
    /// `release_locals` bound to a `compute_fresh_wrapped_array_returns` call
    /// (`Option<[S]>` / `Result<[S], E>` around a fresh array literal) whose
    /// every other mention is the argument of a variant test.
    pub wrapped_array_locals: HashSet<usize>,
    /// (a) for wrapped arrays: discarded direct calls to such a callee.
    pub discarded_wrapped_array_calls: HashSet<usize>,
    /// Closure-call snapshots that die with the call: callee expression
    /// (by address, a `Local` bound once to a lambda) -> argument positions
    /// whose call-site copy (`copy_if_value_type`, indirect-call arm) may be
    /// freed right after the call. See [`plan_closure_snapshot_frees`].
    pub closure_snapshot_frees: HashMap<usize, Vec<usize>>,
    /// Calls of a closure that returns its parameter (`val f = \x: x`):
    /// callee expression (by address) -> the parameter position. The call's
    /// result IS that position's call-site snapshot, so the caller owns it.
    /// Lowering confirms a snapshot was made (`closure_owned_results`).
    pub closure_result_calls: HashMap<usize, usize>,
    /// `HirStmt::Expr` statements (by address) that discard such a call.
    pub closure_result_stmts: HashSet<usize>,
    /// `release_locals` members bound to such a call -> the snapshot's value-struct
    /// type (the slot itself may be `ANY`).
    pub closure_result_types: HashMap<usize, TypeId>,
    /// Bare-local arguments (by address) of those closure calls that do not
    /// escape through the call (read-only position, or an owned `\x: x`
    /// result). Also exempts a by-value parameter's entry copy.
    pub closure_arg_exempt: HashSet<usize>,
    /// Stage S5: proven solely-owned `[T]` / `[[T]]` array fields (and nested
    /// value-struct array fields) for `release_locals` / `wrapped_locals`.
    pub local_array_fields: HashMap<usize, StructArrayFields>,
    /// Stage S5: proven solely-owned `[T]` / `[[T]]` array fields for
    /// `StructInit`-bound locals (both `literal_locals` and JIT
    /// `block_release_locals`).
    pub literal_array_fields: HashMap<usize, StructArrayFields>,
    /// Stage S5: discarded `HirStmt::Expr(StructInit)` statements (by address)
    /// whose struct block (and owned inner/array fields) dies immediately.
    pub discarded_literals: HashSet<usize>,
    /// Stage S5: owned array and inner-struct fields for `discarded_literals`.
    pub discarded_literal_arrays: HashMap<usize, (StructArrayFields, Vec<InnerFree>)>,
    /// Stage S5: unbound inline struct temporaries within a statement
    /// (`make_holder(i).data.len()`, `Holder(...).rows.len()`), keyed by the
    /// temporary `HirExpr` address (also listed in `arg_temp_sources`).
    pub stmt_temp_structs: HashMap<usize, (TypeId, StructArrayFields, Vec<InnerFree>)>,
    /// Stage S5: owned array fields of `arg_temp_sources` temporaries passed to a
    /// parameter proven not to escape or mutate array fields.
    pub arg_temp_array_fields: HashMap<usize, StructArrayFields>,
}

/// What `compute_struct_return_releases` needs to know about a type: the
/// struct element type of an array type, and whether that struct is a value
/// struct (copied on a place read, so the literal's elements are private).
pub(crate) type ArrayElemInfo<'a> = &'a dyn Fn(TypeId) -> Option<(TypeId, bool)>;

/// A place expression (`x`, `g`, `a.f.g`, `a[i]` with pure index parts) whose
/// evaluation has no side effects, so two structurally equal mentions read the
/// same storage.
fn pure_place(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Local(_) | HirExprKind::Global(_) => true,
        HirExprKind::FieldAccess { receiver, .. } => pure_place(receiver),
        HirExprKind::Index { receiver, index } => {
            pure_place(receiver) && (pure_place(index) || matches!(index.kind, HirExprKind::Integer(_)))
        }
        _ => false,
    }
}

/// Element `i` of an array literal is a place that another element of the same
/// literal repeats (`[x, x]`, `[s.f, s.f]`): a REAL duplicate, which
/// `lower_array_expr` snapshots so the array holds two blocks. A place that is
/// mentioned once is stored as-is (it aliases the original, the self-hosted
/// compiler's `[self.builder]` transient-root idiom) and is NOT owned by the
/// array: a release frees the buffer only.
pub(super) fn array_literal_dup_place(elems: &[HirExpr], i: usize) -> bool {
    let el = &elems[i];
    pure_place(el) && elems.iter().enumerate().any(|(j, o)| j != i && o == el)
}

/// Element types of a fresh array whose buffer alone is released (nothing inside an
/// element needs freeing, and the literal constructor is the plain `ArrayLit`).
pub(crate) fn release_primitive_elem(ty: TypeId) -> bool {
    matches!(ty, TypeId::I64 | TypeId::I32 | TypeId::F64 | TypeId::BOOL)
}

/// The element `i` of the array literal `elems` (a non-empty `[a, b, ..]` of exactly
/// the struct element type) is a block the array alone holds. A struct
/// literal and a fresh-struct call create one; a value struct place is
/// snapshotted by `lower_array_expr` only when the literal repeats it.
fn array_element_owned(
    elems: &[HirExpr],
    i: usize,
    elem_ty: TypeId,
    fresh_structs: &HashMap<String, TypeId>,
    moved_params: &HashSet<*const HirExpr>,
) -> bool {
    let el = &elems[i];
    if el.ty != elem_ty {
        return false;
    }
    // A by-value param whose private entry copy the literal MOVES in
    // (`array_literal_param_moves`) is owned even when mentioned once.
    if moved_params.contains(&(el as *const HirExpr)) {
        return true;
    }
    match &el.kind {
        HirExprKind::StructInit { ty, .. } => *ty == elem_ty,
        HirExprKind::Local(_) | HirExprKind::Global(_) | HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } => {
            array_literal_dup_place(elems, i)
        }
        HirExprKind::Call { .. } => fresh_call_name(el, fresh_structs).is_some(),
        _ => false,
    }
}

/// Functions whose every result is a fresh array literal of owned value-struct
/// elements (`[x, x]`, `[Memo(..), make(n)]`). An array a function builds by
/// `push`, returns from a field or global, or reads from a parameter is not
/// listed: its buffer and elements may have other holders.
pub(crate) fn compute_fresh_array_returns(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    array_elem: ArrayElemInfo<'_>,
    fresh_structs: &HashMap<String, TypeId>,
    keeps_entry_copy: &dyn Fn(&HirFunction, usize) -> bool,
    push_chains: bool,
) -> HashMap<String, TypeId> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        let Some((elem_ty, value)) = array_elem(ret) else {
            continue;
        };
        let prim = release_primitive_elem(elem_ty);
        if !value && !prim {
            continue;
        }
        for def in defs {
            if def.return_type != ret || !borrow_summary_def_ok(def) || def.params.iter().any(|p| p.name == "self") {
                continue 'names;
            }
            let Some(leaves) = return_leaves(&def.body) else {
                continue 'names;
            };
            let moved_params = array_literal_param_moves(def, &|i| keeps_entry_copy(def, i));
            let all_owned_literals = leaves.iter().all(|leaf| match &leaf.kind {
                HirExprKind::Array(elems) => {
                    !elems.is_empty()
                        && array_elem(leaf.ty).map(|(e, _)| e) == Some(elem_ty)
                        && (prim || (0..elems.len()).all(|i| array_element_owned(elems, i, elem_ty, fresh_structs, &moved_params)))
                }
                HirExprKind::Local(l) => pushed_leaf_local(def, *l, &leaves, elem_ty, fresh_structs, array_elem, push_chains),
                _ => false,
            });
            if !all_owned_literals {
                continue 'names;
            }
        }
        fresh.insert((*name).to_string(), ret);
    }
    fresh
}

/// The inner value-struct blocks every element of the array literal `elems`
/// holds alone: the intersection over the elements of what each lists. A
/// struct literal lists its inline struct-literal fields; a fresh-struct call
/// lists its callee's summary (`compute_fresh_inner_fields`); any other
/// element (a place snapshot, whose inner blocks are not proven private)
/// lists none, which empties the intersection.
fn array_literal_inner(
    elems: &[HirExpr],
    elem_ty: TypeId,
    fresh: &HashMap<String, TypeId>,
    inner: &HashMap<String, Vec<InnerFree>>,
    value_struct: &dyn Fn(TypeId) -> bool,
) -> Vec<InnerFree> {
    let mut acc: Option<Vec<InnerFree>> = None;
    for el in elems {
        let mine = match &el.kind {
            HirExprKind::StructInit { ty, fields } if *ty == elem_ty && value_struct(elem_ty) => {
                literal_inner_fields(fields, value_struct)
            }
            HirExprKind::Call { .. } => fresh_call_name(el, fresh)
                .and_then(|n| inner.get(n))
                .cloned()
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        acc = Some(match acc {
            None => mine,
            Some(prev) => intersect_inner(&prev, &mine),
        });
    }
    acc.unwrap_or_default()
}

/// Receivers of `l.push(arg)` and whether every pushed value is a block the array
/// alone holds: a struct literal of `elem_ty` or a fresh-struct call. `push`
/// stores its argument as-is, so a place (even one pushed twice) aliases and is
/// never owned. A push whose argument mentions `l` is not recognised.
///
/// Only a push whose value is discarded ([`discarded_pushes`]) is recognised:
/// `l.push(x)` evaluates to `l` itself (lowering returns the receiver), so a
/// push that is returned, bound, stored, passed or a tail value hands the
/// array out and its receiver stays an escaping mention.
///
/// `push_chains`: also accept a discarded chain `l.push(a).push(b)`. Pass
/// `!array_push_returns_header`: under the FAM push ABI only the innermost push
/// result is stored back into `l` (`store_array_push_receiver_back` does not
/// walk a chain), so `l` may name a header the outer push's realloc freed and a
/// chain must stay an escaping mention there.
fn push_receivers(
    body: &[HirStmt],
    void: bool,
    l: usize,
    elem_ty: TypeId,
    fresh_structs: &HashMap<String, TypeId>,
    push_chains: bool,
) -> (HashSet<*const HirExpr>, bool) {
    let discarded = discarded_pushes(body, void);
    let mut receivers = HashSet::new();
    let mut owned = true;
    visit_exprs(body, &mut |e| {
        let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        else {
            return;
        };
        if method != "push" || !discarded.contains(&(e as *const HirExpr)) || args.len() != 1 {
            return;
        }
        // A discarded chain `l.push(a).push(b)`: each inner push evaluates to
        // `l` and is consumed as the next receiver, so only the innermost
        // receiver mentions `l`.
        let mut pushed = vec![&args[0]];
        let mut recv: &HirExpr = receiver;
        while let HirExprKind::MethodCall {
            receiver: inner,
            method: m,
            args: a,
            ..
        } = &recv.kind
        {
            if !push_chains || m != "push" || a.len() != 1 {
                return;
            }
            pushed.push(&a[0]);
            recv = inner;
        }
        if !matches!(recv.kind, HirExprKind::Local(i) if i == l)
            || pushed.iter().any(|a| super::array_move::expr_mentions_local(a, l))
        {
            return;
        }
        receivers.insert(recv as *const HirExpr);
        for a in pushed {
            owned &= a.ty == elem_ty
                && match &a.kind {
                    HirExprKind::StructInit { ty, .. } => *ty == elem_ty,
                    HirExprKind::Call { .. } => fresh_call_name(a, fresh_structs).is_some(),
                    _ => false,
                };
        }
    });
    (receivers, owned)
}

/// The `push` calls of `body` whose value is discarded: an expression
/// statement whose list value (`last_expr_value`) nothing reads, by the same
/// rule as the discarded fresh calls ([`collect_discarded_calls`]). `void`:
/// the function returns nothing, so its body's value is dead at the end.
fn discarded_pushes(body: &[HirStmt], void: bool) -> HashSet<*const HirExpr> {
    let mut stmts = HashSet::new();
    collect_discarded_calls(
        body,
        void,
        &|e| matches!(&e.kind, HirExprKind::MethodCall { method, .. } if method == "push"),
        &mut stmts,
    );
    let mut out = HashSet::new();
    visit_lists(body, &mut |list| {
        for s in list {
            if let HirStmt::Expr(e) = s {
                if stmts.contains(&(s as *const HirStmt as usize)) {
                    out.insert(e as *const HirExpr);
                }
            }
        }
    });
    out
}

/// A result leaf `Local(l)` of `def` is a fresh array built by `push`: `l` is
/// bound once, at the top level, to `[]`; every push is an owned element; every
/// other mention is a read `array_read_exempt` allows or a result leaf.
fn pushed_leaf_local(
    def: &HirFunction,
    l: usize,
    leaves: &[&HirExpr],
    elem_ty: TypeId,
    fresh_structs: &HashMap<String, TypeId>,
    array_elem: ArrayElemInfo<'_>,
    push_chains: bool,
) -> bool {
    let nparams = def.params.len();
    let Some(local) = def.locals.get(l.wrapping_sub(nparams)).filter(|_| l >= nparams) else {
        return false;
    };
    if array_elem(local.ty).map(|x| x.0) != Some(elem_ty) {
        return false;
    }
    let Some(i) = def
        .body
        .iter()
        .position(|s| matches!(s, HirStmt::Let { local_index, .. } if *local_index == l))
    else {
        return false;
    };
    let stmt = &def.body[i];
    let HirStmt::Let { value: Some(v), .. } = stmt else {
        return false;
    };
    if !matches!(&v.kind, HirExprKind::Array(e) if e.is_empty()) {
        return false;
    }
    let (mut exprs, owned) = push_receivers(&def.body, def.return_type == TypeId::VOID, l, elem_ty, fresh_structs, push_chains);
    let prim = release_primitive_elem(elem_ty);
    if !owned && !prim {
        return false;
    }
    exprs.extend(array_read_exempt(&def.body, l, local.ty, prim));
    for leaf in leaves {
        if matches!(leaf.kind, HirExprKind::Local(i) if i == l) {
            exprs.insert(*leaf as *const HirExpr);
        }
    }
    let ex = EscapeExempt {
        exprs,
        let_stmt: Some(stmt as *const HirStmt),
    };
    if local_escapes_except(&def.body, l, &ex) {
        return false;
    }
    let total: usize = def.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
    let later: usize = def.body[i + 1..].iter().map(|s| count_mentions_stmt(s, l)).sum();
    total == later + 1
}

/// The mentions of the array local `l` a release may ignore: `l.len()` and a
/// scalar field read (or write) through an index, `l[i].f.g`, ending in a
/// primitive. Those read the buffer or one element block in place and hand
/// nothing out; any other mention (a bare `l[i]`, another method, a bare `l`)
/// stays an escape for `local_escapes_except`.
fn is_primitive_scalar(ty: TypeId) -> bool {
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
            | TypeId::U64
            | TypeId::F32
            | TypeId::F64
    )
}

fn array_read_exempt(body: &[HirStmt], l: usize, local_ty: TypeId, prim_elems: bool) -> HashSet<*const HirExpr> {
    let mut out = HashSet::new();
    visit_exprs(body, &mut |e| match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if method == "len"
            && args.is_empty()
            && receiver.ty == local_ty
            && matches!(receiver.kind, HirExprKind::Local(i) if i == l) =>
        {
            out.insert(&**receiver as *const HirExpr);
        }
        HirExprKind::FieldAccess { .. } if is_primitive_scalar(e.ty) => {
            let mut base = e;
            while let HirExprKind::FieldAccess { receiver, .. } = &base.kind {
                base = receiver;
            }
            if let HirExprKind::Index { receiver, index } = &base.kind {
                if receiver.ty == local_ty
                    && matches!(receiver.kind, HirExprKind::Local(i) if i == l)
                    && !super::array_move::expr_mentions_local(index, l)
                {
                    out.insert(&**receiver as *const HirExpr);
                }
            }
        }
        // `l[i]` of a primitive element is a value read (or an element store):
        // nothing is handed out.
        HirExprKind::Index { receiver, index }
            if prim_elems
                && is_primitive_scalar(e.ty)
                && receiver.ty == local_ty
                && matches!(receiver.kind, HirExprKind::Local(i) if i == l)
                && !super::array_move::expr_mentions_local(index, l) =>
        {
            out.insert(&**receiver as *const HirExpr);
        }
        _ => {}
    });
    // `for e in l:` where the loop variable only reads scalars through the
    // element (`e.f`, never bare, bound, passed, returned or captured): the
    // element block is borrowed for the iteration and the array is read in
    // place, so the loop hands nothing out.
    visit_lists(body, &mut |list| {
        for stmt in list {
            let HirStmt::For {
                pattern_local: Some(v),
                iterable,
                body: loop_body,
                ..
            } = stmt
            else {
                continue;
            };
            // A primitive element is copied into the loop variable.
            if prim_elems
                && iterable.ty == local_ty
                && matches!(iterable.kind, HirExprKind::Local(i) if i == l)
                && *v != l
            {
                out.insert(iterable as *const HirExpr);
                continue;
            }
            if iterable.ty == local_ty
                && matches!(iterable.kind, HirExprKind::Local(i) if i == l)
                && *v != l
                && mentions_scalar_except(loop_body, *v, &HashSet::new())
                && !local_escapes_except(loop_body, *v, &EscapeExempt::default())
            {
                out.insert(iterable as *const HirExpr);
            }
        }
    });
    out
}

/// `break` / `continue` statements in `stmts` that leave the list they sit
/// in: nested through `if` statements and inline `Block`/`If`/`LetIn` (`match`)
/// expressions, never through a loop or deferred body (a nested loop owns its
/// own `break` / `continue`).
fn collect_loop_exits(stmts: &[HirStmt], out: &mut Vec<usize>) {
    for s in stmts {
        match s {
            HirStmt::Break | HirStmt::Continue => out.push(s as *const HirStmt as usize),
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                collect_loop_exits_expr(condition, out);
                collect_loop_exits(then_block, out);
                if let Some(b) = else_block {
                    collect_loop_exits(b, out);
                }
            }
            HirStmt::For { iterable, .. } => {
                collect_loop_exits_expr(iterable, out);
            }
            HirStmt::While { .. } | HirStmt::Loop { .. } | HirStmt::Defer { .. } => {}
            _ => {
                for e in stmt_direct_exprs(s) {
                    collect_loop_exits_expr(e, out);
                }
            }
        }
    }
}

fn collect_loop_exits_expr(e: &HirExpr, out: &mut Vec<usize>) {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            collect_loop_exits(stmts, out);
        }
        HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. } => {}
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for c in children {
                collect_loop_exits_expr(c, out);
            }
        }
    }
}

/// Functions whose every result is a fresh struct block of the recorded
/// type. `excluded` names functions some other path may dispatch;
/// `value_struct(ty)` is the site-J copy gate; `param_copied(def, i)` is the
/// site-J keep-the-entry-copy predicate.
pub(crate) fn compute_fresh_struct_returns(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    value_struct: &dyn Fn(TypeId) -> bool,
    param_copied: &dyn Fn(&HirFunction, usize) -> bool,
) -> HashMap<String, TypeId> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        if !value_struct(ret) {
            continue;
        }
        for def in defs {
            if def.return_type != ret
                || !borrow_summary_def_ok(def)
                || def.params.iter().any(|p| p.name == "self")
                || !def_returns_fresh(def, ret, param_copied)
            {
                continue 'names;
            }
        }
        fresh.insert((*name).to_string(), ret);
    }
    fresh
}

fn def_returns_fresh(def: &HirFunction, ret: TypeId, param_copied: &dyn Fn(&HirFunction, usize) -> bool) -> bool {
    let Some(leaves) = return_leaves(&def.body) else {
        return false;
    };
    let leaf_ptrs: HashSet<*const HirExpr> = leaves.iter().map(|l| *l as *const HirExpr).collect();
    leaves
        .iter()
        .all(|leaf| fresh_struct_leaf(def, leaf, ret, param_copied, &leaf_ptrs))
}

/// `leaf` evaluates to a struct block of type `ret` that nobody else holds:
/// a struct literal, a local bound once to one, or a parameter that receives
/// the site-J entry copy. `leaf_ptrs` are the result expressions of `def`
/// (the mentions that hand the block out).
fn fresh_struct_leaf(
    def: &HirFunction,
    leaf: &HirExpr,
    ret: TypeId,
    param_copied: &dyn Fn(&HirFunction, usize) -> bool,
    leaf_ptrs: &HashSet<*const HirExpr>,
) -> bool {
    let nparams = def.params.len();
    let local_ty = |idx: usize| {
        if idx < nparams {
            def.params.get(idx).map(|p| p.ty)
        } else {
            def.locals.get(idx - nparams).map(|l| l.ty)
        }
    };
    match &leaf.kind {
        HirExprKind::StructInit { ty, .. } => *ty == ret,
        HirExprKind::Local(idx) if local_ty(*idx) == Some(ret) => {
            let idx = *idx;
            let let_stmt = if idx < nparams {
                if !param_copied(def, idx) {
                    return false;
                }
                None
            } else {
                let Some(stmt) = find_let(&def.body, idx) else {
                    return false;
                };
                match stmt {
                    HirStmt::Let { value: Some(v), .. } if matches!(v.kind, HirExprKind::StructInit { ty, .. } if ty == ret) =>
                        {}
                    _ => return false,
                }
                Some(stmt as *const HirStmt)
            };
            let ex = EscapeExempt {
                exprs: leaf_ptrs.clone(),
                let_stmt,
            };
            !local_escapes_except(&def.body, idx, &ex)
        }
        _ => false,
    }
}

/// How a `Result`/`Option` return type wraps its value: the payload struct
/// type of `Ok`/`Some`, and whether it is an `Option`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct WrappedStruct {
    pub payload: TypeId,
    pub is_option: bool,
    /// A `Result` whose declared `Err` payload is not a [`scalar_payload`]
    /// (text, a struct, `u64`, ...), so an `Err` payload word may be a heap
    /// handle. The caller then frees the payload only inside a
    /// `rt_enum_check_variant(.., Ok)` branch (`emit_wrapped_release`), and
    /// the callee summary admits any `Err(x)` leaf: its payload is never
    /// read, freed or interpreted as the `Ok` struct.
    pub err_gated: bool,
}

/// A builtin wrapper constructor leaf: `Ok(x)`, `Some(x)`, `Err(x)` (bare or
/// qualified `Option.Some` / `Result.Ok` / `Result.Err`).
pub(super) fn wrapper_ctor(e: &HirExpr) -> Option<(&'static str, &[HirExpr])> {
    let HirExprKind::Call { func, args } = &e.kind else {
        return None;
    };
    let HirExprKind::Global(name) = &func.kind else {
        return None;
    };
    let ctor = match name.as_str() {
        "Some" => "Some",
        "Ok" => "Ok",
        "Err" => "Err",
        _ => match MirLowerer::split_enum_qualified_name(name) {
            Some(("Option", "Some" | "some")) => "Some",
            Some(("Result", "Ok")) => "Ok",
            Some(("Result", "Err")) => "Err",
            _ => return None,
        },
    };
    Some((ctor, args.as_slice()))
}

pub(super) fn is_direct_scalar_some(e: &HirExpr) -> bool {
    let HirExprKind::Call { func, args } = &e.kind else {
        return false;
    };
    let HirExprKind::Global(name) = &func.kind else {
        return false;
    };
    (name == "Some" || matches!(MirLowerer::split_enum_qualified_name(name), Some(("Option", "Some" | "some"))))
        && matches!(args.as_slice(), [arg] if is_direct_scalar_option_payload(arg.ty))
}

pub(super) fn is_direct_scalar_none(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Nil => true,
        HirExprKind::Global(name) => {
            name == "None"
                || matches!(
                    MirLowerer::split_enum_qualified_name(name),
                    Some(("Option", "None" | "none"))
                )
        }
        HirExprKind::Call { func, args } if args.is_empty() => {
            matches!(&func.kind, HirExprKind::Global(name)
                if name == "None"
                    || matches!(
                        MirLowerer::split_enum_qualified_name(name),
                        Some(("Option", "None" | "none"))
                    ))
        }
        _ => false,
    }
}

pub(super) fn is_direct_float_some(e: &HirExpr) -> bool {
    let HirExprKind::Call { func, args } = &e.kind else {
        return false;
    };
    let HirExprKind::Global(name) = &func.kind else {
        return false;
    };
    (name == "Some" || matches!(MirLowerer::split_enum_qualified_name(name), Some(("Option", "Some" | "some"))))
        && matches!(args.as_slice(), [arg] if matches!(arg.ty, TypeId::F32 | TypeId::F64))
}

/// Functions returning `f64?` / `f32?` / `Option<f64>` / `Option<f32>` whose
/// every return leaf allocates a fresh optional box (or `None`/`nil`) that no
/// other holder retains, so `float_option_inline` can release the returned box
/// immediately after unpacking `(tag, bits)`.
pub(crate) fn compute_fresh_float_option_returns(
    functions: &[HirFunction],
    registry: &crate::hir::TypeRegistry,
    excluded: &dyn Fn(&str) -> bool,
) -> HashSet<String> {
    fn is_fresh_leaf(
        e: &HirExpr,
        def: &HirFunction,
        leaves: &[&HirExpr],
        registry: &crate::hir::TypeRegistry,
        fresh: &HashSet<String>,
        visited_locals: &mut HashSet<usize>,
    ) -> bool {
        if is_direct_float_some(e) || is_direct_scalar_none(e) || is_match_exhausted_panic(e) {
            return true;
        }
        match &e.kind {
            HirExprKind::Cast { expr, target } => {
                crate::mir::float_option_inline::is_float_option_type(registry, *target)
                    && is_fresh_leaf(expr, def, leaves, registry, fresh, visited_locals)
            }
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                is_fresh_leaf(then_branch, def, leaves, registry, fresh, visited_locals)
                    && is_fresh_leaf(else_branch, def, leaves, registry, fresh, visited_locals)
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
                Some(HirStmt::Expr(tail)) => is_fresh_leaf(tail, def, leaves, registry, fresh, visited_locals),
                _ => false,
            },
            HirExprKind::LetIn { body, .. } => is_fresh_leaf(body, def, leaves, registry, fresh, visited_locals),
            HirExprKind::Call { func, .. } => {
                if let HirExprKind::Global(name) = &func.kind {
                    if fresh.contains(name.as_str())
                        && crate::mir::float_option_inline::is_float_option_type(registry, e.ty)
                    {
                        return true;
                    }
                }
                matches!(e.ty, TypeId::F32 | TypeId::F64)
            }
            // `lower_method_call_expr` builds a new Option around the element.
            HirExprKind::MethodCall { receiver, method, args, .. }
                if args.is_empty()
                    && matches!(method.as_str(), "first" | "last" | "pop")
                    && crate::mir::float_option_inline::is_float_option_type(registry, e.ty) =>
            {
                matches!(
                    registry.get(receiver.ty),
                    Some(HirType::Array { element: TypeId::F32 | TypeId::F64, .. })
                )
            }
            HirExprKind::Local(idx) if *idx >= def.params.len() => {
                if !visited_locals.insert(*idx) {
                    return false;
                }
                let mut writes = 0usize;
                let mut all_ok = true;
                visit_lists(&def.body, &mut |list| {
                    for stmt in list {
                        match stmt {
                            HirStmt::Let {
                                local_index,
                                value,
                                ..
                            } if *local_index == *idx => {
                                writes += 1;
                                if let Some(v) = value {
                                    all_ok &= is_fresh_leaf(v, def, leaves, registry, fresh, visited_locals);
                                } else {
                                    all_ok = false;
                                }
                            }
                            HirStmt::Assign { target, value }
                                if matches!(target.kind, HirExprKind::Local(l) if l == *idx) =>
                            {
                                writes += 1;
                                all_ok &= is_fresh_leaf(value, def, leaves, registry, fresh, visited_locals);
                            }
                            _ => {}
                        }
                    }
                });
                let total_mentions: usize = def.body.iter().map(|s| count_mentions_stmt(s, *idx)).sum();
                let leaf_mentions = leaves
                    .iter()
                    .filter(|leaf| matches!(leaf.kind, HirExprKind::Local(l) if l == *idx))
                    .count();
                visited_locals.remove(idx);
                writes > 0 && all_ok && total_mentions == writes + leaf_mentions
            }
            _ => matches!(e.ty, TypeId::F32 | TypeId::F64),
        }
    }

    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut candidates: Vec<&str> = Vec::new();
    for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        if !crate::mir::float_option_inline::is_float_option_type(registry, ret) {
            continue;
        }
        if defs.iter().all(|d| {
            d.return_type == ret
                && !d.params.iter().any(|p| p.name == "self")
                && !d.has_suspension
                && !has_defer(&d.body)
                && borrow_summary_def_ok_with(d, &|a| a == "representation_boundary")
        }) {
            candidates.push(*name);
        }
    }
    let mut fresh = HashSet::new();
    loop {
        let mut changed = false;
        for &name in &candidates {
            if fresh.contains(name) {
                continue;
            }
            let defs = &by_name[name];
            let ok = defs.iter().all(|def| {
                super::array_move::return_leaves_with_tail_if(&def.body).is_some_and(|leaves| {
                    !leaves.is_empty()
                        && leaves.iter().all(|leaf| {
                            let mut visited = HashSet::new();
                            is_fresh_leaf(leaf, def, &leaves, registry, &fresh, &mut visited)
                        })
                })
            });
            if ok {
                fresh.insert(name.to_string());
                changed = true;
            }
        }
        if !changed {
            return fresh;
        }
    }
}

/// Functions returning a typed scalar `Option<T>` / `T?` (`i64?`, `u64?`,
/// `bool?`, narrow integers, etc.) whose every return leaf allocates a fresh
/// `Some(scalar)` box (or returns `None`/`nil`, or forwards another fresh
/// scalar-option callee, or returns an unescaped private local bound solely to
/// such leaves). Callers can release the returned box via
/// `rt_option_release_local` once the local is proven private.
pub(crate) fn compute_fresh_scalar_option_returns(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    scalar_option_inner: &dyn Fn(TypeId) -> Option<TypeId>,
) -> HashMap<String, TypeId> {
    fn is_fresh_leaf(
        e: &HirExpr,
        def: &HirFunction,
        ret: TypeId,
        leaves: &[&HirExpr],
        fresh: &HashMap<String, TypeId>,
        scalar_option_inner: &dyn Fn(TypeId) -> Option<TypeId>,
        visited_locals: &mut HashSet<usize>,
    ) -> bool {
        if is_direct_scalar_some(e) || is_direct_scalar_none(e) || is_match_exhausted_panic(e) {
            return true;
        }
        match &e.kind {
            HirExprKind::Cast { expr, target } => {
                (*target == ret || scalar_option_inner(*target).is_some())
                    && is_fresh_leaf(expr, def, ret, leaves, fresh, scalar_option_inner, visited_locals)
            }
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                is_fresh_leaf(then_branch, def, ret, leaves, fresh, scalar_option_inner, visited_locals)
                    && is_fresh_leaf(else_branch, def, ret, leaves, fresh, scalar_option_inner, visited_locals)
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
                Some(HirStmt::Expr(tail)) => {
                    is_fresh_leaf(tail, def, ret, leaves, fresh, scalar_option_inner, visited_locals)
                }
                _ => false,
            },
            HirExprKind::LetIn { body, .. } => {
                is_fresh_leaf(body, def, ret, leaves, fresh, scalar_option_inner, visited_locals)
            }
            HirExprKind::Call { func, .. } => {
                matches!(&func.kind, HirExprKind::Global(name) if fresh.get(name.as_str()) == Some(&e.ty))
            }
            HirExprKind::Local(idx) if *idx >= def.params.len() => {
                if !visited_locals.insert(*idx) {
                    return false;
                }
                let mut writes = 0usize;
                let mut all_ok = true;
                visit_lists(&def.body, &mut |list| {
                    for stmt in list {
                        match stmt {
                            HirStmt::Let {
                                local_index,
                                value,
                                ..
                            } if *local_index == *idx => {
                                writes += 1;
                                if let Some(v) = value {
                                    all_ok &=
                                        is_fresh_leaf(v, def, ret, leaves, fresh, scalar_option_inner, visited_locals);
                                } else {
                                    all_ok = false;
                                }
                            }
                            HirStmt::Assign { target, value }
                                if matches!(target.kind, HirExprKind::Local(l) if l == *idx) =>
                            {
                                writes += 1;
                                all_ok &= is_fresh_leaf(
                                    value,
                                    def,
                                    ret,
                                    leaves,
                                    fresh,
                                    scalar_option_inner,
                                    visited_locals,
                                );
                            }
                            _ => {}
                        }
                    }
                });
                let total_mentions: usize = def.body.iter().map(|s| count_mentions_stmt(s, *idx)).sum();
                let leaf_mentions = leaves
                    .iter()
                    .filter(|leaf| matches!(leaf.kind, HirExprKind::Local(l) if l == *idx))
                    .count();
                visited_locals.remove(idx);
                writes > 0 && all_ok && total_mentions == writes + leaf_mentions
            }
            _ => false,
        }
    }

    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut candidates: Vec<(&str, TypeId)> = Vec::new();
    for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        if scalar_option_inner(ret).is_none() {
            continue;
        }
        if defs.iter().all(|d| {
            d.return_type == ret
                && !d.params.iter().any(|p| p.name == "self")
                && !d.has_suspension
                && !has_defer(&d.body)
                && borrow_summary_def_ok_with(d, &|a| a == "representation_boundary")
        }) {
            candidates.push((*name, ret));
        }
    }
    let mut fresh = HashMap::new();
    loop {
        let mut changed = false;
        for &(name, ret) in &candidates {
            if fresh.contains_key(name) {
                continue;
            }
            let defs = &by_name[name];
            let ok = defs.iter().all(|def| {
                super::array_move::return_leaves_with_tail_if(&def.body).is_some_and(|leaves| {
                    !leaves.is_empty()
                        && leaves.iter().all(|leaf| {
                            let mut visited = HashSet::new();
                            is_fresh_leaf(leaf, def, ret, &leaves, &fresh, scalar_option_inner, &mut visited)
                        })
                })
            });
            if ok {
                fresh.insert(name.to_string(), ret);
                changed = true;
            }
        }
        if !changed {
            return fresh;
        }
    }
}

/// Payload types whose boxed form is never a heap handle (`BoxInt` shifts,
/// `bool` is a special), so a heap-tag check on the payload word can only
/// match an `Ok`/`Some` struct block.
pub(super) fn scalar_payload(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::BOOL | TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32
    )
}

pub(super) fn is_direct_scalar_option_payload(ty: TypeId) -> bool {
    scalar_payload(ty) || ty == TypeId::U64
}

/// Functions whose every result is a freshly built `Result`/`Option` whose
/// `Ok`/`Some` payload is a fresh struct block (same leaf rule as
/// [`compute_fresh_struct_returns`]) and whose `Err` payload is a scalar
/// (`None` carries nil), or anything at all when the wrapper type is
/// `err_gated` (the caller's payload free is then behind a variant test and
/// never touches an `Err` payload, which is left to its other holders). The
/// wrapper BOX may still be shared -- `rt_enum_new`
/// interns boxes by payload and keeps unit-payload singletons -- so the
/// caller frees it only through the fail-closed `rt_enum_release_fresh`.
/// `wrapped(ty)` names the builtin wrapper types with a value-struct payload.
pub(crate) fn compute_fresh_wrapped_returns(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    wrapped: &dyn Fn(TypeId) -> Option<WrappedStruct>,
    param_copied: &dyn Fn(&HirFunction, usize) -> bool,
) -> HashMap<String, TypeId> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        let Some(shape) = wrapped(ret) else {
            continue;
        };
        for def in defs {
            // `@representation_boundary` is a review directive; it never
            // wraps or defers the call.
            if def.return_type != ret
                || !borrow_summary_def_ok_with(def, &|a| a == "representation_boundary")
                || def.params.iter().any(|p| p.name == "self")
                || !def_returns_fresh_wrapped(def, shape, param_copied)
            {
                continue 'names;
            }
        }
        fresh.insert((*name).to_string(), ret);
    }
    fresh
}

fn def_returns_fresh_wrapped(
    def: &HirFunction,
    shape: WrappedStruct,
    param_copied: &dyn Fn(&HirFunction, usize) -> bool,
) -> bool {
    let Some(leaves) = return_leaves(&def.body) else {
        return false;
    };
    let mut payloads = Vec::new();
    for leaf in &leaves {
        match wrapper_ctor(leaf) {
            Some(("Ok", [x])) if !shape.is_option => payloads.push(x),
            Some(("Some", [x])) if shape.is_option => payloads.push(x),
            Some(("Err", [x])) if !shape.is_option && (shape.err_gated || scalar_payload(x.ty)) => {}
            None if shape.is_option && is_direct_scalar_none(leaf) => {}
            _ => return false,
        }
    }
    let payload_ptrs: HashSet<*const HirExpr> = payloads.iter().map(|p| *p as *const HirExpr).collect();
    payloads
        .iter()
        .all(|p| fresh_struct_leaf(def, p, shape.payload, param_copied, &payload_ptrs))
}

/// Functions returning `Option<[S]>` / `Result<[S], E>` whose every result
/// leaf is `Some(x)` / `nil` or `Ok(x)` / `Err(..)` (same `Err` rule as
/// [`compute_fresh_wrapped_returns`]) where every payload `x` is a non-empty
/// array literal of exactly the payload element type, of primitives or of
/// elements the array alone holds (the [`compute_fresh_array_returns`] literal
/// leaf rule). `wrapped(ty)` names the wrapper and its payload ARRAY type.
/// The caller frees the payload only inside a variant-test branch
/// (`emit_wrapped_array_release`), so a `None`/`Err` payload is never read.
pub(crate) fn compute_fresh_wrapped_array_returns(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    wrapped: &dyn Fn(TypeId) -> Option<WrappedStruct>,
    array_elem: ArrayElemInfo<'_>,
    fresh_structs: &HashMap<String, TypeId>,
) -> HashMap<String, TypeId> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut fresh = HashMap::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        let Some(shape) = wrapped(ret) else {
            continue;
        };
        let Some((elem_ty, value)) = array_elem(shape.payload) else {
            continue;
        };
        let prim = release_primitive_elem(elem_ty);
        if !value && !prim {
            continue;
        }
        for def in defs {
            if def.return_type != ret
                || !borrow_summary_def_ok_with(def, &|a| a == "representation_boundary")
                || def.params.iter().any(|p| p.name == "self")
            {
                continue 'names;
            }
            let Some(leaves) = return_leaves(&def.body) else {
                continue 'names;
            };
            for leaf in &leaves {
                let payload = match wrapper_ctor(leaf) {
                    Some(("Ok", [x])) if !shape.is_option => x,
                    Some(("Some", [x])) if shape.is_option => x,
                    Some(("Err", [x])) if !shape.is_option && (shape.err_gated || scalar_payload(x.ty)) => continue,
                    None if shape.is_option && is_direct_scalar_none(leaf) => continue,
                    _ => continue 'names,
                };
                let HirExprKind::Array(elems) = &payload.kind else {
                    continue 'names;
                };
                let owned = !elems.is_empty()
                    && array_elem(payload.ty).map(|(e, _)| e) == Some(elem_ty)
                    && (prim
                        || (0..elems.len())
                            .all(|i| array_element_owned(elems, i, elem_ty, fresh_structs, &HashSet::new())));
                if !owned {
                    continue 'names;
                }
            }
        }
        fresh.insert((*name).to_string(), ret);
    }
    fresh
}

/// The mentions of the wrapped-array local `l` that are the argument of a
/// builtin variant test (`is_some` / `is_none` / `is_ok` / `is_err`): they
/// read the box, never the payload. Everything else (`unwrap`, a pattern bind, `?`, a
/// bare mention) stays an escape for `local_escapes_except`.
fn variant_test_exempt(body: &[HirStmt], l: usize) -> HashSet<*const HirExpr> {
    fn walk(e: &HirExpr, l: usize, out: &mut HashSet<*const HirExpr>) {
        match &e.kind {
            HirExprKind::BuiltinCall { name, args }
                if VARIANT_TESTS.contains(&name.as_str())
                    && matches!(args.first().map(|a| &a.kind), Some(HirExprKind::Local(i)) if *i == l) =>
            {
                out.insert(&args[0] as *const HirExpr);
            }
            // On a `[S]?` receiver `r.is_some()` / `r.is_none()` stay a
            // `MethodCall` in HIR; lowering turns them into `rt_is_some` /
            // `rt_is_none` (never a user fn of that name), which read the box
            // only (a module defining a body for one of those runtime names
            // never reaches here: `defines_variant_test_body`). `is_ok` / `is_err` there would bind a user fn that may
            // retain the box, so they stay escapes (a named `Result` reaches
            // the `BuiltinCall` arm above).
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty()
                && matches!(method.as_str(), "is_some" | "is_none")
                && matches!(receiver.kind, HirExprKind::Local(i) if i == l) =>
            {
                out.insert(&**receiver as *const HirExpr);
            }
            // A deferred body may outlive the frame: its mentions stay escapes.
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => return,
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            walk(c, l, out);
        }
    }
    let mut out = HashSet::new();
    visit_lists(body, &mut |list| {
        for stmt in list {
            for e in stmt_direct_exprs(stmt) {
                walk(e, l, &mut out);
            }
        }
    });
    out
}

/// By-value struct parameters whose incoming block the callee provably never
/// keeps: `name -> [Some(param type) | None]` per parameter position.
///
/// A fresh struct passed to such a parameter (`f(g(x))`) is dead once `f`
/// returns, so the caller may free it. Position `i` of `name` is admitted
/// only when, for EVERY co-compiled definition of `name`:
///
/// * the definition is a plain summarizable free function (the
///   [`compute_fresh_struct_returns`] gate: no generics, `self`, attributes,
///   suspension; `excluded` names are out), and all definitions agree on the
///   parameter count and on this parameter's type;
/// * the parameter is a value struct (`value_struct`, the site-J copy gate)
///   and keeps its site-J entry copy (`param_copied`): the callee replaces
///   the incoming handle with a private deep copy before any body code runs,
///   so the body never sees the caller's block;
/// * every mention of the parameter is the root of a field chain, a result
///   leaf, or a bare argument to a direct call whose own parameter keeps its
///   entry copy. This is narrower than the entry-copy argument needs (a
///   stored or captured parameter is still the copy); it keeps the admitted
///   callees to the shapes the proof was measured on.
pub(crate) fn compute_entry_copy_params(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    value_struct: &dyn Fn(TypeId) -> bool,
    param_copied: &dyn Fn(&HirFunction, usize) -> bool,
) -> HashMap<String, Vec<Option<TypeId>>> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    // Phase 1: parameters that keep their entry copy in every definition.
    let mut kept: HashMap<&str, Vec<Option<TypeId>>> = HashMap::new();
    for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let nparams = defs[0].params.len();
        if defs
            .iter()
            .any(|d| d.params.len() != nparams || !borrow_summary_def_ok(d) || d.params.iter().any(|p| p.name == "self"))
        {
            continue;
        }
        let flags: Vec<Option<TypeId>> = (0..nparams)
            .map(|i| {
                let ty = defs[0].params[i].ty;
                (value_struct(ty) && defs.iter().all(|d| d.params[i].ty == ty && param_copied(d, i))).then_some(ty)
            })
            .collect();
        if flags.iter().any(Option::is_some) {
            kept.insert(name, flags);
        }
    }
    // Phase 2: drop a parameter some definition mentions in any other way.
    let mut out = HashMap::new();
    for (name, flags) in &kept {
        let defs = &by_name[name];
        let flags: Vec<Option<TypeId>> = flags
            .iter()
            .enumerate()
            .map(|(i, ty)| ty.filter(|_| defs.iter().all(|d| param_mentions_private(d, i, &kept))))
            .collect();
        if flags.iter().any(Option::is_some) {
            out.insert((*name).to_string(), flags);
        }
    }
    out
}

/// Every mention of parameter `i` of `def` is a field chain, a result leaf,
/// or a bare argument at a position where the (direct) callee keeps its own
/// entry copy (`kept`).
fn param_mentions_private(def: &HirFunction, i: usize, kept: &HashMap<&str, Vec<Option<TypeId>>>) -> bool {
    let mut exempt: HashSet<*const HirExpr> = HashSet::new();
    if let Some(leaves) = return_leaves(&def.body) {
        exempt.extend(
            leaves
                .into_iter()
                .filter(|l| matches!(l.kind, HirExprKind::Local(idx) if idx == i))
                .map(|l| l as *const HirExpr),
        );
    }
    visit_exprs(&def.body, &mut |e| {
        let HirExprKind::Call { func, args } = &e.kind else {
            return;
        };
        let HirExprKind::Global(callee) = &func.kind else {
            return;
        };
        let Some(flags) = kept.get(callee.as_str()).filter(|f| f.len() == args.len()) else {
            return;
        };
        for (pos, a) in args.iter().enumerate() {
            if matches!(a.kind, HirExprKind::Local(idx) if idx == i) && flags[pos] == Some(a.ty) {
                exempt.insert(a as *const HirExpr);
            }
        }
    });
    // A binding `val x = m` / `var x = m` of the bare parameter to a local of
    // the parameter's own type copies the block (site G) and `x` is not the
    // parameter: the incoming block is still never kept, the entry copy `m`
    // is only ever read through the binding.
    let ty = def.params[i].ty;
    visit_lists(&def.body, &mut |list| {
        for s in list {
            if let HirStmt::Let {
                local_index,
                ty: let_ty,
                value: Some(v),
            } = s
            {
                if *local_index != i
                    && *let_ty == ty
                    && v.ty == ty
                    && matches!(v.kind, HirExprKind::Local(idx) if idx == i)
                {
                    exempt.insert(v as *const HirExpr);
                }
            }
        }
    });
    !local_escapes_except(
        &def.body,
        i,
        &EscapeExempt {
            exprs: exempt,
            let_stmt: None,
        },
    )
}

/// How the site-J entry copy of by-value struct parameter `i` of `def` may be
/// released when `def` returns ([`param_copy_exit_plan`]).
#[derive(Debug, Default)]
pub(super) struct ParamCopyExitPlan {
    /// Direct calls (by `Call` expression address) that take the bare
    /// parameter at `(callee, position)`, a position whose parameter the
    /// callee copies on entry and never keeps ([`compute_entry_copy_params`]).
    /// Lowering must confirm each one as a plain call to that callee.
    pub lends: Vec<(usize, String, usize)>,
    /// `val x = m` / `var x = m` statements (by `HirStmt` address) whose bare
    /// initializer is the parameter and whose local has the parameter's own
    /// type: the binding deep-copies (site G), so the entry copy is dead after
    /// it. Lowering must confirm each emitted a copy.
    pub binds: Vec<usize>,
    /// Every other mention is a field chain ending in a primitive scalar, so
    /// no inner value-struct block of the copy is handed out or replaced.
    pub scalar_only: bool,
}

/// The entry copy of parameter `i` is a fresh block only `def`'s frame
/// holds (`copy_param_if_value_type`). It never leaves the frame, and is
/// dead at every `return`, when every mention of the parameter is
///
/// * the root of a field chain (reads and field stores go INTO the block;
///   `array_move::local_escapes_except`), or
/// * a bare argument of a direct call at a position listed in `entry_copy`:
///   that callee replaces the incoming handle with its own deep copy before
///   its body runs and never keeps the incoming block, so the block is ours
///   alone again once the call returns.
///
/// A returned, bound, stored, reassigned or captured parameter, a method
/// receiver, an argument to any other parameter (`mut`, read-only leaf,
/// storing, generic, indirect) is an escape: `None`. A result leaf is NOT
/// exempt here (unlike [`param_mentions_private`]): returning the parameter
/// hands the copy itself to the caller.
pub(super) fn param_copy_exit_plan(
    def: &HirFunction,
    i: usize,
    entry_copy: &HashMap<String, Vec<Option<TypeId>>>,
    readonly_borrow: &HashMap<String, Vec<Option<TypeId>>>,
    closure_args: &HashSet<usize>,
    value_struct: &dyn Fn(TypeId) -> bool,
) -> Option<ParamCopyExitPlan> {
    let ty = def.params.get(i)?.ty;
    let mut exempt: HashSet<*const HirExpr> = HashSet::new();
    let mut lends = Vec::new();
    visit_exprs(&def.body, &mut |e| {
        let HirExprKind::Call { func, args } = &e.kind else {
            return;
        };
        let HirExprKind::Global(callee) = &func.kind else {
            return;
        };
        let Some(flags) = entry_copy
            .get(callee.as_str())
            .or_else(|| readonly_borrow.get(callee.as_str()))
            .filter(|f| f.len() == args.len())
        else {
            return;
        };
        for (pos, a) in args.iter().enumerate() {
            if matches!(a.kind, HirExprKind::Local(idx) if idx == i) && a.ty == ty && flags[pos] == Some(ty) {
                exempt.insert(a as *const HirExpr);
                lends.push((e as *const HirExpr as usize, callee.clone(), pos));
            }
        }
    });
    // A binding `val x = m` of the bare parameter, or a mutated field-chain
    // binding `var q = h.p; q.x = 7` of a nested value-struct field, deep-copies
    // it (site G): `x`/`q` is a private block, so the read hands nothing out
    // (lowering confirms `AggregateCopy` was emitted via `param_copy_binds`).
    let mut binds = Vec::new();
    visit_lists(&def.body, &mut |list| {
        for (stmt_i, s) in list.iter().enumerate() {
            if let HirStmt::Let {
                local_index,
                ty: let_ty,
                value: Some(v),
            } = s
            {
                let bare_param_bind = *local_index != i
                    && *let_ty == ty
                    && v.ty == ty
                    && matches!(v.kind, HirExprKind::Local(idx) if idx == i);
                let changed_field_bind = *local_index != i
                    && *let_ty == v.ty
                    && value_struct(v.ty)
                    && matches!(v.kind, HirExprKind::FieldAccess { .. })
                    && field_chain_root_local(v) == Some(i)
                    && super::array_move::stmts_assign_local(&list[stmt_i + 1..], *local_index);
                if bare_param_bind || changed_field_bind {
                    exempt.insert(v as *const HirExpr);
                    binds.push(s as *const HirStmt as usize);
                }
            }
        }
    });
    // A bare argument of a closure call that never keeps it
    // (`StructReturnReleases::closure_arg_exempt`).
    let mut closure_lend = false;
    visit_exprs(&def.body, &mut |e| {
        if matches!(e.kind, HirExprKind::Local(idx) if idx == i) && closure_args.contains(&(e as *const HirExpr as usize)) {
            exempt.insert(e as *const HirExpr);
            closure_lend = true;
        }
    });
    let escapes = local_escapes_except(
        &def.body,
        i,
        &EscapeExempt {
            exprs: exempt.clone(),
            let_stmt: None,
        },
    );
    if escapes {
        return None;
    }
    // The newer shapes (a lend, a bind, a closure argument, an inner free)
    // stay off where a deferred or suspended body, or a transient scope ended
    // in this body, could still own or read the copy after the exit free.
    let plain_frame = !def.has_suspension && !has_defer(&def.body) && !has_transient_scope_control(&def.body);
    if (!lends.is_empty() || !binds.is_empty() || closure_lend) && !plain_frame {
        return None;
    }
    Some(ParamCopyExitPlan {
        lends,
        binds,
        scalar_only: plain_frame && mentions_scalar_except(&def.body, i, &exempt),
    })
}

/// Call `f` on every expression of `stmts` that runs in the function's own
/// frame: the same traversal as [`visit_lists`], so lambda, generator, future
/// and actor bodies are not entered.
pub(super) fn visit_exprs<'a>(stmts: &'a [HirStmt], f: &mut dyn FnMut(&'a HirExpr)) {
    fn walk<'a>(e: &'a HirExpr, f: &mut dyn FnMut(&'a HirExpr)) {
        f(e);
        match &e.kind {
            // Their statement lists are reached through `visit_lists`.
            HirExprKind::Block(_)
            | HirExprKind::UnsafeBlock { .. }
            | HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => {}
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    walk(c, f);
                }
            }
        }
    }
    visit_lists(stmts, &mut |list| {
        for stmt in list {
            for e in stmt_direct_exprs(stmt) {
                walk(e, f);
            }
        }
    });
}

/// The first `Let` of `idx`, searching nested lists and block expressions
/// (not deferred bodies such as lambdas).
pub(super) fn find_let(stmts: &[HirStmt], idx: usize) -> Option<&HirStmt> {
    let mut found = None;
    visit_lists(stmts, &mut |list| {
        if found.is_none() {
            found = list
                .iter()
                .find(|s| matches!(s, HirStmt::Let { local_index, .. } if *local_index == idx));
        }
    });
    found
}

/// The value `idx` is bound to by its `Let` or `LetIn` (the hidden subject of a
/// `match` used as a value).
pub(super) fn find_bound_value(stmts: &[HirStmt], idx: usize) -> Option<&HirExpr> {
    if let Some(HirStmt::Let { value: Some(value), .. }) = find_let(stmts, idx) {
        return Some(value);
    }
    let mut found = None;
    visit_exprs(stmts, &mut |e| {
        if let HirExprKind::LetIn { local_idx, value, .. } = &e.kind {
            if *local_idx == idx {
                found = Some(&**value);
            }
        }
    });
    found
}

/// Call `f` on `stmts` and on every statement list nested in it, through
/// statement children and block expressions. Lambda, generator, future and
/// actor bodies are not entered.
pub(super) fn visit_lists<'a>(stmts: &'a [HirStmt], f: &mut dyn FnMut(&'a [HirStmt])) {
    f(stmts);
    for stmt in stmts {
        for list in child_stmt_lists(stmt) {
            visit_lists(list, f);
        }
        for e in stmt_direct_exprs(stmt) {
            visit_expr_lists(e, f);
        }
    }
}

fn visit_expr_lists<'a>(e: &'a HirExpr, f: &mut dyn FnMut(&'a [HirStmt])) {
    match &e.kind {
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => visit_lists(stmts, f),
        HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. } => {}
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for c in children {
                visit_expr_lists(c, f);
            }
        }
    }
}

/// `return` statements in `stmts` and below (same traversal as
/// [`visit_lists`]).
fn collect_returns(stmts: &[HirStmt], out: &mut Vec<usize>) {
    visit_lists(stmts, &mut |list| {
        for s in list {
            if matches!(s, HirStmt::Return(_)) {
                out.push(s as *const HirStmt as usize);
            }
        }
    });
}

pub(super) fn has_defer(stmts: &[HirStmt]) -> bool {
    let mut found = false;
    visit_lists(stmts, &mut |list| {
        found |= list.iter().any(|s| matches!(s, HirStmt::Defer { .. }));
    });
    found
}

/// True when `name` names a transient-scope or session-heap lifecycle call
/// whose reclamation batch-frees allocations made inside the scope/session via
/// `spl_free_batch_v1`. Emitting a deferred `rt_free(local)` at list/function
/// exit after such a call double-frees the already-reclaimed struct block.
pub(super) fn is_transient_scope_call(name: &str) -> bool {
    name.contains("transient_scope_")
        || name.contains("transient_array_scope_")
        || name.contains("transient_raw_scope_")
        || name.contains("transient_session_")
        || name.contains("session_heap_")
        || name.contains("parse_closure_stage_end")
        || name.contains("parse_closure_session_end")
}

pub(super) fn expr_has_transient_scope_call(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Call { func, .. } => {
            if let HirExprKind::Global(name) = &func.kind {
                if is_transient_scope_call(name) {
                    return true;
                }
            }
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            return has_transient_scope_control(stmts);
        }
        _ => {}
    }
    let mut children = Vec::new();
    expr_children(e, &mut children);
    children.into_iter().any(expr_has_transient_scope_call)
}

pub(super) fn has_transient_scope_control(stmts: &[HirStmt]) -> bool {
    let mut found = false;
    visit_lists(stmts, &mut |list| {
        if found {
            return;
        }
        for stmt in list {
            if stmt_direct_exprs(stmt).into_iter().any(expr_has_transient_scope_call) {
                found = true;
                return;
            }
        }
    });
    found
}

/// (a) call statements whose value nothing reads. Lowering tracks a list's
/// value in `last_expr_value`, lexically: an expression statement sets it, an
/// `if` statement passes its arms' value (or the value before it) on, and a
/// loop passes its body's value on. The value is read as the implicit
/// return of a non-void function, a block expression's value, and an `if`
/// merge. A call statement is admitted when a LATER `Expr` or `Return` in its
/// list overwrites or ends that value, or when the list's value is itself
/// never read (`value_dead_after`: the enclosing chain reaches such an
/// overwrite, or a void function's end). The seed accepts
/// `fn f() -> Memo: make(5); x = 3` and returns `make(5)`, so a trailing
/// non-`Expr` statement does not end the value. A later `if` with an `else`
/// ends it too when every arm does ([`if_ends_value`]).
pub(super) fn collect_discarded_calls(
    stmts: &[HirStmt],
    value_dead_after: bool,
    fresh: &dyn Fn(&HirExpr) -> bool,
    out: &mut HashSet<usize>,
) {
    let last_end = stmts
        .iter()
        .rposition(|s| matches!(s, HirStmt::Expr(_) | HirStmt::Return(_)) || if_ends_value(s));
    for (i, stmt) in stmts.iter().enumerate() {
        let dead_after = value_dead_after || last_end.is_some_and(|end| end > i);
        if let HirStmt::Expr(e) = stmt {
            if dead_after && fresh(e) {
                out.insert(stmt as *const HirStmt as usize);
            }
        }
        match stmt {
            HirStmt::If {
                then_block, else_block, ..
            } => {
                collect_discarded_calls(then_block, dead_after, fresh, out);
                if let Some(b) = else_block {
                    collect_discarded_calls(b, dead_after, fresh, out);
                }
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                collect_discarded_calls(body, dead_after, fresh, out);
            }
            _ => {}
        }
        // Block expressions are values: their lists start over with nothing
        // known to be dead after them.
        for e in stmt_direct_exprs(stmt) {
            visit_expr_lists(e, &mut |list| {
                let last_end = list
                    .iter()
                    .rposition(|t| matches!(t, HirStmt::Expr(_) | HirStmt::Return(_)));
                for (j, s) in list.iter().enumerate() {
                    if last_end.is_some_and(|end| end > j) && matches!(s, HirStmt::Expr(e) if fresh(e)) {
                        out.insert(s as *const HirStmt as usize);
                    }
                }
            });
        }
    }
}

/// An `if` statement (a statement `match` lowers to an `if`/`else` chain) that
/// overwrites the list value on every path: it has an `else`, and every arm
/// ends the value ([`arm_ends_value`]). Each arm starts from the value before
/// the `if`, an arm that leaves it untouched hands it to the merge, and when
/// BOTH arms leave no value lowering restores it (`lowering_stmt.rs`, `If`
/// arm), so any arm that may pass it on or lower to no value keeps it alive.
fn if_ends_value(stmt: &HirStmt) -> bool {
    match stmt {
        HirStmt::If {
            then_block,
            else_block: Some(else_block),
            ..
        } => arm_ends_value(then_block) && arm_ends_value(else_block),
        _ => false,
    }
}

/// The arm's last statement leaves the function (`return`), is an expression
/// that always lowers to a value, or is a nested `if` that ends the value. An
/// expression statement lowers to NO value when it is a dead-append
/// `push`/`append` or a discarded call (fresh struct/array/wrapped/object or a
/// closure snapshot, all direct `Call`s); those are refused outright, and so is
/// every builtin call (the BDD example markers re-scope lowering) except the
/// diverging "no arm matched" panic that ends a non-exhaustive `match`.
fn arm_ends_value(arm: &[HirStmt]) -> bool {
    match arm.last() {
        Some(HirStmt::Return(_)) => true,
        Some(HirStmt::Expr(e)) => {
            e.is_match_exhausted_panic()
                || !matches!(
                    &e.kind,
                    HirExprKind::Call { .. } | HirExprKind::MethodCall { .. } | HirExprKind::BuiltinCall { .. }
                )
        }
        Some(s @ HirStmt::If { .. }) => if_ends_value(s),
        _ => false,
    }
}

pub(super) fn fresh_call_name<'e>(e: &'e HirExpr, fresh: &HashMap<String, TypeId>) -> Option<&'e str> {
    let HirExprKind::Call { func, .. } = &e.kind else {
        return None;
    };
    let HirExprKind::Global(name) = &func.kind else {
        return None;
    };
    (fresh.get(name.as_str()) == Some(&e.ty)).then_some(name.as_str())
}

fn is_fresh_wrapped_array_literal(
    e: &HirExpr,
    slot_ty: TypeId,
    wrapped_array_shape: &dyn Fn(TypeId) -> Option<WrappedStruct>,
    array_elem: ArrayElemInfo<'_>,
    fresh_structs: &HashMap<String, TypeId>,
) -> bool {
    let Some(shape) = wrapped_array_shape(slot_ty) else {
        return false;
    };
    let Some((elem_ty, value)) = array_elem(shape.payload) else {
        return false;
    };
    let prim = release_primitive_elem(elem_ty);
    if !value && !prim {
        return false;
    }
    let payload = match wrapper_ctor(e) {
        Some(("Ok", [x])) if !shape.is_option => x,
        Some(("Some", [x])) if shape.is_option => x,
        _ => return false,
    };
    let HirExprKind::Array(elems) = &payload.kind else {
        return false;
    };
    !elems.is_empty()
        && array_elem(payload.ty).map(|(e, _)| e) == Some(elem_ty)
        && (prim
            || (0..elems.len())
                .all(|i| array_element_owned(elems, i, elem_ty, fresh_structs, &HashSet::new())))
}

/// Build the per-function plan. `func` must be the exact tree that is
/// lowered (statement addresses are the keys).
pub(crate) fn compute_struct_return_releases(
    func: &HirFunction,
    fresh: &HashMap<String, TypeId>,
    wrapped: &HashMap<String, TypeId>,
    wrapped_shape: &dyn Fn(TypeId) -> Option<WrappedStruct>,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
    wrapped_expr_type_ok: &dyn Fn(TypeId, bool, TypeId) -> bool,
    inner: &HashMap<String, Vec<InnerFree>>,
    fresh_struct_arrays: &HashMap<String, StructArrayFields>,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    param_scalar_array_only: &HashSet<(String, usize)>,
    type_registry: Option<&TypeRegistry>,
    entry_copy_params: &HashMap<String, Vec<Option<TypeId>>>,
    readonly_borrow_params: &HashMap<String, Vec<Option<TypeId>>>,
    literal_value_struct: &dyn Fn(TypeId) -> bool,
    lend_params: &HashMap<String, Vec<Option<TypeId>>>,
    fresh_arrays: &HashMap<String, TypeId>,
    array_elem: ArrayElemInfo<'_>,
    wrapped_arrays: &HashMap<String, TypeId>,
    wrapped_array_shape: &dyn Fn(TypeId) -> Option<WrappedStruct>,
    fresh_scalar_options: &HashMap<String, TypeId>,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
    push_chains: bool,
    scalar_options: bool,
) -> StructReturnReleases {
    let mut plan = StructReturnReleases::default();
    let nparams = func.params.len();
    // A deferred body runs at function exit, after a list-end release, and a
    // transient-scope reclamation (`transient_scope_end`) batch-frees structs
    // allocated in that scope before function exit (making a later `rt_free`
    // a double-free). Scalar Option releases are individually creation-token
    // guarded via `rt_object_release_ok`, so they remain safe across
    // transient-scope calls unless deferred or suspended.
    let option_releases_ok = !func.has_suspension && !has_defer(&func.body);
    let releases_ok = option_releases_ok && !has_transient_scope_control(&func.body);
    collect_discarded_calls(
        &func.body,
        func.return_type == TypeId::VOID,
        &|e| fresh_call_name(e, fresh).is_some() || fresh_call_name(e, wrapped).is_some(),
        &mut plan.discarded_calls,
    );
    if releases_ok && !fresh_arrays.is_empty() {
        collect_discarded_calls(
            &func.body,
            func.return_type == TypeId::VOID,
            &|e| fresh_call_name(e, fresh_arrays).is_some(),
            &mut plan.discarded_array_calls,
        );
    }
    if releases_ok && !wrapped_arrays.is_empty() {
        collect_discarded_calls(
            &func.body,
            func.return_type == TypeId::VOID,
            &|e| fresh_call_name(e, wrapped_arrays).is_some(),
            &mut plan.discarded_wrapped_array_calls,
        );
    }
    // Fresh call-argument temporaries: `f(g(x))` with `g` fresh and `f`'s
    // parameter either an entry copy the callee never keeps or a call-tree
    // read-only borrow that never keeps, returns, binds, or captures the
    // incoming block. The free runs right after the consuming call, so
    // `defer` does not matter; suspension and transient-scope control are
    // excluded like every other release here.
    if (!entry_copy_params.is_empty() || !readonly_borrow_params.is_empty())
        && !func.has_suspension
        && !has_transient_scope_control(&func.body)
    {
        visit_exprs(&func.body, &mut |e| {
            let HirExprKind::Call { func: callee, args } = &e.kind else {
                return;
            };
            let HirExprKind::Global(name) = &callee.kind else {
                return;
            };
            let Some(flags) = entry_copy_params
                .get(name.as_str())
                .or_else(|| readonly_borrow_params.get(name.as_str()))
                .filter(|f| f.len() == args.len())
            else {
                return;
            };
            let temps: Vec<(usize, usize)> = args
                .iter()
                .enumerate()
                .filter(|(pos, a)| flags[*pos] == Some(a.ty) && fresh_call_name(a, fresh).is_some())
                .map(|(pos, a)| (a as *const HirExpr as usize, pos))
                .collect();
            if !temps.is_empty() {
                for (arg_addr, pos) in &temps {
                    if param_scalar_array_only.contains(&(name.clone(), *pos)) {
                        if let Some(producer) = fresh_call_name(&args[*pos], fresh) {
                            if let Some(arrs) = fresh_struct_arrays.get(producer) {
                                if !arrs.is_empty() {
                                    plan.arg_temp_array_fields.insert(*arg_addr, arrs.clone());
                                }
                            }
                        }
                    }
                }
                plan.arg_temp_sources.extend(temps.iter().map(|(a, _)| *a));
                plan.arg_temp_consumers.insert(e as *const HirExpr as usize, temps);
            }
        });
    }
    if releases_ok {
        if let Some(registry) = type_registry {
            collect_discarded_struct_literals(
                func,
                &func.body,
                func.return_type == TypeId::VOID,
                registry,
                literal_value_struct,
                fresh,
                fresh_struct_arrays,
                fresh_scalar_arrays,
                push_chains,
                &mut plan.discarded_literals,
                &mut plan.discarded_literal_arrays,
            );
            collect_stmt_temp_structs(
                func,
                registry,
                literal_value_struct,
                fresh,
                inner,
                fresh_struct_arrays,
                fresh_scalar_arrays,
                push_chains,
                &mut plan,
            );
        }
    }
    let identity = if !func.has_suspension && !has_transient_scope_control(&func.body) {
        plan_closure_snapshot_frees(func, &mut plan.closure_snapshot_frees)
    } else {
        HashMap::new()
    };
    // `f(b)` with `f` bound once to `\x: x`: the result is the snapshot of
    // the argument at the returned position: (position, its value-struct
    // type). An unannotated lambda types the call `ANY`.
    let identity_call = |e: &HirExpr| -> Option<(usize, TypeId)> {
        let HirExprKind::Call { func: callee, args } = &e.kind else {
            return None;
        };
        let HirExprKind::Local(f) = &callee.kind else {
            return None;
        };
        let k = *identity.get(f)?;
        let a = args.get(k)?;
        ((e.ty == a.ty || e.ty == TypeId::ANY) && literal_value_struct(a.ty)).then_some((k, a.ty))
    };
    if !identity.is_empty() {
        visit_exprs(&func.body, &mut |e| {
            if let (Some((k, _)), HirExprKind::Call { func: callee, .. }) = (identity_call(e), &e.kind) {
                plan.closure_result_calls.insert(&**callee as *const HirExpr as usize, k);
            }
        });
        collect_discarded_calls(
            &func.body,
            func.return_type == TypeId::VOID,
            &|e| identity_call(e).is_some(),
            &mut plan.closure_result_stmts,
        );
    }
    // A bare local handed to such a closure does not escape through that
    // argument: at a read-only position the closure never keeps it, and an
    // owned `\x: x` result (discarded, or a `val` that never escapes and is
    // read only through scalars) dies inside the local's own scope.
    let mut closure_args: HashSet<*const HirExpr> = HashSet::new();
    if !plan.closure_snapshot_frees.is_empty() || !identity.is_empty() {
        let mut owned_identity: HashSet<*const HirExpr> = HashSet::new();
        visit_lists(&func.body, &mut |list| {
            for (i, stmt) in list.iter().enumerate() {
                match stmt {
                    HirStmt::Let {
                        local_index,
                        value: Some(v),
                        ..
                    } if identity_call(v).is_some() => {
                        let l = *local_index;
                        let ex = EscapeExempt {
                            exprs: HashSet::new(),
                            let_stmt: Some(stmt as *const HirStmt),
                        };
                        let total: usize = func.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
                        let later: usize = list[i + 1..].iter().map(|s| count_mentions_stmt(s, l)).sum();
                        if !local_escapes_except(&func.body, l, &ex)
                            && mentions_are_scalar_field_reads(&func.body, l)
                            && total == later + 1
                        {
                            owned_identity.insert(v as *const HirExpr);
                        }
                    }
                    HirStmt::Expr(e) if plan.closure_result_stmts.contains(&(stmt as *const HirStmt as usize)) => {
                        owned_identity.insert(e as *const HirExpr);
                    }
                    _ => {}
                }
            }
        });
        visit_exprs(&func.body, &mut |e| {
            let HirExprKind::Call { func: callee, args } = &e.kind else {
                return;
            };
            let mut positions = plan
                .closure_snapshot_frees
                .get(&(&**callee as *const HirExpr as usize))
                .cloned()
                .unwrap_or_default();
            if owned_identity.contains(&(e as *const HirExpr)) {
                positions.extend(identity_call(e).map(|(k, _)| k));
            }
            for p in positions {
                if let Some(a) = args.get(p).filter(|a| matches!(a.kind, HirExprKind::Local(_))) {
                    closure_args.insert(a as *const HirExpr);
                }
            }
        });
    }
    plan.closure_arg_exempt = closure_args.iter().map(|e| *e as usize).collect();
    visit_lists(&func.body, &mut |list| {
        // An inlined sspec example in this list: its `return` jumps forward to
        // `rt_bdd_it_end` past `Let`s, so a list-end or exit release here
        // could free a slot whose `Let` never ran (a previous iteration's
        // freed block in a loop). Its direct `Let`s are not released (they
        // leak); same rule as `array_move.rs` `ExitReleaseWalk::list`.
        if list.iter().any(is_bdd_example_start) {
            return;
        }
        for (i, stmt) in list.iter().enumerate() {
            match stmt {
                HirStmt::Let {
                    local_index,
                    ty: let_ty,
                    value: Some(v),
                } if (releases_ok || (option_releases_ok && scalar_options)) && *local_index >= nparams => {
                    let l = *local_index;
                    let Some(local) = func.locals.get(l - nparams) else {
                        continue;
                    };
                    if option_releases_ok
                        && scalar_options
                        && !super::array_move::is_module_init_function(&func.name)
                        && scalar_option_write_kind(v, fresh_scalar_options).is_some_and(|(init_some, _)| {
                            scalar_option_local_is_private(
                                func.return_type,
                                &func.body,
                                &list[i + 1..],
                                l,
                                init_some == 0,
                                fresh_scalar_options,
                                is_tagged_optional,
                            )
                        })
                    {
                        plan.scalar_option_locals.insert(l);
                        let mut exits = Vec::new();
                        collect_returns(&list[i + 1..], &mut exits);
                        collect_loop_exits(&list[i + 1..], &mut exits);
                        for exit in exits {
                            plan.exit_releases.entry(exit).or_default().push(l);
                        }
                        continue;
                    }
                    if !releases_ok {
                        continue;
                    }
                    // A fresh array of structs: a non-empty array literal, or a
                    // direct call to a `fresh_arrays` function. The flag says
                    // whether the elements are the array's alone.
                    let local_elem = array_elem(local.ty);
                    let mut push_exempt = HashSet::new();
                    let array_owned = if super::array_move::is_module_init_function(&func.name) {
                        None
                    } else {
                        match (&v.kind, local_elem) {
                            (HirExprKind::Call { .. }, Some((le, _)))
                                if fresh_call_name(v, fresh_arrays).is_some()
                                    && array_elem(v.ty).map(|x| x.0) == Some(le) =>
                            {
                                array_elem(v.ty).map(|x| x.1)
                            }
                            // `var r: [S] = []` filled by `push`: owned only when every
                            // push is a fresh block; otherwise the buffer alone.
                            (HirExprKind::Array(elems), Some((le, value))) if elems.is_empty() => {
                                let (recv, all_fresh) = push_receivers(
                                    &func.body,
                                    func.return_type == TypeId::VOID,
                                    l,
                                    le,
                                    fresh,
                                    push_chains,
                                );
                                push_exempt = recv;
                                Some(value && all_fresh)
                            }
                            (HirExprKind::Array(elems), Some((le, value)))
                                if !elems.is_empty() && array_elem(v.ty).map(|x| x.0) == Some(le) =>
                            {
                                Some(
                                    value
                                        && (0..elems.len())
                                            .all(|i| array_element_owned(elems, i, le, fresh, &HashSet::new())),
                                )
                            }
                            _ => None,
                        }
                    };
                    if let Some(owned) = array_owned {
                        let mut exempt = array_read_exempt(
                            &func.body,
                            l,
                            local.ty,
                            local_elem.is_some_and(|(le, _)| release_primitive_elem(le)),
                        );
                        exempt.extend(push_exempt);
                        let ex = EscapeExempt {
                            exprs: exempt,
                            let_stmt: Some(stmt as *const HirStmt),
                        };
                        let total: usize = func.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
                        let later: usize = list[i + 1..].iter().map(|s| count_mentions_stmt(s, l)).sum();
                        if local_escapes_except(&func.body, l, &ex) || total != later + 1 {
                            continue;
                        }
                        plan.release_locals.insert(l);
                        plan.array_locals.insert(l, owned);
                        if let (true, HirExprKind::Array(elems), Some((le, _))) = (owned, &v.kind, local_elem) {
                            let inner = array_literal_inner(elems, le, fresh, inner, literal_value_struct);
                            if !inner.is_empty() {
                                plan.array_inner.insert(l, (le, inner));
                            }
                        }
                        let mut rets = Vec::new();
                        collect_returns(&list[i + 1..], &mut rets);
                        // A `break` / `continue` after the `Let` that leaves
                        // this list jumps past the list-end release.
                        collect_loop_exits(&list[i + 1..], &mut rets);
                        for r in rets {
                            plan.exit_releases.entry(r).or_default().push(l);
                        }
                        continue;
                    }
                    // `Option<[S]>` / `Result<[S], E>` from a fresh wrapped-array
                    // callee OR a direct `Some([...])` / `Ok([...])` array literal,
                    // read only by variant tests. A bound payload (`if val`,
                    // `match`, `unwrap`, `?`) is an escape.
                    let is_wrapped_array_init = (fresh_call_name(v, wrapped_arrays).is_some() && local.ty == v.ty)
                        || (!super::array_move::is_module_init_function(&func.name)
                            && is_fresh_wrapped_array_literal(v, local.ty, wrapped_array_shape, array_elem, fresh));
                    if is_wrapped_array_init {
                        let tests = variant_test_exempt(&func.body, l);
                        let n_tests = tests.len();
                        let ex = EscapeExempt {
                            exprs: tests,
                            let_stmt: Some(stmt as *const HirStmt),
                        };
                        let total: usize = func.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
                        let later: usize = list[i + 1..].iter().map(|s| count_mentions_stmt(s, l)).sum();
                        // Every mention but the `Let` is a variant test: not
                        // even a field chain (`local_escapes_except` admits
                        // those) may read the box's payload word.
                        if local_escapes_except(&func.body, l, &ex) || total != later + 1 || total != n_tests + 1 {
                            continue;
                        }
                        plan.release_locals.insert(l);
                        plan.wrapped_array_locals.insert(l);
                        let mut rets = Vec::new();
                        collect_returns(&list[i + 1..], &mut rets);
                        collect_loop_exits(&list[i + 1..], &mut rets);
                        for r in rets {
                            plan.exit_releases.entry(r).or_default().push(l);
                        }
                        continue;
                    }
                    // `val x = m` of a by-value non-`mut` parameter, OR a
                    // field-mutated copy of a field/index/global/local place
                    // (`var q = h.p; q.x = 7`, `var q = a[i]; q.x = 7`, ...):
                    // the binding deep-copies into a fresh block (`AggregateCopy`)
                    // unless copy-elided, and lowering confirms `AggregateCopy`
                    // was actually emitted before enabling release
                    // (`struct_release_ready`).
                    let bind_param = matches!(v.kind, HirExprKind::Local(idx)
                            if idx < nparams && !func.params[idx].is_mutable() && func.params[idx].ty == v.ty)
                        && *let_ty == v.ty
                        && literal_value_struct(v.ty);
                    let bind_changed_place = (matches!(
                        v.kind,
                        HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } | HirExprKind::Global(_)
                    ) || matches!(v.kind, HirExprKind::Local(idx) if idx >= nparams)
                        || matches!(
                            &v.kind,
                            HirExprKind::BuiltinCall { name, .. }
                                if matches!(
                                    name.as_str(),
                                    "rt_enum_payload"
                                        | "rt_unwrap_or_self"
                                        | "rt_unwrap_or_trap"
                                        | "rt_unwrap_or_value"
                                        | "rt_unwrap_or_else"
                                )
                        )
                        || matches!(
                            &v.kind,
                            HirExprKind::MethodCall { method, .. }
                                if matches!(
                                    method.as_str(),
                                    "unwrap" | "unwrap_err" | "expect" | "unwrap_or" | "unwrap_or_else" | "first" | "last" | "get" | "at"
                                )
                        ))
                        && *let_ty == v.ty
                        && literal_value_struct(v.ty)
                        && !super::array_move::is_module_init_function(&func.name)
                        && super::array_move::stmts_assign_local(&list[i + 1..], l);
                    let bind_place = bind_param || bind_changed_place;
                    let wrapped_ty_shape = wrapped_shape(local.ty);
                    let wrapped_privacy = if !super::array_move::is_module_init_function(&func.name) {
                        wrapped_ty_shape.and_then(|shape| {
                            let mut init_sources = Vec::new();
                            wrapped_expr_sources(
                                v,
                                local.ty,
                                shape,
                                wrapped,
                                fresh,
                                same_wrapped_type,
                                wrapped_expr_type_ok,
                                literal_value_struct,
                                &mut init_sources,
                            )
                            .and_then(|init_fresh_writes| {
                                wrapped_local_privacy(
                                    &list[i + 1..],
                                    l,
                                    local.ty,
                                    shape,
                                    wrapped,
                                    fresh,
                                    same_wrapped_type,
                                    wrapped_expr_type_ok,
                                    literal_value_struct,
                                    init_sources,
                                    init_fresh_writes,
                                )
                            })
                        })
                    } else {
                        None
                    };
                    let is_wrapped = wrapped_privacy.is_some();
                    // A struct literal of exactly the slot's value-struct type:
                    // the block its `StructInit` allocates has no other holder
                    // (lowering confirms the stored register is that
                    // `StructInit`'s, not an `@inject` constructor call).
                    let literal_fields = match &v.kind {
                        HirExprKind::StructInit { ty, fields } if *ty == v.ty && literal_value_struct(v.ty) => Some(fields),
                        _ => None,
                    };
                    // `val c = f(b)` with `f = \x: x`: `c` holds the call-site
                    // snapshot, freed like a bound parameter copy (deep inner
                    // blocks included) when `c` is only read through scalars.
                    let closure_ty = identity_call(v).map(|(_, t)| t);
                    let closure_result = closure_ty.is_some();
                    if (fresh_call_name(v, fresh).is_none()
                        && !is_wrapped
                        && literal_fields.is_none()
                        && !bind_place
                        && !closure_result)
                        || (!is_wrapped && local.ty != v.ty)
                    {
                        continue;
                    }
                    if closure_result && !mentions_are_scalar_field_reads(&func.body, l) {
                        continue;
                    }
                    let mut lends = Vec::new();
                    let mut wrapped_subject_reads = HashSet::new();
                    let ex = EscapeExempt {
                        exprs: if let Some(ref privacy) = wrapped_privacy {
                            let (mut ex, subject_reads) = wrapped_read_exempt_with_subjects(
                                &func.body,
                                l,
                                local.ty,
                                wrapped_ty_shape,
                                same_wrapped_type,
                            );
                            wrapped_subject_reads = subject_reads;
                            ex.extend(privacy.assign_targets.iter().copied());
                            ex
                        } else if literal_fields.is_some() || bind_place {
                            let mut ex = literal_lend_exempt(&func.body, l, v.ty, lend_params, &mut lends);
                            ex.extend(closure_args.iter().copied());
                            ex
                        } else {
                            closure_args.clone()
                        },
                        let_stmt: Some(stmt as *const HirStmt),
                    };
                    if local_escapes_except(&func.body, l, &ex) {
                        continue;
                    }
                    // Every mention must follow the `Let` in its own list
                    // (the `Let` itself is one mention): the release runs
                    // when this list falls through, so a mention before the
                    // `Let` in a loop body, after the list, or in the
                    // initializer would read a freed block.
                    let total: usize = func.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
                    let later: usize = list[i + 1..].iter().map(|s| count_mentions_stmt(s, l)).sum();
                    if total != later + 1 {
                        continue;
                    }
                    plan.release_locals.insert(l);
                    if let Some(fields) = literal_fields {
                        // A lend hands the block to a callee that copies it on
                        // entry or only reads scalars through it; neither can
                        // read an inner block out. Every other mention must be
                        // a scalar field chain for the inner blocks to go too.
                        let inner = if mentions_scalar_except(&func.body, l, &ex.exprs) {
                            literal_inner_fields(fields, literal_value_struct)
                        } else {
                            Vec::new()
                        };
                        if lends.is_empty()
                            && closure_args.is_empty()
                            && mentions_scalar_except(&func.body, l, &HashSet::new())
                        {
                            plan.literal_coerced_locals.insert(l);
                        }
                        plan.literal_locals.insert(l, inner);
                        let lends_safe = lends
                            .iter()
                            .all(|(_, callee, pos)| param_scalar_array_only.contains(&(callee.clone(), *pos)))
                            && closure_args.is_empty();
                        plan.literal_lends
                            .extend(lends.into_iter().map(|(call, callee, pos)| (call, l, callee, pos)));
                        if let Some(registry) = type_registry {
                            if lends_safe && !super::array_move::is_module_init_function(&func.name) {
                                let mut consumed = HashSet::new();
                                let mut arr_plan = struct_init_array_fields(
                                    func,
                                    list,
                                    stmt,
                                    v,
                                    registry,
                                    literal_value_struct,
                                    fresh,
                                    fresh_struct_arrays,
                                    fresh_scalar_arrays,
                                    push_chains,
                                    &mut consumed,
                                );
                                if !arr_plan.is_empty() {
                                    prune_unsafe_struct_array_fields(
                                        &func.body,
                                        l,
                                        local.ty,
                                        registry,
                                        &ex.exprs,
                                        &mut arr_plan,
                                    );
                                    if !arr_plan.is_empty() {
                                        plan.literal_array_fields.insert(l, arr_plan);
                                    }
                                }
                            }
                        }
                    } else if closure_result {
                        plan.literal_locals.insert(l, Vec::new());
                        plan.bind_locals.insert(l, true);
                        plan.closure_result_types.extend(closure_ty.map(|t| (l, t)));
                    } else if bind_place {
                        plan.literal_locals.insert(l, Vec::new());
                        plan.bind_locals.insert(l, mentions_scalar_except(&func.body, l, &ex.exprs));
                        plan.literal_lends
                            .extend(lends.into_iter().map(|(call, callee, pos)| (call, l, callee, pos)));
                    } else if let Some(privacy) = wrapped_privacy {
                        plan.wrapped_locals.insert(l);
                        let mut common_inner: Option<Vec<InnerFree>> = None;
                        let mut common_arrays: Option<StructArrayFields> = None;
                        for src in &privacy.inner_sources {
                            let here = match src {
                                WrappedInnerSource::Callee(callee) => inner.get(callee).cloned().unwrap_or_default(),
                                WrappedInnerSource::Inline(fields) => fields.clone(),
                            };
                            common_inner = Some(match common_inner {
                                None => here,
                                Some(prev) => intersect_inner(&prev, &here),
                            });
                            let here_arr = match src {
                                WrappedInnerSource::Callee(callee) => {
                                    fresh_struct_arrays.get(callee).cloned().unwrap_or_default()
                                }
                                WrappedInnerSource::Inline(_) => StructArrayFields::default(),
                            };
                            common_arrays = Some(match common_arrays {
                                None => here_arr,
                                Some(prev) => intersect_struct_array_fields(&prev, &here_arr),
                            });
                        }
                        if let Some(common) = common_inner.filter(|fields| !fields.is_empty()) {
                            if wrapped_mentions_are_scalar_reads(
                                &func.body,
                                l,
                                &privacy.assign_targets,
                                &wrapped_subject_reads,
                            ) {
                                plan.wrapped_inner_locals.insert(l, common);
                            }
                        }
                        if let Some(common_arr) = common_arrays.filter(|fields| !fields.is_empty()) {
                            if wrapped_mentions_are_scalar_reads(
                                &func.body,
                                l,
                                &privacy.assign_targets,
                                &wrapped_subject_reads,
                            ) {
                                plan.local_array_fields.insert(l, common_arr);
                            }
                        }
                    } else if let Some(name) = fresh_call_name(v, fresh) {
                        if inner.contains_key(name) && mentions_are_scalar_field_reads(&func.body, l) {
                            plan.inner_locals.insert(l, name.to_string());
                        }
                        if let Some(registry) = type_registry {
                            if let Some(mut arr_plan) = fresh_struct_arrays.get(name).cloned().filter(|p| !p.is_empty()) {
                                prune_unsafe_struct_array_fields(
                                    &func.body,
                                    l,
                                    local.ty,
                                    registry,
                                    &ex.exprs,
                                    &mut arr_plan,
                                );
                                if !arr_plan.is_empty() {
                                    plan.local_array_fields.insert(l, arr_plan);
                                }
                            }
                        }
                    }
                    let mut rets = Vec::new();
                    collect_returns(&list[i + 1..], &mut rets);
                    if is_wrapped
                        || bind_changed_place
                        || plan.local_array_fields.contains_key(&l)
                        || plan.literal_array_fields.contains_key(&l)
                    {
                        collect_loop_exits(&list[i + 1..], &mut rets);
                    }
                    for r in rets {
                        plan.exit_releases.entry(r).or_default().push(l);
                    }
                }
                _ => {}
            }
        }
    });
    plan
}

/// Bare mentions of the literal-bound local `l` (of type `ty`) that are
/// arguments of a direct call at a `lend_params` position: the callee copies
/// the parameter on entry and never keeps the incoming block
/// ([`compute_entry_copy_params`]), or only reads scalars through it
/// ([`compute_leaf_borrow_params`]). After the call the block is the
/// caller's alone again. Each lend is recorded as `(Call address, callee,
/// position)`; any other bare mention stays an escape.
fn literal_lend_exempt(
    body: &[HirStmt],
    l: usize,
    ty: TypeId,
    lend_params: &HashMap<String, Vec<Option<TypeId>>>,
    lends: &mut Vec<(usize, String, usize)>,
) -> HashSet<*const HirExpr> {
    let mut exempt = HashSet::new();
    if lend_params.is_empty() {
        return exempt;
    }
    visit_exprs(body, &mut |e| {
        let HirExprKind::Call { func, args } = &e.kind else {
            return;
        };
        let HirExprKind::Global(callee) = &func.kind else {
            return;
        };
        let Some(flags) = lend_params.get(callee.as_str()).filter(|f| f.len() == args.len()) else {
            return;
        };
        for (pos, a) in args.iter().enumerate() {
            if matches!(a.kind, HirExprKind::Local(idx) if idx == l) && a.ty == ty && flags[pos] == Some(ty) {
                exempt.insert(a as *const HirExpr);
                lends.push((e as *const HirExpr as usize, callee.clone(), pos));
            }
        }
    });
    exempt
}

/// Parameters a callee only borrows: by-value, non-`mut` value-struct
/// parameters whose site-J entry copy is elided (`leaf_borrow`, i.e. a
/// read-only leaf with no `mut` sibling) in EVERY co-compiled definition,
/// under the same definition gates as [`compute_entry_copy_params`]. Such a
/// body mentions the parameter only as the root of a field-read chain whose
/// result is not a value type, stores nothing through it and runs no user
/// code, so it neither keeps the caller's block nor hands out an inner
/// value-struct block of it.
pub(crate) fn compute_leaf_borrow_params(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    value_struct: &dyn Fn(TypeId) -> bool,
    leaf_borrow: &dyn Fn(&HirFunction, usize) -> bool,
) -> HashMap<String, Vec<Option<TypeId>>> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut out = HashMap::new();
    for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let nparams = defs[0].params.len();
        if defs.iter().any(|d| {
            d.params.len() != nparams || !borrow_summary_def_ok(d) || d.params.iter().any(|p| p.name == "self")
        }) {
            continue;
        }
        let flags: Vec<Option<TypeId>> = (0..nparams)
            .map(|i| {
                let ty = defs[0].params[i].ty;
                (value_struct(ty)
                    && defs
                        .iter()
                        .all(|d| d.params[i].ty == ty && !d.params[i].is_mutable() && leaf_borrow(d, i)))
                .then_some(ty)
            })
            .collect();
        if flags.iter().any(Option::is_some) {
            out.insert((*name).to_string(), flags);
        }
    }
    out
}

/// Builtins that only test which variant `args[0]` holds
/// (`is_ok`/`is_err`/`is_some`/`is_none`).
pub(crate) const VARIANT_TESTS: &[&str] = &["rt_enum_check_variant", "rt_is_some", "rt_is_none"];

pub(super) fn is_match_exhausted_panic(e: &HirExpr) -> bool {
    e.ty == TypeId::NIL
        && matches!(&e.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_panic")
}

/// Classify a scalar `Option` RHS as `(some_arms, none_arms)`, recursing
/// through `if`/`else`, tail-expression block, and `match` (`LetIn`) arms.
pub(super) fn scalar_option_write_kind(
    e: &HirExpr,
    fresh_scalar_options: &HashMap<String, TypeId>,
) -> Option<(usize, usize)> {
    if is_direct_scalar_some(e) || fresh_call_name(e, fresh_scalar_options).is_some() {
        return Some((1, 0));
    }
    if is_direct_scalar_none(e) {
        return Some((0, 1));
    }
    if is_match_exhausted_panic(e) {
        return Some((0, 0));
    }
    match &e.kind {
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } => {
            let (ts, tn) = scalar_option_write_kind(then_branch, fresh_scalar_options)?;
            let (es, en) = scalar_option_write_kind(else_branch, fresh_scalar_options)?;
            Some((ts + es, tn + en))
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => match stmts.last() {
            Some(HirStmt::Expr(tail)) => scalar_option_write_kind(tail, fresh_scalar_options),
            _ => None,
        },
        HirExprKind::LetIn { body, .. } => scalar_option_write_kind(body, fresh_scalar_options),
        _ => None,
    }
}

fn is_decoded_scalar_read_ty(ty: TypeId) -> bool {
    is_direct_scalar_option_payload(ty) || matches!(ty, TypeId::F64 | TypeId::F32)
}

fn is_numeric_cast_scalar_ty(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::I8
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

fn is_concrete_binop_scalar_ty(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::F32
            | TypeId::F64
    )
}

fn collect_safe_scalar_unwrap_or_calls(
    func_return_type: TypeId,
    body: &[HirStmt],
    after_binding: &[HirStmt],
    local: usize,
) -> HashSet<*const HirExpr> {
    let is_local_unwrap_or = |e: &HirExpr| -> bool {
        e.ty == TypeId::ANY
            && matches!(
                &e.kind,
                HirExprKind::MethodCall { receiver, method, args, .. }
                    if method == "unwrap_or"
                        && args.len() == 1
                        && matches!(receiver.kind, HirExprKind::Local(i) if i == local)
            )
    };
    fn walk_expr(
        e: &HirExpr,
        is_local_unwrap_or: &dyn Fn(&HirExpr) -> bool,
        out: &mut HashSet<*const HirExpr>,
    ) {
        match &e.kind {
            HirExprKind::Block(_)
            | HirExprKind::UnsafeBlock { .. }
            | HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => return,
            HirExprKind::Cast { expr: inner, .. } if is_numeric_cast_scalar_ty(e.ty) && is_local_unwrap_or(inner) => {
                out.insert(inner.as_ref() as *const HirExpr);
            }
            HirExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::Lt
                        | BinOp::Gt
                        | BinOp::LtEq
                        | BinOp::GtEq
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::ShiftLeft
                        | BinOp::ShiftRight
                ) =>
            {
                if is_local_unwrap_or(left) && is_concrete_binop_scalar_ty(right.ty) {
                    out.insert(left.as_ref() as *const HirExpr);
                }
                if is_local_unwrap_or(right) && is_concrete_binop_scalar_ty(left.ty) {
                    out.insert(right.as_ref() as *const HirExpr);
                }
            }
            HirExprKind::If { condition, .. } if is_local_unwrap_or(condition) => {
                out.insert(condition.as_ref() as *const HirExpr);
            }
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            walk_expr(c, is_local_unwrap_or, out);
        }
    }
    let mut out = HashSet::new();
    let tail_stmt_ptr = body.last().map(|s| s as *const HirStmt);
    visit_lists(after_binding, &mut |list| {
        for stmt in list {
            match stmt {
                HirStmt::Let {
                    ty,
                    value: Some(v),
                    ..
                } if is_decoded_scalar_read_ty(*ty) && is_local_unwrap_or(v) => {
                    out.insert(v as *const HirExpr);
                }
                HirStmt::Assign { target, value }
                    if matches!(target.kind, HirExprKind::Local(_) | HirExprKind::FieldAccess { .. })
                        && is_decoded_scalar_read_ty(target.ty)
                        && is_local_unwrap_or(value) =>
                {
                    out.insert(value as *const HirExpr);
                }
                HirStmt::Return(Some(v))
                    if is_decoded_scalar_read_ty(func_return_type) && is_local_unwrap_or(v) =>
                {
                    out.insert(v as *const HirExpr);
                }
                HirStmt::Expr(v)
                    if tail_stmt_ptr == Some(stmt as *const HirStmt)
                        && is_decoded_scalar_read_ty(func_return_type)
                        && is_local_unwrap_or(v) =>
                {
                    out.insert(v as *const HirExpr);
                }
                HirStmt::If { condition, .. } | HirStmt::While { condition, .. }
                    if is_local_unwrap_or(condition) =>
                {
                    out.insert(condition as *const HirExpr);
                }
                _ => {}
            }
            for e in stmt_direct_exprs(stmt) {
                walk_expr(e, &is_local_unwrap_or, &mut out);
            }
        }
    });
    out
}

fn count_expr_mentions(e: &HirExpr, s: usize) -> usize {
    let mut locals = Vec::new();
    super::array_move::collect_local_uses_expr(e, &mut locals);
    locals.into_iter().filter(|l| *l == s).count()
}

fn expr_assigns_local_outside_deferred(e: &HirExpr, local: usize) -> bool {
    let mut assigns = false;
    visit_expr_lists(e, &mut |list| {
        assigns |= super::array_move::stmts_assign_local(list, local);
    });
    assigns
}

fn is_local_builtin(e: &HirExpr, name: &str, subj: usize) -> bool {
    matches!(
        &e.kind,
        HirExprKind::BuiltinCall { name: n, args }
            if n == name && args.len() == 1 && matches!(args[0].kind, HirExprKind::Local(i) if i == subj)
    )
}

fn is_enum_id_eq_local(e: &HirExpr, subj: usize) -> bool {
    matches!(
        &e.kind,
        HirExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } if is_local_builtin(left, "rt_enum_id", subj) && matches!(right.kind, HirExprKind::Integer(_))
    )
}

fn is_dual_option_extract(
    init: &HirExpr,
    subj: usize,
    expected_ty: TypeId,
    check_unwrap_arg: &dyn Fn(TypeId) -> bool,
) -> bool {
    let HirExprKind::If {
        condition,
        then_branch,
        else_branch: Some(else_branch),
    } = &init.kind
    else {
        return false;
    };
    init.ty == expected_ty
        && is_enum_id_eq_local(condition, subj)
        && then_branch.ty == expected_ty
        && else_branch.ty == expected_ty
        && is_local_builtin(then_branch, "rt_enum_payload", subj)
        && matches!(
            &else_branch.kind,
            HirExprKind::BuiltinCall { name, args }
                if name == "rt_unwrap_or_self"
                    && args.len() == 1
                    && check_unwrap_arg(args[0].ty)
                    && matches!(args[0].kind, HirExprKind::Local(i) if i == subj)
        )
}

/// Count safe `Local(subj)` mentions inside a condition expression:
/// `VARIANT_TESTS`, nil comparisons, and (when `allow_payload_nil_check` is set)
/// `VARIANT_TESTS` over `rt_unwrap_or_self(Local(subj))`. Returns `None` if
/// `subj` appears anywhere else (including deferred bodies) or if `outer_local`
/// is assigned in `cond`.
fn validate_subject_condition_only(
    cond: &HirExpr,
    subj: usize,
    outer_local: usize,
    allow_payload_nil_check: bool,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> Option<usize> {
    if expr_assigns_local_outside_deferred(cond, outer_local) {
        return None;
    }
    fn walk(
        e: &HirExpr,
        subj: usize,
        allow_payload_nil_check: bool,
        is_tagged_optional: &dyn Fn(TypeId) -> bool,
    ) -> Option<usize> {
        match &e.kind {
            HirExprKind::BuiltinCall { name, args } if VARIANT_TESTS.contains(&name.as_str()) => {
                if let Some(first) = args.first() {
                    if matches!(first.kind, HirExprKind::Local(i) if i == subj) {
                        let mut total = 1usize;
                        for arg in &args[1..] {
                            total += walk(arg, subj, allow_payload_nil_check, is_tagged_optional)?;
                        }
                        return Some(total);
                    }
                    if allow_payload_nil_check
                        && args.len() == 1
                        && matches!(
                            &first.kind,
                            HirExprKind::BuiltinCall { name: inner_name, args: inner_args }
                                if inner_name == "rt_unwrap_or_self"
                                    && inner_args.len() == 1
                                    && is_tagged_optional(inner_args[0].ty)
                                    && matches!(inner_args[0].kind, HirExprKind::Local(i) if i == subj)
                        )
                    {
                        return Some(1);
                    }
                }
                None
            }
            HirExprKind::Binary {
                op: BinOp::Eq | BinOp::NotEq,
                left,
                right,
            } if matches!(
                (&left.kind, &right.kind),
                (HirExprKind::Local(i), HirExprKind::Nil) | (HirExprKind::Nil, HirExprKind::Local(i))
                    if *i == subj
            ) =>
            {
                Some(1)
            }
            HirExprKind::Block(_)
            | HirExprKind::UnsafeBlock { .. }
            | HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => (count_expr_mentions(e, subj) == 0).then_some(0),
            HirExprKind::Local(i) if *i == subj => None,
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                let mut total = 0usize;
                for c in children {
                    total += walk(c, subj, allow_payload_nil_check, is_tagged_optional)?;
                }
                Some(total)
            }
        }
    }
    walk(cond, subj, allow_payload_nil_check, is_tagged_optional)
}

fn validate_scalar_binding_init(
    init: &HirExpr,
    subj: usize,
    binding_ty: TypeId,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> Option<usize> {
    if binding_ty == TypeId::CHAR || !is_decoded_scalar_read_ty(binding_ty) || init.ty != binding_ty {
        return None;
    }
    if matches!(
        &init.kind,
        HirExprKind::BuiltinCall { name, args }
            if name == "rt_unwrap_or_self"
                && args.len() == 1
                && is_tagged_optional(args[0].ty)
                && matches!(args[0].kind, HirExprKind::Local(i) if i == subj)
    ) || is_local_builtin(init, "rt_enum_payload", subj)
    {
        return Some(1);
    }
    is_dual_option_extract(init, subj, binding_ty, is_tagged_optional).then_some(3)
}

fn validate_scalar_arm_stmts(
    stmts: &[HirStmt],
    subj: usize,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> Option<usize> {
    let mut consumed = 0usize;
    let mut idx = 0usize;
    while idx < stmts.len() {
        if let HirStmt::Let {
            local_index,
            ty,
            value: Some(init),
        } = &stmts[idx]
        {
            if count_expr_mentions(init, subj) > 0 {
                if *local_index == subj {
                    return None;
                }
                consumed += validate_scalar_binding_init(init, subj, *ty, is_tagged_optional)?;
                idx += 1;
                continue;
            }
        }
        break;
    }
    for stmt in &stmts[idx..] {
        if count_mentions_stmt(stmt, subj) > 0 {
            return None;
        }
    }
    Some(consumed)
}

fn validate_scalar_arm_condition(
    cond: &HirExpr,
    subj: usize,
    outer_local: usize,
    allow_payload_nil_check: bool,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> Option<usize> {
    if !allow_payload_nil_check {
        if let HirExprKind::If {
            condition: inner_cond,
            then_branch,
            else_branch: Some(else_b),
        } = &cond.kind
        {
            if matches!(else_b.kind, HirExprKind::Bool(false)) {
                if let HirExprKind::Block(guard_stmts) = &then_branch.kind {
                    let mut consumed = validate_subject_condition_only(
                        inner_cond,
                        subj,
                        outer_local,
                        false,
                        is_tagged_optional,
                    )?;
                    if super::array_move::stmts_assign_local(guard_stmts, outer_local) {
                        return None;
                    }
                    consumed += validate_scalar_arm_stmts(guard_stmts, subj, is_tagged_optional)?;
                    return Some(consumed);
                }
            }
        }
    }
    validate_subject_condition_only(cond, subj, outer_local, allow_payload_nil_check, is_tagged_optional)
}

fn validate_scalar_if_expr(
    if_expr: &HirExpr,
    subj: usize,
    outer_local: usize,
    coalesce_ty: Option<TypeId>,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> Option<usize> {
    let HirExprKind::If {
        condition,
        then_branch,
        else_branch,
    } = &if_expr.kind
    else {
        return None;
    };
    if let Some(expected_ty) = coalesce_ty {
        let Some(else_b) = else_branch else {
            return None;
        };
        if if_expr.ty != expected_ty || then_branch.ty != expected_ty {
            return None;
        }
        let cond_mentions = validate_subject_condition_only(condition, subj, outer_local, true, is_tagged_optional)?;
        let valid_then = matches!(
            &then_branch.kind,
            HirExprKind::BuiltinCall { name, args }
                if name == "rt_unwrap_or_self"
                    && args.len() == 1
                    && is_tagged_optional(args[0].ty)
                    && matches!(args[0].kind, HirExprKind::Local(i) if i == subj)
        );
        if !valid_then || count_expr_mentions(else_b, subj) != 0 {
            return None;
        }
        return Some(cond_mentions + 1);
    }
    let mut consumed = validate_scalar_arm_condition(condition, subj, outer_local, false, is_tagged_optional)?;
    consumed += match &then_branch.kind {
        HirExprKind::Block(stmts) => validate_scalar_arm_stmts(stmts, subj, is_tagged_optional)?,
        _ if count_expr_mentions(then_branch, subj) == 0 => 0,
        _ => return None,
    };
    consumed += match else_branch.as_deref() {
        Some(eb @ HirExpr { kind: HirExprKind::If { .. }, .. }) => {
            validate_scalar_if_expr(eb, subj, outer_local, None, is_tagged_optional)?
        }
        Some(eb) if count_expr_mentions(eb, subj) == 0 => 0,
        Some(_) => return None,
        None => 0,
    };
    Some(consumed)
}

fn validate_scalar_if_stmt(
    if_stmt: &HirStmt,
    subj: usize,
    outer_local: usize,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> Option<usize> {
    let HirStmt::If {
        condition,
        then_block,
        else_block,
        ..
    } = if_stmt
    else {
        return None;
    };
    let mut consumed = validate_scalar_arm_condition(condition, subj, outer_local, false, is_tagged_optional)?;
    consumed += validate_scalar_arm_stmts(then_block, subj, is_tagged_optional)?;
    consumed += match else_block.as_deref() {
        Some([next_if @ HirStmt::If { .. }]) => {
            validate_scalar_if_stmt(next_if, subj, outer_local, is_tagged_optional)?
        }
        Some(eb) if eb.iter().all(|s| count_mentions_stmt(s, subj) == 0) => 0,
        Some(_) => return None,
        None => 0,
    };
    Some(consumed)
}

fn scalar_subject_matches_block(
    body: &[HirStmt],
    expr: &HirExpr,
    local: usize,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> bool {
    let HirExprKind::Block(stmts) = &expr.kind else {
        return false;
    };
    if stmts.len() != 2 {
        return false;
    }
    let (
        HirStmt::Let {
            local_index: subj,
            ty: subj_ty,
            value: Some(init),
        },
        HirStmt::Expr(if_expr),
    ) = (&stmts[0], &stmts[1])
    else {
        return false;
    };
    if *subj == local
        || !matches!(init.kind, HirExprKind::Local(i) if i == local)
        || !is_tagged_optional(*subj_ty)
        || !is_tagged_optional(init.ty)
    {
        return false;
    }
    let is_coalesce_then = matches!(
        &if_expr.kind,
        HirExprKind::If { then_branch, .. }
            if matches!(&then_branch.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_unwrap_or_self")
    );
    let coalesce_ty = if is_coalesce_then {
        if expr.ty == TypeId::CHAR || !is_decoded_scalar_read_ty(expr.ty) {
            return false;
        }
        Some(expr.ty)
    } else {
        None
    };
    let Some(consumed) = validate_scalar_if_expr(if_expr, *subj, local, coalesce_ty, is_tagged_optional) else {
        return false;
    };
    let total_subj: usize = body.iter().map(|s| count_mentions_stmt(s, *subj)).sum();
    total_subj == consumed + 1
}

fn scalar_subject_matches_let_in(
    body: &[HirStmt],
    expr: &HirExpr,
    local: usize,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> bool {
    let HirExprKind::LetIn {
        local_idx: subj,
        value: init,
        body: if_expr,
    } = &expr.kind
    else {
        return false;
    };
    if *subj == local
        || !matches!(init.kind, HirExprKind::Local(i) if i == local)
        || !is_tagged_optional(init.ty)
    {
        return false;
    }
    let Some(consumed) = validate_scalar_if_expr(if_expr, *subj, local, None, is_tagged_optional) else {
        return false;
    };
    let total_subj: usize = body.iter().map(|s| count_mentions_stmt(s, *subj)).sum();
    total_subj == consumed + 1
}

fn scalar_subject_matches_stmt_pair(
    body: &[HirStmt],
    let_stmt: &HirStmt,
    if_stmt: &HirStmt,
    local: usize,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> bool {
    let (
        HirStmt::Let {
            local_index: subj,
            ty: subj_ty,
            value: Some(init),
        },
        HirStmt::If { .. },
    ) = (let_stmt, if_stmt)
    else {
        return false;
    };
    if *subj == local
        || !matches!(init.kind, HirExprKind::Local(i) if i == local)
        || !is_tagged_optional(*subj_ty)
        || !is_tagged_optional(init.ty)
    {
        return false;
    }
    let Some(consumed) = validate_scalar_if_stmt(if_stmt, *subj, local, is_tagged_optional) else {
        return false;
    };
    let total_subj: usize = body.iter().map(|s| count_mentions_stmt(s, *subj)).sum();
    total_subj == consumed + 1
}

/// Count every slot mention, including writes, captures, and bindings.
/// After the declaring Let, allow direct variant/unwrap/scalar-`unwrap_or`
/// reads, decoded `??` coalesce blocks, safe `if val`/`while val`/`match`
/// scalar payload reads, and writes of a fresh scalar Some, a literal None
/// (HIR nil / Option.None), or an `if`/`else`/`match` choosing between them. A
/// write through another place or an un-unboxed `ANY`-typed read cannot pass
/// this count. When the initialization has no `Some` arm (`require_some_write`),
/// require at least one `Some` write later.
fn scalar_option_local_is_private(
    func_return_type: TypeId,
    body: &[HirStmt],
    after_binding: &[HirStmt],
    local: usize,
    require_some_write: bool,
    fresh_scalar_options: &HashMap<String, TypeId>,
    is_tagged_optional: &dyn Fn(TypeId) -> bool,
) -> bool {
    let safe_unwrap_or_calls = collect_safe_scalar_unwrap_or_calls(func_return_type, body, after_binding, local);
    let mut reads = 0;
    visit_exprs(after_binding, &mut |expr| {
        let local_arg = |args: &[HirExpr]| {
            matches!(args.first().map(|arg| &arg.kind), Some(HirExprKind::Local(i)) if *i == local)
        };
        match &expr.kind {
            HirExprKind::BuiltinCall { name, args } => {
                let reads_option = VARIANT_TESTS.contains(&name.as_str())
                    || (name == "rt_unwrap_or_trap"
                        && args.len() == 1
                        && is_decoded_scalar_read_ty(expr.ty))
                    || (name == "rt_unwrap_or_self"
                        && args.len() == 1
                        && is_tagged_optional(args[0].ty)
                        && expr.ty != TypeId::CHAR
                        && is_decoded_scalar_read_ty(expr.ty));
                if reads_option && local_arg(args) {
                    reads += 1;
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if matches!(receiver.kind, HirExprKind::Local(i) if i == local) => {
                let reads_option = (args.is_empty()
                    && matches!(method.as_str(), "is_some" | "is_none"))
                    || (method == "unwrap_or"
                        && args.len() == 1
                        && safe_unwrap_or_calls.contains(&(expr as *const HirExpr)));
                if reads_option {
                    reads += 1;
                }
            }
            HirExprKind::Block(_) => {
                if scalar_subject_matches_block(body, expr, local, is_tagged_optional) {
                    reads += 1;
                }
            }
            HirExprKind::LetIn { .. } => {
                if scalar_subject_matches_let_in(body, expr, local, is_tagged_optional) {
                    reads += 1;
                }
            }
            _ => {}
        }
    });
    let mut assign_targets = 0;
    let mut some_writes = 0;
    visit_lists(after_binding, &mut |list| {
        for (idx, stmt) in list.iter().enumerate() {
            if let HirStmt::Assign { target, value } = stmt {
                if matches!(target.kind, HirExprKind::Local(i) if i == local) {
                    if let Some((s, _n)) = scalar_option_write_kind(value, fresh_scalar_options) {
                        assign_targets += 1;
                        some_writes += s;
                    }
                }
            } else if idx + 1 < list.len()
                && scalar_subject_matches_stmt_pair(body, stmt, &list[idx + 1], local, is_tagged_optional)
            {
                reads += 1;
            }
        }
    });
    let total_mentions: usize = body.iter().map(|stmt| count_mentions_stmt(stmt, local)).sum();
    total_mentions == reads + assign_targets + 1 && (!require_some_write || some_writes > 0)
}

/// True when the module defines a BODY for one of [`VARIANT_TESTS`].
///
/// Codegen binds a call by name to a source-defined body ahead of the runtime
/// symbol (cranelift `compile_call`, the `has_defined_local_function` branch),
/// and MIR carries no call origin, so every variant test lowering emits (and
/// the wrapped release's own `rt_enum_check_variant` gate) then runs the user
/// body, which may keep the box. The wrapped lanes trust those names to read
/// the box only, so such a module frees no wrapped value. Binding the runtime
/// first instead would break the modules that ARE the implementation
/// (`src/runtime/simple_core/core_values.spl`,
/// `src/os/kernel/arch/arm32/runtime_value_shims.spl`). Decided from the
/// functions themselves: an `extern fn` declaration is never a `HirFunction`
/// (it stays the runtime symbol), while a body is one even when an `extern fn`
/// of the same name sits beside it, and codegen binds that body. Todo 898 (c).
pub(crate) fn defines_variant_test_body(functions: &[HirFunction]) -> bool {
    functions.iter().any(|f| {
        VARIANT_TESTS
            .iter()
            .any(|t| f.name == *t || f.name.ends_with(&format!("__{t}")))
    })
}

#[derive(Clone, Copy)]
enum WrappedArmBody<'a> {
    Stmts(&'a [HirStmt]),
    Expr(&'a HirExpr),
}

struct WrappedPayloadBinding {
    local_index: usize,
    let_stmt: *const HirStmt,
    is_struct_payload: bool,
}

fn field_chain_root_local(e: &HirExpr) -> Option<usize> {
    let HirExprKind::FieldAccess { receiver, .. } = &e.kind else {
        return None;
    };
    let mut base: &HirExpr = receiver;
    while let HirExprKind::FieldAccess { receiver, .. } = &base.kind {
        base = receiver;
    }
    match base.kind {
        HirExprKind::Local(i) => Some(i),
        _ => None,
    }
}

fn collect_scalar_field_casts(body: WrappedArmBody<'_>, p: usize, out: &mut HashSet<*const HirExpr>) {
    fn walk(e: &HirExpr, p: usize, out: &mut HashSet<*const HirExpr>, recurse_blocks: bool) {
        if let HirExprKind::Cast { expr, .. } = &e.kind {
            if is_primitive_scalar(expr.ty) && is_primitive_scalar(e.ty) && field_chain_root_local(expr) == Some(p) {
                out.insert(e as *const HirExpr);
            }
        }
        match &e.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => return,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } if recurse_blocks => {
                visit_lists(stmts, &mut |list| {
                    for s in list {
                        for se in stmt_direct_exprs(s) {
                            walk(se, p, out, false);
                        }
                    }
                });
                return;
            }
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            walk(c, p, out, recurse_blocks);
        }
    }
    match body {
        WrappedArmBody::Stmts(stmts) => {
            visit_exprs(stmts, &mut |e| walk(e, p, out, false));
        }
        WrappedArmBody::Expr(expr) => walk(expr, p, out, true),
    }
}

fn stmts_safe_from_outer_reassign(
    stmts: &[HirStmt],
    outer_local: usize,
    payload_local: usize,
    in_loop: bool,
) -> bool {
    for (idx, stmt) in stmts.iter().enumerate() {
        if !super::array_move::stmts_assign_local(&stmts[idx..=idx], outer_local) {
            continue;
        }
        if in_loop {
            return false;
        }
        if stmts[idx + 1..]
            .iter()
            .any(|s| count_mentions_stmt(s, payload_local) > 0)
        {
            return false;
        }
        match stmt {
            HirStmt::Assign { target, value }
                if matches!(target.kind, HirExprKind::Local(i) if i == outer_local) =>
            {
                if super::array_move::expr_assigns_local(value, outer_local) {
                    return false;
                }
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                if super::array_move::expr_assigns_local(condition, outer_local) {
                    return false;
                }
                if !stmts_safe_from_outer_reassign(then_block, outer_local, payload_local, false) {
                    return false;
                }
                if let Some(eb) = else_block {
                    if !stmts_safe_from_outer_reassign(eb, outer_local, payload_local, false) {
                        return false;
                    }
                }
            }
            _ => return false,
        }
    }
    true
}

fn expr_safe_from_outer_reassign(expr: &HirExpr, outer_local: usize, payload_local: usize) -> bool {
    match &expr.kind {
        HirExprKind::Block(stmts) => stmts_safe_from_outer_reassign(stmts, outer_local, payload_local, false),
        _ => !super::array_move::expr_assigns_local(expr, outer_local),
    }
}

fn validate_wrapped_binding_init(
    init: &HirExpr,
    subj: usize,
    bind_ty: TypeId,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> Option<(usize, bool)> {
    if bind_ty == shape.payload && init.ty == shape.payload {
        if shape.is_option {
            let is_unwrap_or_self = matches!(
                &init.kind,
                HirExprKind::BuiltinCall { name, args }
                    if name == "rt_unwrap_or_self"
                        && args.len() == 1
                        && same_wrapped_type(local_ty, args[0].ty)
                        && matches!(args[0].kind, HirExprKind::Local(i) if i == subj)
            );
            if is_unwrap_or_self || is_local_builtin(init, "rt_enum_payload", subj) {
                return Some((1, true));
            }
            if is_dual_option_extract(init, subj, shape.payload, &|t| same_wrapped_type(local_ty, t)) {
                return Some((3, true));
            }
            return None;
        }
        if is_local_builtin(init, "rt_enum_payload", subj) {
            return Some((1, true));
        }
        return None;
    }
    if !shape.is_option
        && bind_ty == init.ty
        && is_local_builtin(init, "rt_enum_payload", subj)
        && (is_primitive_scalar(bind_ty) || (shape.err_gated && bind_ty == TypeId::STRING))
    {
        return Some((1, false));
    }
    None
}

fn split_wrapped_leading_bindings(
    stmts: &[HirStmt],
    subj: usize,
    outer_local: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> Option<(usize, Vec<WrappedPayloadBinding>)> {
    let mut consumed = 0usize;
    let mut bindings = Vec::new();
    let mut idx = 0usize;
    while idx < stmts.len() {
        if let HirStmt::Let {
            local_index,
            ty,
            value: Some(init),
        } = &stmts[idx]
        {
            if count_expr_mentions(init, subj) > 0 {
                if *local_index == subj
                    || *local_index == outer_local
                    || count_expr_mentions(init, *local_index) > 0
                {
                    return None;
                }
                let (c, is_struct_payload) =
                    validate_wrapped_binding_init(init, subj, *ty, local_ty, shape, same_wrapped_type)?;
                consumed += c;
                bindings.push(WrappedPayloadBinding {
                    local_index: *local_index,
                    let_stmt: &stmts[idx] as *const HirStmt,
                    is_struct_payload,
                });
                idx += 1;
                continue;
            }
        }
        break;
    }
    for stmt in &stmts[idx..] {
        if count_mentions_stmt(stmt, subj) > 0 {
            return None;
        }
    }
    Some((consumed, bindings))
}

fn validate_wrapped_payload_binding(
    func_body: &[HirStmt],
    guard_stmts: Option<&[HirStmt]>,
    then_arm: WrappedArmBody<'_>,
    outer_local: usize,
    b: &WrappedPayloadBinding,
) -> bool {
    let p = b.local_index;
    let total_p: usize = func_body.iter().map(|s| count_mentions_stmt(s, p)).sum();
    let guard_p: usize = guard_stmts.map_or(0, |gs| gs.iter().map(|s| count_mentions_stmt(s, p)).sum());
    let then_p: usize = match then_arm {
        WrappedArmBody::Stmts(ts) => ts.iter().map(|s| count_mentions_stmt(s, p)).sum(),
        WrappedArmBody::Expr(te) => count_expr_mentions(te, p),
    };
    if total_p != guard_p + then_p {
        return false;
    }
    let mut cast_exempt = HashSet::new();
    if let Some(gs) = guard_stmts {
        collect_scalar_field_casts(WrappedArmBody::Stmts(gs), p, &mut cast_exempt);
        let guard_ex = EscapeExempt {
            exprs: cast_exempt.clone(),
            let_stmt: Some(b.let_stmt),
        };
        if local_escapes_except(gs, p, &guard_ex)
            || super::array_move::stmts_assign_local(gs, p)
            || !mentions_are_scalar_field_reads(gs, p)
        {
            return false;
        }
    }
    collect_scalar_field_casts(then_arm, p, &mut cast_exempt);
    let then_ex = EscapeExempt {
        exprs: cast_exempt,
        let_stmt: guard_stmts.is_none().then_some(b.let_stmt),
    };
    match then_arm {
        WrappedArmBody::Stmts(ts) => {
            !local_escapes_except(ts, p, &then_ex)
                && !super::array_move::stmts_assign_local(ts, p)
                && mentions_are_scalar_field_reads(ts, p)
                && stmts_safe_from_outer_reassign(ts, outer_local, p, false)
        }
        WrappedArmBody::Expr(te) => {
            !super::array_move::expr_escapes_except(te, p, &then_ex)
                && !super::array_move::expr_assigns_local(te, p)
                && expr_mentions_scalar_except(te, p, &HashSet::new(), true)
                && expr_safe_from_outer_reassign(te, outer_local, p)
        }
    }
}

#[allow(clippy::type_complexity)]
fn validate_wrapped_arm_condition<'a>(
    cond: &'a HirExpr,
    subj: usize,
    outer_local: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> Option<(usize, Option<(&'a [HirStmt], Vec<WrappedPayloadBinding>)>)> {
    if let HirExprKind::If {
        condition: inner_cond,
        then_branch,
        else_branch: Some(else_b),
    } = &cond.kind
    {
        if matches!(else_b.kind, HirExprKind::Bool(false)) {
            if let HirExprKind::Block(guard_stmts) = &then_branch.kind {
                let mut consumed = validate_subject_condition_only(inner_cond, subj, outer_local, false, &|_| false)?;
                if super::array_move::stmts_assign_local(guard_stmts, outer_local) {
                    return None;
                }
                let (bind_consumed, bindings) = split_wrapped_leading_bindings(
                    guard_stmts,
                    subj,
                    outer_local,
                    local_ty,
                    shape,
                    same_wrapped_type,
                )?;
                consumed += bind_consumed;
                return Some((consumed, Some((guard_stmts, bindings))));
            }
        }
    }
    let consumed = validate_subject_condition_only(cond, subj, outer_local, false, &|_| false)?;
    Some((consumed, None))
}

#[allow(clippy::too_many_arguments)]
fn validate_wrapped_if_arm(
    body: &[HirStmt],
    condition: &HirExpr,
    then_arm: WrappedArmBody<'_>,
    subj: usize,
    outer_local: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> Option<usize> {
    let (mut consumed, guard) =
        validate_wrapped_arm_condition(condition, subj, outer_local, local_ty, shape, same_wrapped_type)?;
    let (guard_stmts, mut all_bindings) = match guard {
        Some((gs, bs)) => (Some(gs), bs),
        None => (None, Vec::new()),
    };
    let unwrapped_then = match then_arm {
        WrappedArmBody::Expr(HirExpr {
            kind: HirExprKind::Block(stmts),
            ..
        }) => WrappedArmBody::Stmts(stmts),
        other => other,
    };
    match unwrapped_then {
        WrappedArmBody::Stmts(ts) => {
            let (c, bs) =
                split_wrapped_leading_bindings(ts, subj, outer_local, local_ty, shape, same_wrapped_type)?;
            consumed += c;
            all_bindings.extend(bs);
        }
        WrappedArmBody::Expr(te) => {
            if count_expr_mentions(te, subj) != 0 {
                return None;
            }
        }
    }
    for b in &all_bindings {
        if b.is_struct_payload
            && !validate_wrapped_payload_binding(body, guard_stmts, unwrapped_then, outer_local, b)
        {
            return None;
        }
    }
    Some(consumed)
}

fn validate_wrapped_if_expr(
    body: &[HirStmt],
    if_expr: &HirExpr,
    subj: usize,
    outer_local: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> Option<usize> {
    let HirExprKind::If {
        condition,
        then_branch,
        else_branch,
    } = &if_expr.kind
    else {
        return None;
    };
    let mut consumed = validate_wrapped_if_arm(
        body,
        condition,
        WrappedArmBody::Expr(then_branch),
        subj,
        outer_local,
        local_ty,
        shape,
        same_wrapped_type,
    )?;
    consumed += match else_branch.as_deref() {
        Some(eb @ HirExpr { kind: HirExprKind::If { .. }, .. }) => {
            validate_wrapped_if_expr(body, eb, subj, outer_local, local_ty, shape, same_wrapped_type)?
        }
        Some(eb) if count_expr_mentions(eb, subj) == 0 => 0,
        Some(_) => return None,
        None => 0,
    };
    Some(consumed)
}

fn validate_wrapped_if_stmt(
    body: &[HirStmt],
    if_stmt: &HirStmt,
    subj: usize,
    outer_local: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> Option<usize> {
    let HirStmt::If {
        condition,
        then_block,
        else_block,
        ..
    } = if_stmt
    else {
        return None;
    };
    let mut consumed = validate_wrapped_if_arm(
        body,
        condition,
        WrappedArmBody::Stmts(then_block),
        subj,
        outer_local,
        local_ty,
        shape,
        same_wrapped_type,
    )?;
    consumed += match else_block.as_deref() {
        Some([next_if @ HirStmt::If { .. }]) => {
            validate_wrapped_if_stmt(body, next_if, subj, outer_local, local_ty, shape, same_wrapped_type)?
        }
        Some(eb) if eb.iter().all(|s| count_mentions_stmt(s, subj) == 0) => 0,
        Some(_) => return None,
        None => 0,
    };
    Some(consumed)
}

fn wrapped_subject_reads(
    body: &[HirStmt],
    l: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> HashSet<*const HirExpr> {
    let mut out = HashSet::new();
    visit_exprs(body, &mut |expr| match &expr.kind {
        HirExprKind::Block(stmts) if stmts.len() == 2 => {
            let (
                HirStmt::Let {
                    local_index: subj,
                    ty: subj_ty,
                    value: Some(init),
                },
                HirStmt::Expr(if_expr),
            ) = (&stmts[0], &stmts[1])
            else {
                return;
            };
            if *subj == l
                || !matches!(init.kind, HirExprKind::Local(i) if i == l)
                || !same_wrapped_type(local_ty, *subj_ty)
                || !same_wrapped_type(local_ty, init.ty)
            {
                return;
            }
            if let Some(consumed) =
                validate_wrapped_if_expr(body, if_expr, *subj, l, local_ty, shape, same_wrapped_type)
            {
                let total_subj: usize = body.iter().map(|s| count_mentions_stmt(s, *subj)).sum();
                if total_subj == consumed + 1 {
                    out.insert(init as *const HirExpr);
                }
            }
        }
        HirExprKind::LetIn {
            local_idx: subj,
            value: init,
            body: if_expr,
        } => {
            if *subj == l
                || !matches!(init.kind, HirExprKind::Local(i) if i == l)
                || !same_wrapped_type(local_ty, init.ty)
            {
                return;
            }
            if let Some(consumed) =
                validate_wrapped_if_expr(body, if_expr, *subj, l, local_ty, shape, same_wrapped_type)
            {
                let total_subj: usize = body.iter().map(|s| count_mentions_stmt(s, *subj)).sum();
                if total_subj == consumed + 1 {
                    out.insert(&**init as *const HirExpr);
                }
            }
        }
        _ => {}
    });
    visit_lists(body, &mut |list| {
        // `if l.is_some():` / the code after `if l.is_none(): return` reads `l`
        // through a name bound straight to its payload (`narrow_optional_local`).
        for (idx, stmt) in list.iter().enumerate() {
            let HirStmt::Let {
                local_index,
                ty,
                value: Some(init),
            } = stmt
            else {
                continue;
            };
            let HirExprKind::BuiltinCall { args, .. } = &init.kind else {
                continue;
            };
            if *local_index == l
                || validate_wrapped_binding_init(init, l, *ty, local_ty, shape, same_wrapped_type) != Some((1, true))
            {
                continue;
            }
            let binding = WrappedPayloadBinding {
                local_index: *local_index,
                let_stmt: stmt as *const HirStmt,
                is_struct_payload: true,
            };
            if validate_wrapped_payload_binding(body, None, WrappedArmBody::Stmts(&list[idx..]), l, &binding) {
                out.insert(&args[0] as *const HirExpr);
            }
        }
        for idx in 0..list.len().saturating_sub(1) {
            let (
                HirStmt::Let {
                    local_index: subj,
                    ty: subj_ty,
                    value: Some(init),
                },
                if_stmt @ HirStmt::If { .. },
            ) = (&list[idx], &list[idx + 1])
            else {
                continue;
            };
            if *subj == l
                || !matches!(init.kind, HirExprKind::Local(i) if i == l)
                || !same_wrapped_type(local_ty, *subj_ty)
                || !same_wrapped_type(local_ty, init.ty)
            {
                continue;
            }
            if let Some(consumed) =
                validate_wrapped_if_stmt(body, if_stmt, *subj, l, local_ty, shape, same_wrapped_type)
            {
                let total_subj: usize = body.iter().map(|s| count_mentions_stmt(s, *subj)).sum();
                if total_subj == consumed + 1 {
                    out.insert(init as *const HirExpr);
                }
            }
        }
    });
    out
}

/// Mentions of the wrapped local `l` that neither keep the wrapper nor hand
/// out its payload block: the argument of a variant test, the argument of a
/// `.unwrap()` (`rt_unwrap_or_trap`) that is the root of a field chain, a
/// cast of such a field chain (a field VALUE, never the block's address), and
/// validated `if val` / `while val` / `match` subject reads whose payload
/// binding only performs safe non-escaping scalar field reads.
/// Every other mention stays an escape for `local_escapes_except`.
fn wrapped_read_exempt_with_subjects(
    body: &[HirStmt],
    l: usize,
    local_ty: TypeId,
    shape: Option<WrappedStruct>,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
) -> (HashSet<*const HirExpr>, HashSet<*const HirExpr>) {
    fn unwrap_of_local(e: &HirExpr, l: usize) -> Option<&HirExpr> {
        match &e.kind {
            HirExprKind::BuiltinCall { name, args } if name == "rt_unwrap_or_trap" && args.len() == 1 => {
                matches!(args[0].kind, HirExprKind::Local(i) if i == l).then_some(&args[0])
            }
            _ => None,
        }
    }
    /// The `Local(l)` under `x.unwrap().f1...fn` (at least one field).
    fn chain_local(e: &HirExpr, l: usize) -> Option<&HirExpr> {
        let HirExprKind::FieldAccess { receiver, .. } = &e.kind else {
            return None;
        };
        let mut base: &HirExpr = receiver;
        while let HirExprKind::FieldAccess { receiver, .. } = &base.kind {
            base = receiver;
        }
        unwrap_of_local(base, l)
    }
    fn walk(e: &HirExpr, l: usize, out: &mut HashSet<*const HirExpr>) {
        match &e.kind {
            HirExprKind::BuiltinCall { name, args }
                if VARIANT_TESTS.contains(&name.as_str())
                    && matches!(args.first().map(|a| &a.kind), Some(HirExprKind::Local(i)) if *i == l) =>
            {
                out.insert(&args[0] as *const HirExpr);
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty()
                && matches!(method.as_str(), "is_some" | "is_none" | "is_ok" | "is_err")
                && matches!(receiver.kind, HirExprKind::Local(i) if i == l) =>
            {
                out.insert(&**receiver as *const HirExpr);
            }
            HirExprKind::FieldAccess { .. } => {
                if let Some(local) = chain_local(e, l) {
                    out.insert(local as *const HirExpr);
                }
            }
            HirExprKind::Cast { expr, .. } if is_primitive_scalar(expr.ty) && chain_local(expr, l).is_some() => {
                out.insert(e as *const HirExpr);
            }
            // A deferred body may outlive the frame: its mentions stay escapes.
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => return,
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            walk(c, l, out);
        }
    }
    let mut out = HashSet::new();
    visit_lists(body, &mut |list| {
        for stmt in list {
            for e in stmt_direct_exprs(stmt) {
                walk(e, l, &mut out);
            }
        }
    });
    let subject_reads = match shape {
        Some(s) => wrapped_subject_reads(body, l, local_ty, s, same_wrapped_type),
        None => HashSet::new(),
    };
    out.extend(subject_reads.iter().copied());
    (out, subject_reads)
}

/// An inner value-struct field block freed with the block that holds it:
/// word `index` of the owner, of type `ty`, and the blocks `nested` below it,
/// freed first (`emit_guarded_struct_free_with_inner`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct InnerFree {
    pub index: usize,
    pub ty: TypeId,
    pub nested: Vec<InnerFree>,
}

/// The fields listed in both `a` and `b`, and below each the sub-fields
/// listed in both.
pub(crate) fn intersect_inner(a: &[InnerFree], b: &[InnerFree]) -> Vec<InnerFree> {
    a.iter()
        .filter_map(|x| {
            b.iter().find(|y| y.index == x.index && y.ty == x.ty).map(|y| InnerFree {
                index: x.index,
                ty: x.ty,
                nested: intersect_inner(&x.nested, &y.nested),
            })
        })
        .collect()
}

/// Fields of a struct literal whose initializer is itself an inline struct
/// literal of exactly the field's value-struct type, and below each the same
/// for that literal's own fields. Such a block is built in place
/// (`is_inline_struct_literal_block`) or, failing that, snapshotted by a deep
/// site-F copy: either way only the enclosing block holds it.
pub(crate) fn literal_inner_fields(fields: &[HirExpr], value_struct: &dyn Fn(TypeId) -> bool) -> Vec<InnerFree> {
    fields
        .iter()
        .enumerate()
        .filter_map(|(index, f)| match &f.kind {
            HirExprKind::StructInit { ty, fields: sub } if *ty == f.ty && value_struct(f.ty) => Some(InnerFree {
                index,
                ty: f.ty,
                nested: literal_inner_fields(sub, value_struct),
            }),
            _ => None,
        })
        .collect()
}

/// Inner value-struct fields of a `fresh` callee's result that only the
/// result block holds: every result leaf of every definition is a struct
/// literal written directly as the result (never a local, so nothing in the
/// callee can have read the inner block out), and field `i` of each is itself
/// an inline struct literal of a value-struct type (`value_struct`, the site-F
/// copy gate: `lower_struct_init_expr` snapshots it into a block of its own,
/// and the literal it copies has no other holder). Every level of inline
/// literal is listed ([`literal_inner_fields`]); a relay leaf lists the
/// entry copy's deep-copied fields at every level.
pub(crate) fn compute_fresh_inner_fields(
    functions: &[HirFunction],
    fresh: &HashMap<String, TypeId>,
    value_struct: &dyn Fn(TypeId) -> bool,
    entry_copy_inner: &dyn Fn(TypeId) -> Vec<InnerFree>,
    wrapped: Option<&dyn Fn(TypeId) -> Option<WrappedStruct>>,
) -> HashMap<String, Vec<InnerFree>> {
    let mut out: HashMap<String, Vec<InnerFree>> = HashMap::new();
    let mut rejected: HashSet<String> = HashSet::new();
    for def in functions {
        let Some(&ret) = fresh.get(def.name.as_str()) else {
            continue;
        };
        if rejected.contains(&def.name) {
            continue;
        }
        // Wrapped lane: `fresh` maps to the `Result`/`Option` type; the leaves
        // examined are the `Ok(p)`/`Some(p)` payloads (`Err`/`None` leaves are
        // scalar/nil and carry no inner block), typed as the payload struct.
        let ret = match wrapped {
            Some(w) => match w(ret) {
                Some(shape) => shape.payload,
                None => continue,
            },
            None => ret,
        };
        let fields = return_leaves(&def.body).and_then(|leaves| {
            let leaves: Vec<&HirExpr> = if wrapped.is_some() {
                leaves
                    .into_iter()
                    .filter_map(|l| match wrapper_ctor(l) {
                        Some(("Ok" | "Some", [x])) => Some(x),
                        _ => None,
                    })
                    .collect()
            } else {
                leaves
            };
            if leaves.is_empty() {
                return None;
            }
            let mut common: Option<Vec<InnerFree>> = None;
            let leaf_ptrs: HashSet<*const HirExpr> = leaves.iter().map(|l| *l as *const HirExpr).collect();
            for leaf in leaves {
                // Relay shape: the leaf is a by-value parameter. `fresh` already
                // proved it receives the site-J entry copy (kept, deep-copying
                // every value-struct field into a block of its own), and the
                // copy escapes only as this result. The deep-copied inner
                // blocks are then solely held by the result block provided
                // nothing in the body reads one out or overwrites the slot:
                // every other mention must be a scalar field chain.
                if let HirExprKind::Local(idx) = &leaf.kind {
                    if *idx < def.params.len()
                        && def.params[*idx].ty == ret
                        && mentions_scalar_except(&def.body, *idx, &leaf_ptrs)
                    {
                        let here = entry_copy_inner(ret);
                        common = Some(match common {
                            None => here,
                            Some(c) => intersect_inner(&c, &here),
                        });
                        continue;
                    }
                    return None;
                }
                let HirExprKind::StructInit { ty, fields } = &leaf.kind else {
                    return None;
                };
                if *ty != ret {
                    return None;
                }
                let here = literal_inner_fields(fields, value_struct);
                common = Some(match common {
                    None => here,
                    Some(c) => intersect_inner(&c, &here),
                });
            }
            common
        });
        match fields {
            Some(f) if !f.is_empty() => {
                // Overloads under one name must all agree.
                let entry = out.entry(def.name.clone()).or_insert_with(|| f.clone());
                *entry = intersect_inner(entry, &f);
                if entry.is_empty() {
                    out.remove(&def.name);
                    rejected.insert(def.name.clone());
                }
            }
            _ => {
                out.remove(&def.name);
                rejected.insert(def.name.clone());
            }
        }
    }
    out
}

#[derive(Debug, Clone)]
enum WrappedInnerSource {
    Callee(String),
    Inline(Vec<InnerFree>),
}

struct WrappedPrivacy {
    assign_targets: HashSet<*const HirExpr>,
    inner_sources: Vec<WrappedInnerSource>,
}

/// Collect fresh wrapped payload sources across an initializer or reassignment RHS
/// (`fresh_wrapped_call(...)`, direct `Some`/`Option.Some`/`Ok`/`Result.Ok` over a
/// fresh-struct call or struct literal, `Err`/`Result.Err`, `None` for `Option`,
/// or `if`/`else` / `match` (`LetIn`) / tail-expression block arms whose every leaf
/// is one of those). Returns `None` if any arm is unproven, missing an `else` arm,
/// or has a mismatched wrapper/payload type.
#[allow(clippy::too_many_arguments)]
fn wrapped_expr_sources(
    e: &HirExpr,
    local_ty: TypeId,
    shape: WrappedStruct,
    wrapped: &HashMap<String, TypeId>,
    fresh: &HashMap<String, TypeId>,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
    wrapped_expr_type_ok: &dyn Fn(TypeId, bool, TypeId) -> bool,
    literal_value_struct: &dyn Fn(TypeId) -> bool,
    inner_sources: &mut Vec<WrappedInnerSource>,
) -> Option<usize> {
    if let Some(name) = fresh_call_name(e, wrapped).filter(|_| same_wrapped_type(local_ty, e.ty)) {
        inner_sources.push(WrappedInnerSource::Callee(name.to_string()));
        return Some(1);
    }
    if shape.is_option && is_direct_scalar_none(e) {
        return Some(0);
    }
    if is_match_exhausted_panic(e) {
        return Some(0);
    }
    if let Some((ctor, args)) = wrapper_ctor(e) {
        if !wrapped_expr_type_ok(local_ty, shape.is_option, e.ty) {
            return None;
        }
        match (ctor, args) {
            ("Some", [payload]) if shape.is_option && payload.ty == shape.payload => {
                if let Some(name) = fresh_call_name(payload, fresh) {
                    inner_sources.push(WrappedInnerSource::Callee(name.to_string()));
                    return Some(1);
                }
                if let HirExprKind::StructInit { ty, fields } = &payload.kind {
                    if *ty == shape.payload && literal_value_struct(*ty) {
                        inner_sources.push(WrappedInnerSource::Inline(literal_inner_fields(
                            fields,
                            literal_value_struct,
                        )));
                        return Some(1);
                    }
                }
                return None;
            }
            ("Ok", [payload]) if !shape.is_option && payload.ty == shape.payload => {
                if let Some(name) = fresh_call_name(payload, fresh) {
                    inner_sources.push(WrappedInnerSource::Callee(name.to_string()));
                    return Some(1);
                }
                if let HirExprKind::StructInit { ty, fields } = &payload.kind {
                    if *ty == shape.payload && literal_value_struct(*ty) {
                        inner_sources.push(WrappedInnerSource::Inline(literal_inner_fields(
                            fields,
                            literal_value_struct,
                        )));
                        return Some(1);
                    }
                }
                return None;
            }
            ("Err", [err_arg]) if !shape.is_option && (shape.err_gated || scalar_payload(err_arg.ty)) => {
                return Some(0);
            }
            _ => return None,
        }
    }
    let ty_ok = wrapped_expr_type_ok(local_ty, shape.is_option, e.ty) || (shape.is_option && e.ty == TypeId::NIL);
    match &e.kind {
        HirExprKind::If {
            then_branch,
            else_branch: Some(else_branch),
            ..
        } if ty_ok => {
            let saved = inner_sources.len();
            let then_fresh = wrapped_expr_sources(
                then_branch,
                local_ty,
                shape,
                wrapped,
                fresh,
                same_wrapped_type,
                wrapped_expr_type_ok,
                literal_value_struct,
                inner_sources,
            )?;
            let Some(else_fresh) = wrapped_expr_sources(
                else_branch,
                local_ty,
                shape,
                wrapped,
                fresh,
                same_wrapped_type,
                wrapped_expr_type_ok,
                literal_value_struct,
                inner_sources,
            ) else {
                inner_sources.truncate(saved);
                return None;
            };
            Some(then_fresh + else_fresh)
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } if ty_ok => {
            let Some(HirStmt::Expr(tail)) = stmts.last() else {
                return None;
            };
            wrapped_expr_sources(
                tail,
                local_ty,
                shape,
                wrapped,
                fresh,
                same_wrapped_type,
                wrapped_expr_type_ok,
                literal_value_struct,
                inner_sources,
            )
        }
        HirExprKind::LetIn { body, .. } if ty_ok => wrapped_expr_sources(
            body,
            local_ty,
            shape,
            wrapped,
            fresh,
            same_wrapped_type,
            wrapped_expr_type_ok,
            literal_value_struct,
            inner_sources,
        ),
        _ => None,
    }
}

/// Collect direct reassignments to a wrapped local (`r = fresh_call(..)`,
/// direct `Some`/`Option.Some`/`Ok`/`Result.Ok`/`Err`/`Result.Err`, `r = None`
/// for `Option<Struct>`, or conditionals/`match` over those).
/// Any other assignment shape or a `None`/`Err`-only wrapper with zero fresh
/// writes is rejected.
#[allow(clippy::too_many_arguments)]
fn wrapped_local_privacy(
    after_binding: &[HirStmt],
    local: usize,
    local_ty: TypeId,
    shape: WrappedStruct,
    wrapped: &HashMap<String, TypeId>,
    fresh: &HashMap<String, TypeId>,
    same_wrapped_type: &dyn Fn(TypeId, TypeId) -> bool,
    wrapped_expr_type_ok: &dyn Fn(TypeId, bool, TypeId) -> bool,
    literal_value_struct: &dyn Fn(TypeId) -> bool,
    mut inner_sources: Vec<WrappedInnerSource>,
    mut fresh_writes: usize,
) -> Option<WrappedPrivacy> {
    let mut assign_targets = HashSet::new();
    let mut has_unsupported_assign = false;
    visit_lists(after_binding, &mut |list| {
        for stmt in list {
            if let HirStmt::Assign { target, value } = stmt {
                if matches!(target.kind, HirExprKind::Local(idx) if idx == local) {
                    if let Some(added_fresh) = wrapped_expr_sources(
                        value,
                        local_ty,
                        shape,
                        wrapped,
                        fresh,
                        same_wrapped_type,
                        wrapped_expr_type_ok,
                        literal_value_struct,
                        &mut inner_sources,
                    ) {
                        assign_targets.insert(target as *const HirExpr);
                        fresh_writes += added_fresh;
                    } else {
                        has_unsupported_assign = true;
                    }
                }
            }
        }
    });
    if has_unsupported_assign || fresh_writes == 0 {
        return None;
    }
    Some(WrappedPrivacy {
        assign_targets,
        inner_sources,
    })
}

/// Wrapped-local counterpart of [`mentions_are_scalar_field_reads`]: every
/// mention of `l` is a variant test argument, an admitted reassignment target,
/// a validated `if val`/`while val`/`match` subject read, or the root of a
/// `l.unwrap().f1...fn` chain ending in a primitive scalar, so no mention hands
/// out the payload's inner block.
pub(super) fn wrapped_mentions_are_scalar_reads(
    body: &[HirStmt],
    l: usize,
    assign_targets: &HashSet<*const HirExpr>,
    subject_reads: &HashSet<*const HirExpr>,
) -> bool {
    fn is_unwrap(e: &HirExpr, l: usize) -> bool {
        matches!(&e.kind, HirExprKind::BuiltinCall { name, args }
            if name == "rt_unwrap_or_trap" && args.len() == 1 && matches!(args[0].kind, HirExprKind::Local(i) if i == l))
    }
    fn ok(
        e: &HirExpr,
        l: usize,
        assign_targets: &HashSet<*const HirExpr>,
        subject_reads: &HashSet<*const HirExpr>,
    ) -> bool {
        if assign_targets.contains(&(e as *const HirExpr)) || subject_reads.contains(&(e as *const HirExpr)) {
            return true;
        }
        match &e.kind {
            HirExprKind::BuiltinCall { name, args }
                if VARIANT_TESTS.contains(&name.as_str())
                    && matches!(args.first().map(|a| &a.kind), Some(HirExprKind::Local(i)) if *i == l) =>
            {
                args[1..].iter().all(|c| ok(c, l, assign_targets, subject_reads))
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty()
                && matches!(method.as_str(), "is_some" | "is_none" | "is_ok" | "is_err")
                && matches!(receiver.kind, HirExprKind::Local(i) if i == l) =>
            {
                true
            }
            HirExprKind::FieldAccess { receiver, .. } => {
                let mut base: &HirExpr = receiver;
                while let HirExprKind::FieldAccess { receiver, .. } = &base.kind {
                    base = receiver;
                }
                if is_unwrap(base, l) {
                    is_primitive_scalar(e.ty)
                } else {
                    let mut children = Vec::new();
                    expr_children(e, &mut children);
                    children
                        .into_iter()
                        .all(|c| ok(c, l, assign_targets, subject_reads))
                }
            }
            HirExprKind::Local(i) if *i == l => false,
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .all(|c| ok(c, l, assign_targets, subject_reads))
            }
        }
    }
    let mut all = true;
    visit_lists(body, &mut |list| {
        for stmt in list {
            for e in stmt_direct_exprs(stmt) {
                all &= ok(e, l, assign_targets, subject_reads);
            }
        }
    });
    all
}

/// Every mention of local `l` in `body` is a field chain rooted at `l` whose
/// value is a primitive scalar (`r.inner.v`, `r.length`): no mention hands
/// out the inner block (`r.inner`, `r.inner.method()`, `take(r.inner)`), so
/// freeing it with the outer block cannot dangle anything. A `Let` binding of
/// `l` is not an expression mention.
pub(super) fn mentions_are_scalar_field_reads(body: &[HirStmt], l: usize) -> bool {
    mentions_scalar_except(body, l, &HashSet::new())
}

/// Like [`mentions_are_scalar_field_reads`], also admitting field chains
/// ending in immutable `text` (`TypeId::STRING`). `returned_struct_free` only
/// frees outer and nested value-struct `rt_alloc` blocks (never `text`
/// fields), so a closure that only reads scalar or `text` fields from its
/// parameter never retains any block that the caller's release will free.
pub(super) fn mentions_are_scalar_or_text_field_reads(body: &[HirStmt], l: usize) -> bool {
    mentions_scalar_except_with(body, l, &HashSet::new(), true)
}

/// True when `for`-loop entry-snapshot struct elements bound to `l` cannot
/// escape `body` (or `invariants`), so freeing each copied outer block and its
/// deep-copied nested value-struct blocks at loop exit / `break` / `return` /
/// example exit is memory-safe:
/// 1. Every direct mention in `body` (and `invariants`) is a scalar or `text`
///    field chain rooted at `l` (`mentions_are_scalar_or_text_field_reads`).
/// 2. No `&` reference expression takes the address of `l` or any of its fields.
/// 3. No outlined body (`Lambda`, `GeneratorCreate`, `FutureCreate`,
///    `ActorSpawn`) mentions `l` anywhere (including inside nested blocks),
///    preventing a closure/actor/future from outliving the loop and UAF-ing `l`.
pub(super) fn for_body_keeps_snapshot_elements_local(
    body: &[HirStmt],
    invariants: &[crate::hir::HirContractClause],
    l: usize,
) -> bool {
    if !mentions_are_scalar_or_text_field_reads(body, l) {
        return false;
    }
    let empty_exempt = HashSet::new();
    for inv in invariants {
        if !expr_mentions_scalar_except_with(&inv.condition, l, &empty_exempt, true, true) {
            return false;
        }
        if expr_has_ref_or_outlined_mention(&inv.condition, l, false) {
            return false;
        }
    }
    !stmts_have_ref_or_outlined_mention(body, l, false)
}

fn stmts_have_ref_or_outlined_mention(stmts: &[HirStmt], l: usize, in_outlined: bool) -> bool {
    for stmt in stmts {
        for e in stmt_direct_exprs(stmt) {
            if expr_has_ref_or_outlined_mention(e, l, in_outlined) {
                return true;
            }
        }
        for list in super::array_move::child_stmt_lists(stmt) {
            if stmts_have_ref_or_outlined_mention(list, l, in_outlined) {
                return true;
            }
        }
    }
    false
}

fn expr_has_ref_or_outlined_mention(e: &HirExpr, l: usize, in_outlined: bool) -> bool {
    match &e.kind {
        HirExprKind::Local(i) if *i == l => in_outlined,
        HirExprKind::Ref(inner) => expr_has_ref_or_outlined_mention(inner, l, true),
        HirExprKind::Lambda { body, .. }
        | HirExprKind::GeneratorCreate { body }
        | HirExprKind::FutureCreate { body }
        | HirExprKind::ActorSpawn { body } => expr_has_ref_or_outlined_mention(body, l, true),
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_have_ref_or_outlined_mention(stmts, l, in_outlined)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .any(|c| expr_has_ref_or_outlined_mention(c, l, in_outlined))
        }
    }
}

fn expr_mentions_scalar_except(
    e: &HirExpr,
    l: usize,
    exempt: &HashSet<*const HirExpr>,
    recurse_blocks: bool,
) -> bool {
    expr_mentions_scalar_except_with(e, l, exempt, recurse_blocks, false)
}

fn expr_mentions_scalar_except_with(
    e: &HirExpr,
    l: usize,
    exempt: &HashSet<*const HirExpr>,
    recurse_blocks: bool,
    allow_text: bool,
) -> bool {
    if exempt.contains(&(e as *const HirExpr)) {
        return true;
    }
    match &e.kind {
        HirExprKind::FieldAccess { .. } if field_chain_root_local(e) == Some(l) => {
            is_primitive_scalar(e.ty) || (allow_text && e.ty == TypeId::STRING)
        }
        HirExprKind::Local(i) if *i == l => false,
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } if recurse_blocks => {
            mentions_scalar_except_with(stmts, l, exempt, allow_text)
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children
                .into_iter()
                .all(|c| expr_mentions_scalar_except_with(c, l, exempt, recurse_blocks, allow_text))
        }
    }
}

/// [`mentions_are_scalar_field_reads`] with the expressions in `exempt`
/// (the result leaves handing the block out) not counted as mentions.
pub(super) fn mentions_scalar_except(body: &[HirStmt], l: usize, exempt: &HashSet<*const HirExpr>) -> bool {
    mentions_scalar_except_with(body, l, exempt, false)
}

fn mentions_scalar_except_with(
    body: &[HirStmt],
    l: usize,
    exempt: &HashSet<*const HirExpr>,
    allow_text: bool,
) -> bool {
    let mut all = true;
    visit_lists(body, &mut |list| {
        for stmt in list {
            for e in stmt_direct_exprs(stmt) {
                all &= expr_mentions_scalar_except_with(e, l, exempt, false, allow_text);
            }
        }
    });
    all
}

/// Array-literal elements that may MOVE a by-value struct parameter's entry
/// copy instead of snapshotting it again.
///
/// `fn pairc(x: Memo) -> [Memo]: [x, x]` needs two distinct blocks. The entry
/// copy of `x` is already a private block, so the first `x` is snapshotted and
/// the LAST one hands the entry copy itself to the array. That is only sound
/// when nothing else can read the entry copy afterwards: the literal is a
/// return leaf (not in a loop, nothing runs after it), every mention of the
/// parameter in the whole body is inside this literal, the last mentioning
/// element is the bare parameter, and no closure, generator, future, actor or
/// `defer` could hold the parameter. The bare mention is an escape for
/// [`param_copy_exit_plan`], so the exit free never releases the moved block.
pub(super) fn array_literal_param_moves(
    def: &HirFunction,
    keeps_entry_copy: &dyn Fn(usize) -> bool,
) -> HashSet<*const HirExpr> {
    let mut moves = HashSet::new();
    let Some(leaves) = super::array_move::return_leaves(&def.body) else {
        return moves;
    };
    fn has_deferred_expr(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => true,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(has_deferred_stmt)
            }
            HirExprKind::LetIn { value, body, .. } => {
                has_deferred_expr(value) || has_deferred_expr(body)
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(has_deferred_expr)
            }
        }
    }
    fn has_deferred_stmt(stmt: &HirStmt) -> bool {
        match stmt {
            HirStmt::Defer { .. } => true,
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                has_deferred_expr(condition)
                    || then_block.iter().any(has_deferred_stmt)
                    || else_block
                        .as_ref()
                        .is_some_and(|b| b.iter().any(has_deferred_stmt))
            }
            HirStmt::While {
                condition,
                invariants,
                body,
                ..
            } => {
                has_deferred_expr(condition)
                    || invariants.iter().any(|c| has_deferred_expr(&c.condition))
                    || body.iter().any(has_deferred_stmt)
            }
            HirStmt::Loop { body, .. } => body.iter().any(has_deferred_stmt),
            HirStmt::For {
                iterable,
                invariants,
                body,
                ..
            } => {
                has_deferred_expr(iterable)
                    || invariants.iter().any(|c| has_deferred_expr(&c.condition))
                    || body.iter().any(has_deferred_stmt)
            }
            _ => stmt_direct_exprs(stmt).into_iter().any(has_deferred_expr),
        }
    }
    let deferred_body = def.has_suspension || def.body.iter().any(has_deferred_stmt);
    if deferred_body {
        return moves;
    }
    fn count(e: &HirExpr, i: usize, n: &mut usize) {
        let mut uses = Vec::new();
        super::array_move::collect_local_uses_expr(e, &mut uses);
        *n += uses.into_iter().filter(|&idx| idx == i).count();
    }
    for leaf in leaves {
        let HirExprKind::Array(elems) = &leaf.kind else {
            continue;
        };
        for (i, p) in def.params.iter().enumerate() {
            if !keeps_entry_copy(i) || elems.len() > 64 {
                continue;
            }
            let mut in_literal = 0;
            for el in elems {
                count(el, i, &mut in_literal);
            }
            let in_body: usize = def.body.iter().map(|s| count_mentions_stmt(s, i)).sum();
            let last = elems.iter().rposition(|el| {
                let mut n = 0;
                count(el, i, &mut n);
                n > 0
            });
            if in_literal == 0 || in_literal != in_body {
                continue;
            }
            if let Some(last) = last {
                let el = &elems[last];
                if matches!(el.kind, HirExprKind::Local(idx) if idx == i) && el.ty == p.ty {
                    moves.insert(el as *const HirExpr);
                }
            }
        }
    }
    moves
}

/// Closure calls whose call-site snapshot of a value-struct argument dies with
/// the call (`val f = \x: x.length; f(b)`): the callee is a local bound by one
/// `Let` to a lambda and every other mention of it is the callee of a call
/// (never reassigned, passed, stored or captured, so the lambda is the only
/// code `f(..)` can run); the lambda's parameter at the position is only read
/// through scalar field chains and never escapes, so whatever the call yields
/// (a scalar or a fresh struct) cannot hold it. Anything else keeps the
/// snapshot (the documented +1 block per call).
///
/// Returns the closures of that shape whose body is exactly one parameter
/// (`\x: x`): local -> parameter position. Their result IS the snapshot, which
/// the caller then owns (`closure_result_calls`).
fn plan_closure_snapshot_frees(func: &HirFunction, out: &mut HashMap<usize, Vec<usize>>) -> HashMap<usize, usize> {
    let mut identity = HashMap::new();
    let mut lambdas: HashMap<usize, &HirExpr> = HashMap::new();
    visit_lists(&func.body, &mut |list| {
        for stmt in list {
            if let HirStmt::Let {
                local_index,
                value: Some(v),
                ..
            } = stmt
            {
                if matches!(v.kind, HirExprKind::Lambda { .. }) {
                    lambdas.insert(*local_index, v);
                }
            }
        }
    });
    if lambdas.is_empty() {
        return identity;
    }
    let mut sites: HashMap<usize, Vec<&HirExpr>> = HashMap::new();
    visit_exprs(&func.body, &mut |e| {
        if let HirExprKind::Call { func: callee, .. } = &e.kind {
            if let HirExprKind::Local(f) = &callee.kind {
                if lambdas.contains_key(f) {
                    sites.entry(*f).or_default().push(e);
                }
            }
        }
    });
    for (f, calls) in sites {
        let mentions: usize = func.body.iter().map(|s| count_mentions_stmt(s, f)).sum();
        // The binding `Let` plus exactly one callee mention per call site.
        if mentions != 1 + calls.len() {
            continue;
        }
        let HirExprKind::Lambda {
            param_local_indices,
            body,
            ..
        } = &lambdas[&f].kind
        else {
            continue;
        };
        let lambda_body = [HirStmt::Expr((**body).clone())];
        let readonly: Vec<bool> = param_local_indices
            .iter()
            .map(|p| {
                !local_escapes_except(&lambda_body, *p, &EscapeExempt::default())
                    && mentions_are_scalar_or_text_field_reads(&lambda_body, *p)
            })
            .collect();
        if let HirExprKind::Local(p) = &body.kind {
            if let Some(k) = param_local_indices.iter().position(|q| q == p) {
                identity.insert(f, k);
            }
        }
        for call in calls {
            let HirExprKind::Call { func: callee, args } = &call.kind else {
                continue;
            };
            if args.len() != readonly.len() {
                continue;
            }
            let positions: Vec<usize> = (0..args.len()).filter(|i| readonly[*i]).collect();
            if !positions.is_empty() {
                out.insert(&**callee as *const HirExpr as usize, positions);
            }
        }
    }
    identity
}

/// An owned `[T]` / `[[T]]` field of a struct block that only the struct holds,
/// freed before the struct's `rt_alloc` block is freed (Stage S5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ArrayFieldFree {
    pub index: usize,
    pub ty: TypeId,
    /// `true` when every inner array element is also solely owned
    /// (`rt_array_free_deep`), `false` to release only the outer buffer
    /// (`rt_array_free`).
    pub deep: bool,
}

/// Owned array fields of a struct value, including array fields inside owned
/// inline/fresh nested value-struct fields (Stage S5).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct StructArrayFields {
    pub arrays: Vec<ArrayFieldFree>,
    pub nested: Vec<(usize, TypeId, StructArrayFields)>,
}

impl StructArrayFields {
    pub(crate) fn is_empty(&self) -> bool {
        self.arrays.is_empty() && self.nested.is_empty()
    }

    pub(crate) fn without_top_indices(&self, skip: &HashSet<usize>) -> Self {
        Self {
            arrays: self
                .arrays
                .iter()
                .filter(|f| !skip.contains(&f.index))
                .cloned()
                .collect(),
            nested: self
                .nested
                .iter()
                .filter(|(idx, _, _)| !skip.contains(idx))
                .cloned()
                .collect(),
        }
    }
}

pub(crate) fn intersect_struct_array_fields(a: &StructArrayFields, b: &StructArrayFields) -> StructArrayFields {
    let arrays = a
        .arrays
        .iter()
        .filter_map(|x| {
            b.arrays
                .iter()
                .find(|y| y.index == x.index && y.ty == x.ty)
                .map(|y| ArrayFieldFree {
                    index: x.index,
                    ty: x.ty,
                    deep: x.deep && y.deep,
                })
        })
        .collect();
    let nested = a
        .nested
        .iter()
        .filter_map(|(idx, ty, sa)| {
            b.nested.iter().find(|(j, tb, _)| j == idx && tb == ty).and_then(|(_, _, sb)| {
                let sub = intersect_struct_array_fields(sa, sb);
                (!sub.is_empty()).then_some((*idx, *ty, sub))
            })
        })
        .collect();
    StructArrayFields { arrays, nested }
}

fn is_scalar_array_leaf(ty: TypeId) -> bool {
    is_primitive_scalar(ty) || ty == TypeId::CHAR
}

fn array_field_depth(registry: &TypeRegistry, ty: TypeId) -> Option<usize> {
    let HirType::Array { element, .. } = registry.get(ty)? else {
        return None;
    };
    if is_scalar_array_leaf(*element) {
        return Some(1);
    }
    array_field_depth(registry, *element).map(|d| d + 1)
}

fn same_array_shape(registry: &TypeRegistry, a: TypeId, b: TypeId) -> bool {
    if a == b {
        return true;
    }
    match (registry.get(a), registry.get(b)) {
        (Some(HirType::Array { element: ea, .. }), Some(HirType::Array { element: eb, .. })) => {
            same_array_shape(registry, *ea, *eb)
        }
        _ => false,
    }
}

fn struct_decl_fields(registry: &TypeRegistry, ty: TypeId) -> Option<&[(String, TypeId)]> {
    match registry.get(ty) {
        Some(HirType::Struct { fields, .. }) => Some(fields.as_slice()),
        _ => None,
    }
}

fn fresh_scalar_call<'e>(e: &'e HirExpr, fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>) -> Option<(&'e str, bool)> {
    let HirExprKind::Call { func, .. } = &e.kind else {
        return None;
    };
    let HirExprKind::Global(name) = &func.kind else {
        return None;
    };
    fresh_scalar_arrays
        .get(name.as_str())
        .filter(|(ty, _)| *ty == e.ty)
        .map(|(_, deep)| (name.as_str(), *deep))
}

fn inline_nested_array_elem_fresh(
    e: &HirExpr,
    registry: &TypeRegistry,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
) -> bool {
    let Some(depth) = array_field_depth(registry, e.ty) else {
        return false;
    };
    match &e.kind {
        HirExprKind::Array(elems) => {
            depth == 1
                || elems
                    .iter()
                    .all(|el| inline_nested_array_elem_fresh(el, registry, fresh_scalar_arrays))
        }
        HirExprKind::ArrayRepeat { .. } => depth == 1,
        HirExprKind::Call { .. } => fresh_scalar_call(e, fresh_scalar_arrays).is_some_and(|(_, deep)| depth == 1 || deep),
        _ => false,
    }
}

/// Free functions whose every result is a fresh `[T]` or `[[T]]` (`...`)
/// array of primitive scalars, returning `(return_type, deep_owned)`.
pub(crate) fn compute_fresh_scalar_nested_array_returns(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    registry: &TypeRegistry,
    push_chains: bool,
) -> HashMap<String, (TypeId, bool)> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut candidates: Vec<&str> = Vec::new();
    for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let ret = defs[0].return_type;
        if array_field_depth(registry, ret).is_none() {
            continue;
        }
        if defs
            .iter()
            .all(|d| d.return_type == ret && borrow_summary_def_ok(d) && !d.params.iter().any(|p| p.name == "self"))
        {
            candidates.push(*name);
        }
    }
    let mut fresh: HashMap<String, (TypeId, bool)> = HashMap::new();
    loop {
        let mut changed = false;
        for &name in &candidates {
            let defs = &by_name[name];
            let ret = defs[0].return_type;
            let Some(depth) = array_field_depth(registry, ret) else {
                continue;
            };
            let mut all_ok = true;
            let mut all_deep = depth >= 2;
            for def in defs {
                let Some(leaves) = return_leaves(&def.body) else {
                    all_ok = false;
                    break;
                };
                for leaf in &leaves {
                    match &leaf.kind {
                        HirExprKind::Array(elems) if same_array_shape(registry, leaf.ty, ret) => {
                            if depth >= 2 {
                                all_deep &= elems
                                    .iter()
                                    .all(|el| inline_nested_array_elem_fresh(el, registry, &fresh));
                            }
                        }
                        HirExprKind::ArrayRepeat { .. } if same_array_shape(registry, leaf.ty, ret) => {
                            all_deep = false;
                        }
                        HirExprKind::Call { .. } => {
                            if let Some((_, deep)) = fresh_scalar_call(leaf, &fresh) {
                                all_deep &= deep;
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                        HirExprKind::Local(l) => {
                            let Some(deep) = pushed_scalar_nested_leaf(def, *l, &leaves, ret, registry, &fresh, push_chains)
                            else {
                                all_ok = false;
                                break;
                            };
                            all_deep &= deep;
                        }
                        _ => {
                            all_ok = false;
                            break;
                        }
                    }
                }
                if !all_ok {
                    break;
                }
            }
            if all_ok {
                let entry = (ret, all_deep);
                if fresh.get(name) != Some(&entry) {
                    fresh.insert(name.to_string(), entry);
                    changed = true;
                }
            }
        }
        if !changed {
            return fresh;
        }
    }
}

fn scalar_nested_push_receivers(
    body: &[HirStmt],
    void: bool,
    l: usize,
    depth: usize,
    registry: &TypeRegistry,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
) -> (HashSet<*const HirExpr>, bool) {
    let discarded = discarded_pushes(body, void);
    let mut receivers = HashSet::new();
    let mut deep_owned = depth >= 2;
    visit_exprs(body, &mut |e| {
        let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        else {
            return;
        };
        if method != "push" || !discarded.contains(&(e as *const HirExpr)) || args.len() != 1 {
            return;
        }
        let mut pushed = vec![&args[0]];
        let mut recv: &HirExpr = receiver;
        while let HirExprKind::MethodCall {
            receiver: inner,
            method: m,
            args: a,
            ..
        } = &recv.kind
        {
            if !push_chains || m != "push" || a.len() != 1 {
                return;
            }
            pushed.push(&a[0]);
            recv = inner;
        }
        if !matches!(recv.kind, HirExprKind::Local(i) if i == l)
            || pushed.iter().any(|a| super::array_move::expr_mentions_local(a, l))
        {
            return;
        }
        receivers.insert(recv as *const HirExpr);
        if depth >= 2 {
            for a in pushed {
                deep_owned &= inline_nested_array_elem_fresh(a, registry, fresh_scalar_arrays);
            }
        }
    });
    (receivers, deep_owned)
}

fn scalar_nested_read_write_exempt(
    body: &[HirStmt],
    l: usize,
    local_ty: TypeId,
    depth: usize,
    registry: &TypeRegistry,
) -> HashSet<*const HirExpr> {
    let mut out = HashSet::new();
    visit_exprs(body, &mut |e| match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if matches!(method.as_str(), "len" | "is_empty")
            && args.is_empty()
            && same_array_shape(registry, receiver.ty, local_ty)
            && matches!(receiver.kind, HirExprKind::Local(i) if i == l) =>
        {
            out.insert(&**receiver as *const HirExpr);
        }
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if matches!(method.as_str(), "len" | "is_empty") && args.is_empty() && depth >= 2 => {
            if let HirExprKind::Index { receiver: r, index } = &receiver.kind {
                if same_array_shape(registry, r.ty, local_ty)
                    && matches!(r.kind, HirExprKind::Local(i) if i == l)
                    && !super::array_move::expr_mentions_local(index, l)
                {
                    out.insert(&**r as *const HirExpr);
                }
            }
        }
        HirExprKind::Index { receiver, index }
            if is_scalar_array_leaf(e.ty) && !super::array_move::expr_mentions_local(index, l) =>
        {
            let mut base = receiver.as_ref();
            let mut idx_ok = true;
            while let HirExprKind::Index { receiver: inner, index: idx } = &base.kind {
                idx_ok &= !super::array_move::expr_mentions_local(idx, l);
                base = inner;
            }
            if idx_ok
                && same_array_shape(registry, base.ty, local_ty)
                && matches!(base.kind, HirExprKind::Local(i) if i == l)
            {
                out.insert(base as *const HirExpr);
            }
        }
        _ => {}
    });
    if depth == 1 {
        visit_lists(body, &mut |list| {
            for stmt in list {
                if let HirStmt::Assign { target, value } = stmt {
                    if let HirExprKind::Index { receiver, index } = &target.kind {
                        if is_scalar_array_leaf(target.ty)
                            && same_array_shape(registry, receiver.ty, local_ty)
                            && matches!(receiver.kind, HirExprKind::Local(i) if i == l)
                            && !super::array_move::expr_mentions_local(index, l)
                            && !super::array_move::expr_mentions_local(value, l)
                        {
                            out.insert(&**receiver as *const HirExpr);
                        }
                    }
                } else if let HirStmt::For {
                    pattern_local: Some(v),
                    iterable,
                    ..
                } = stmt
                {
                    if same_array_shape(registry, iterable.ty, local_ty)
                        && matches!(iterable.kind, HirExprKind::Local(i) if i == l)
                        && *v != l
                    {
                        out.insert(iterable as *const HirExpr);
                    }
                }
            }
        });
    }
    out
}

fn pushed_scalar_nested_leaf(
    def: &HirFunction,
    l: usize,
    leaves: &[&HirExpr],
    ret_ty: TypeId,
    registry: &TypeRegistry,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
) -> Option<bool> {
    let nparams = def.params.len();
    let local = def.locals.get(l.wrapping_sub(nparams)).filter(|_| l >= nparams)?;
    let depth = array_field_depth(registry, local.ty)?;
    if !same_array_shape(registry, local.ty, ret_ty) {
        return None;
    }
    let i = def
        .body
        .iter()
        .position(|s| matches!(s, HirStmt::Let { local_index, .. } if *local_index == l))?;
    let stmt = &def.body[i];
    let HirStmt::Let { value: Some(v), .. } = stmt else {
        return None;
    };
    let init_deep = match &v.kind {
        HirExprKind::Array(elems) => {
            depth >= 2
                && elems
                    .iter()
                    .all(|el| inline_nested_array_elem_fresh(el, registry, fresh_scalar_arrays))
        }
        HirExprKind::ArrayRepeat { .. } => false,
        HirExprKind::Call { .. } => fresh_scalar_call(v, fresh_scalar_arrays).is_some_and(|(_, d)| d),
        _ => return None,
    };
    let (mut exprs, pushes_deep) = scalar_nested_push_receivers(
        &def.body,
        def.return_type == TypeId::VOID,
        l,
        depth,
        registry,
        fresh_scalar_arrays,
        push_chains,
    );
    exprs.extend(scalar_nested_read_write_exempt(
        &def.body,
        l,
        local.ty,
        depth,
        registry,
    ));
    for leaf in leaves {
        if matches!(leaf.kind, HirExprKind::Local(idx) if idx == l) {
            exprs.insert(*leaf as *const HirExpr);
        }
    }
    let ex = EscapeExempt {
        exprs,
        let_stmt: Some(stmt as *const HirStmt),
    };
    if local_escapes_except(&def.body, l, &ex) {
        return None;
    }
    let total: usize = def.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
    let later: usize = def.body[i + 1..].iter().map(|s| count_mentions_stmt(s, l)).sum();
    (total == later + 1).then_some(depth >= 2 && init_deep && pushes_deep)
}

fn owned_array_field_expr(
    def: &HirFunction,
    enclosing_list: &[HirStmt],
    enclosing_stmt: &HirStmt,
    arg: &HirExpr,
    field_ty: TypeId,
    registry: &TypeRegistry,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
    consumed_locals: &mut HashSet<usize>,
) -> Option<bool> {
    let depth = array_field_depth(registry, field_ty)?;
    let shape_ok = same_array_shape(registry, arg.ty, field_ty)
        || matches!(&arg.kind, HirExprKind::Array(elems) if elems.is_empty());
    if !shape_ok {
        return None;
    }
    match &arg.kind {
        HirExprKind::Array(elems) => {
            if depth == 1 {
                Some(false)
            } else {
                let deep = elems
                    .iter()
                    .all(|el| inline_nested_array_elem_fresh(el, registry, fresh_scalar_arrays));
                Some(deep)
            }
        }
        HirExprKind::ArrayRepeat { .. } => Some(false),
        HirExprKind::Call { .. } => fresh_scalar_call(arg, fresh_scalar_arrays).map(|(_, d)| depth >= 2 && d),
        HirExprKind::Local(l) => {
            let l = *l;
            let nparams = def.params.len();
            if l < nparams || consumed_locals.contains(&l) {
                return None;
            }
            let local = def.locals.get(l - nparams)?;
            if !same_array_shape(registry, local.ty, field_ty) {
                return None;
            }
            let let_idx = enclosing_list
                .iter()
                .position(|s| matches!(s, HirStmt::Let { local_index, .. } if *local_index == l))?;
            let stmt_idx = enclosing_list
                .iter()
                .position(|s| std::ptr::eq(s, enclosing_stmt))?;
            if let_idx >= stmt_idx {
                return None;
            }
            let let_stmt = &enclosing_list[let_idx];
            let HirStmt::Let { value: Some(init), .. } = let_stmt else {
                return None;
            };
            let init_deep = match &init.kind {
                HirExprKind::Array(elems) => {
                    depth >= 2
                        && elems
                            .iter()
                            .all(|el| inline_nested_array_elem_fresh(el, registry, fresh_scalar_arrays))
                }
                HirExprKind::ArrayRepeat { .. } => false,
                HirExprKind::Call { .. } => fresh_scalar_call(init, fresh_scalar_arrays).is_some_and(|(_, d)| d),
                _ => return None,
            };
            let (mut exempt, pushes_deep) = scalar_nested_push_receivers(
                &def.body,
                def.return_type == TypeId::VOID,
                l,
                depth,
                registry,
                fresh_scalar_arrays,
                push_chains,
            );
            exempt.extend(scalar_nested_read_write_exempt(
                &def.body,
                l,
                local.ty,
                depth,
                registry,
            ));
            exempt.insert(arg as *const HirExpr);
            let ex = EscapeExempt {
                exprs: exempt,
                let_stmt: Some(let_stmt as *const HirStmt),
            };
            if local_escapes_except(&def.body, l, &ex) {
                return None;
            }
            let total: usize = def.body.iter().map(|s| count_mentions_stmt(s, l)).sum();
            let window: usize = enclosing_list[let_idx..=stmt_idx]
                .iter()
                .map(|s| count_mentions_stmt(s, l))
                .sum();
            let in_enclosing_stmt = count_mentions_stmt(&enclosing_list[stmt_idx], l);
            if total != window || in_enclosing_stmt != 1 {
                return None;
            }
            consumed_locals.insert(l);
            Some(depth >= 2 && init_deep && pushes_deep)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn struct_init_array_fields(
    def: &HirFunction,
    enclosing_list: &[HirStmt],
    enclosing_stmt: &HirStmt,
    struct_expr: &HirExpr,
    registry: &TypeRegistry,
    value_struct: &dyn Fn(TypeId) -> bool,
    fresh_structs: &HashMap<String, TypeId>,
    fresh_struct_arrays: &HashMap<String, StructArrayFields>,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
    consumed_locals: &mut HashSet<usize>,
) -> StructArrayFields {
    let HirExprKind::StructInit { ty, fields } = &struct_expr.kind else {
        return StructArrayFields::default();
    };
    let Some(decl) = struct_decl_fields(registry, *ty).filter(|d| *ty == struct_expr.ty && d.len() == fields.len())
    else {
        return StructArrayFields::default();
    };
    let mut out = StructArrayFields::default();
    for (index, (arg, (_, field_ty))) in fields.iter().zip(decl).enumerate() {
        if array_field_depth(registry, *field_ty).is_some() {
            if let Some(deep) = owned_array_field_expr(
                def,
                enclosing_list,
                enclosing_stmt,
                arg,
                *field_ty,
                registry,
                fresh_scalar_arrays,
                push_chains,
                consumed_locals,
            ) {
                out.arrays.push(ArrayFieldFree {
                    index,
                    ty: *field_ty,
                    deep,
                });
            }
        } else if value_struct(*field_ty) {
            match &arg.kind {
                HirExprKind::StructInit { ty: sub_ty, .. } if *sub_ty == *field_ty && arg.ty == *field_ty => {
                    let sub = struct_init_array_fields(
                        def,
                        enclosing_list,
                        enclosing_stmt,
                        arg,
                        registry,
                        value_struct,
                        fresh_structs,
                        fresh_struct_arrays,
                        fresh_scalar_arrays,
                        push_chains,
                        consumed_locals,
                    );
                    if !sub.is_empty() {
                        out.nested.push((index, *field_ty, sub));
                    }
                }
                HirExprKind::Call { .. } => {
                    if let Some(name) = fresh_call_name(arg, fresh_structs) {
                        if let Some(sub) = fresh_struct_arrays.get(name) {
                            if !sub.is_empty() {
                                out.nested.push((index, *field_ty, sub.clone()));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn find_stmt_list_for_let<'a>(stmts: &'a [HirStmt], let_stmt: *const HirStmt) -> Option<&'a [HirStmt]> {
    let mut found = None;
    visit_lists(stmts, &mut |list| {
        if found.is_none() && list.iter().any(|s| std::ptr::eq(s, let_stmt)) {
            found = Some(list);
        }
    });
    found
}

fn field_path_from_local(mut e: &HirExpr, l: usize) -> Option<Vec<usize>> {
    let mut rev = Vec::new();
    while let HirExprKind::FieldAccess { receiver, field_index } = &e.kind {
        rev.push(*field_index);
        e = receiver;
    }
    if rev.is_empty() || !matches!(e.kind, HirExprKind::Local(i) if i == l) {
        return None;
    }
    rev.reverse();
    Some(rev)
}

fn remove_array_path(plan: &mut StructArrayFields, path: &[usize]) {
    let Some((&head, rest)) = path.split_first() else {
        return;
    };
    if rest.is_empty() {
        plan.arrays.retain(|a| a.index != head);
        plan.nested.retain(|(i, _, _)| *i != head);
    } else {
        for (i, _, sub) in &mut plan.nested {
            if *i == head {
                remove_array_path(sub, rest);
            }
        }
        plan.nested.retain(|(_, _, sub)| !sub.is_empty());
    }
}

fn downgrade_array_path_deep(plan: &mut StructArrayFields, path: &[usize]) {
    let Some((&head, rest)) = path.split_first() else {
        return;
    };
    if rest.is_empty() {
        for a in &mut plan.arrays {
            if a.index == head {
                a.deep = false;
            }
        }
    } else {
        for (i, _, sub) in &mut plan.nested {
            if *i == head {
                downgrade_array_path_deep(sub, rest);
            }
        }
    }
}

/// Remove or downgrade any array field of local `l` whose field chain in `body`
/// escapes (`val d = h.data`, `STASH.push(h.data)`, `return h.data`), is
/// overwritten (`h.data = ...`), or hands out an inner row (`h.rows[i]`).
fn prune_unsafe_struct_array_fields(
    body: &[HirStmt],
    l: usize,
    _local_ty: TypeId,
    registry: &TypeRegistry,
    exempt_exprs: &HashSet<*const HirExpr>,
    plan: &mut StructArrayFields,
) {
    struct PruneWalk<'a> {
        l: usize,
        registry: &'a TypeRegistry,
        exempt_exprs: &'a HashSet<*const HirExpr>,
        plan: &'a mut StructArrayFields,
    }
    impl PruneWalk<'_> {
        fn stmts(&mut self, stmts: &[HirStmt]) {
            for stmt in stmts {
                match stmt {
                    HirStmt::Assign { target, value } => {
                        self.assign_target(target);
                        self.expr(value);
                    }
                    HirStmt::For {
                        pattern_local,
                        iterable,
                        invariants,
                        body,
                        ..
                    } => {
                        if let Some(path) = field_path_from_local(iterable, self.l) {
                            match array_field_depth(self.registry, iterable.ty) {
                                Some(1) if *pattern_local != Some(self.l) => {}
                                Some(d) if d >= 2 => downgrade_array_path_deep(self.plan, &path),
                                _ => remove_array_path(self.plan, &path),
                            }
                        } else {
                            self.expr(iterable);
                        }
                        for c in invariants {
                            self.expr(&c.condition);
                        }
                        self.stmts(body);
                        continue;
                    }
                    _ => {
                        for e in stmt_direct_exprs(stmt) {
                            self.expr(e);
                        }
                    }
                }
                for list in child_stmt_lists(stmt) {
                    self.stmts(list);
                }
            }
        }

        fn assign_target(&mut self, target: &HirExpr) {
            if let Some(path) = field_path_from_local(target, self.l) {
                if !is_primitive_scalar(target.ty) {
                    remove_array_path(self.plan, &path);
                }
                return;
            }
            if let HirExprKind::Index { .. } = &target.kind {
                let mut cur = target;
                let mut depth = 0usize;
                let mut indices = Vec::new();
                while let HirExprKind::Index { receiver, index } = &cur.kind {
                    indices.push(index.as_ref());
                    cur = receiver;
                    depth += 1;
                }
                if let Some(path) = field_path_from_local(cur, self.l) {
                    for idx in indices {
                        self.expr(idx);
                    }
                    let arr_depth = array_field_depth(self.registry, cur.ty);
                    if is_primitive_scalar(target.ty) && arr_depth.is_some_and(|d| d == depth) {
                        return;
                    }
                    if arr_depth.is_some_and(|d| d > depth) {
                        downgrade_array_path_deep(self.plan, &path);
                    } else {
                        remove_array_path(self.plan, &path);
                    }
                    return;
                }
            }
            self.expr(target);
        }

        fn expr(&mut self, e: &HirExpr) {
            if self.exempt_exprs.contains(&(e as *const HirExpr)) {
                return;
            }
            match &e.kind {
                HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. } => return,
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                    self.stmts(stmts);
                    return;
                }
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } if matches!(method.as_str(), "len" | "is_empty") && args.is_empty() => {
                    let mut base = receiver.as_ref();
                    let mut indices = Vec::new();
                    while let HirExprKind::Index { receiver: inner, index } = &base.kind {
                        indices.push(index.as_ref());
                        base = inner;
                    }
                    if let Some(_path) = field_path_from_local(base, self.l) {
                        if array_field_depth(self.registry, base.ty).is_some() {
                            for idx in indices {
                                self.expr(idx);
                            }
                            return;
                        }
                    }
                }
                HirExprKind::Index { .. } => {
                    let mut cur = e;
                    let mut indices = Vec::new();
                    while let HirExprKind::Index { receiver, index } = &cur.kind {
                        indices.push(index.as_ref());
                        cur = receiver;
                    }
                    if let Some(path) = field_path_from_local(cur, self.l) {
                        for idx in indices {
                            self.expr(idx);
                        }
                        if is_scalar_array_leaf(e.ty) {
                            return;
                        }
                        if array_field_depth(self.registry, cur.ty).is_some() {
                            downgrade_array_path_deep(self.plan, &path);
                            return;
                        }
                        remove_array_path(self.plan, &path);
                        return;
                    }
                }
                HirExprKind::FieldAccess { .. } => {
                    if let Some(path) = field_path_from_local(e, self.l) {
                        if !is_primitive_scalar(e.ty) {
                            remove_array_path(self.plan, &path);
                        }
                        return;
                    }
                }
                _ => {}
            }
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for c in children {
                self.expr(c);
            }
        }
    }
    let mut walk = PruneWalk {
        l,
        registry,
        exempt_exprs,
        plan,
    };
    walk.stmts(body);
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_fresh_struct_array_fields(
    functions: &[HirFunction],
    fresh: &HashMap<String, TypeId>,
    registry: &TypeRegistry,
    value_struct: &dyn Fn(TypeId) -> bool,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
    wrapped: Option<&dyn Fn(TypeId) -> Option<WrappedStruct>>,
) -> HashMap<String, StructArrayFields> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        if fresh.contains_key(func.name.as_str()) {
            by_name.entry(func.name.as_str()).or_default().push(func);
        }
    }
    let mut out: HashMap<String, StructArrayFields> = HashMap::new();
    loop {
        let mut changed = false;
        for (&name, defs) in &by_name {
            let mut common: Option<StructArrayFields> = None;
            let mut all_valid = true;
            for def in defs {
                let Some(ret_ty) = fresh.get(name).copied() else {
                    all_valid = false;
                    break;
                };
                if def.return_type != ret_ty {
                    all_valid = false;
                    break;
                }
                let expected_struct_ty = match wrapped {
                    Some(w) => match w(ret_ty) {
                        Some(shape) => shape.payload,
                        None => {
                            all_valid = false;
                            break;
                        }
                    },
                    None => ret_ty,
                };
                let Some(leaves) = return_leaves(&def.body) else {
                    all_valid = false;
                    break;
                };
                let struct_leaves: Vec<&HirExpr> = if wrapped.is_some() {
                    leaves
                        .into_iter()
                        .filter_map(|l| match wrapper_ctor(l) {
                            Some(("Ok" | "Some", [x])) => Some(x),
                            _ => None,
                        })
                        .collect()
                } else {
                    leaves
                };
                if struct_leaves.is_empty() {
                    all_valid = false;
                    break;
                }
                let leaf_ptrs: HashSet<*const HirExpr> = struct_leaves.iter().map(|l| *l as *const HirExpr).collect();
                for leaf in struct_leaves {
                    let here = match &leaf.kind {
                        HirExprKind::StructInit { ty, .. } if *ty == expected_struct_ty => {
                            // Find the statement list and statement containing `leaf` (usually `def.body` tail or `Return`).
                            let mut found = None;
                            visit_lists(&def.body, &mut |list| {
                                if found.is_none() {
                                    for s in list {
                                        let mut has_leaf = false;
                                        for e in stmt_direct_exprs(s) {
                                            if std::ptr::eq(e, leaf)
                                                || matches!(&e.kind, HirExprKind::Call { args, .. } if args.iter().any(|a| std::ptr::eq(a, leaf)))
                                            {
                                                has_leaf = true;
                                            }
                                        }
                                        if has_leaf {
                                            found = Some((list, s));
                                            break;
                                        }
                                    }
                                }
                            });
                            if let Some((list, stmt)) = found {
                                let mut consumed = HashSet::new();
                                struct_init_array_fields(
                                    def,
                                    list,
                                    stmt,
                                    leaf,
                                    registry,
                                    value_struct,
                                    fresh,
                                    &out,
                                    fresh_scalar_arrays,
                                    push_chains,
                                    &mut consumed,
                                )
                            } else {
                                StructArrayFields::default()
                            }
                        }
                        HirExprKind::Local(idx) if *idx >= def.params.len() => {
                            if let Some(let_stmt) = find_let(&def.body, *idx) {
                                if let (
                                    HirStmt::Let {
                                        value: Some(init), ..
                                    },
                                    Some(decl_list),
                                ) = (let_stmt, find_stmt_list_for_let(&def.body, let_stmt as *const HirStmt))
                                {
                                    let mut consumed = HashSet::new();
                                    let mut fields = struct_init_array_fields(
                                        def,
                                        decl_list,
                                        let_stmt,
                                        init,
                                        registry,
                                        value_struct,
                                        fresh,
                                        &out,
                                        fresh_scalar_arrays,
                                        push_chains,
                                        &mut consumed,
                                    );
                                    prune_unsafe_struct_array_fields(
                                        &def.body,
                                        *idx,
                                        expected_struct_ty,
                                        registry,
                                        &leaf_ptrs,
                                        &mut fields,
                                    );
                                    fields
                                } else {
                                    StructArrayFields::default()
                                }
                            } else {
                                StructArrayFields::default()
                            }
                        }
                        _ => StructArrayFields::default(),
                    };
                    common = Some(match common {
                        None => here,
                        Some(prev) => intersect_struct_array_fields(&prev, &here),
                    });
                }
            }
            if all_valid {
                if let Some(c) = common.filter(|c| !c.is_empty()) {
                    if out.get(name) != Some(&c) {
                        out.insert(name.to_string(), c);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

/// Parameters `(callee_name, pos)` of plain functions whose every co-compiled
/// definition never escapes the parameter, never reassigns/returns/passes/stores
/// it bare, and never extracts or overwrites any array field of it.
pub(crate) fn compute_param_scalar_array_only(
    functions: &[HirFunction],
    excluded: &dyn Fn(&str) -> bool,
    registry: &TypeRegistry,
    value_struct: &dyn Fn(TypeId) -> bool,
) -> HashSet<(String, usize)> {
    let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
    for func in functions {
        by_name.entry(func.name.as_str()).or_default().push(func);
    }
    let mut out = HashSet::new();
    'names: for (name, defs) in &by_name {
        if !borrow_summary_name_ok(name) || excluded(name) {
            continue;
        }
        let nparams = defs[0].params.len();
        if defs
            .iter()
            .any(|d| d.params.len() != nparams || !borrow_summary_def_ok(d) || d.params.iter().any(|p| p.name == "self"))
        {
            continue 'names;
        }
        for i in 0..nparams {
            let ty = defs[0].params[i].ty;
            if !value_struct(ty) || defs.iter().any(|d| d.params[i].ty != ty || d.params[i].is_mutable()) {
                continue;
            }
            let safe = defs.iter().all(|d| {
                !local_escapes_except(&d.body, i, &EscapeExempt::default())
                    && param_array_mentions_scalar_only(&d.body, i, registry)
            });
            if safe {
                out.insert(((*name).to_string(), i));
            }
        }
    }
    out
}

fn param_array_mentions_scalar_only(body: &[HirStmt], p: usize, registry: &TypeRegistry) -> bool {
    struct SafeCheck<'a> {
        p: usize,
        registry: &'a TypeRegistry,
        ok: bool,
    }
    impl SafeCheck<'_> {
        fn stmts(&mut self, stmts: &[HirStmt]) {
            for stmt in stmts {
                if !self.ok {
                    return;
                }
                match stmt {
                    HirStmt::Assign { target, value } => {
                        if let Some(_) = field_path_from_local(target, self.p) {
                            self.ok &= is_primitive_scalar(target.ty);
                        } else if let HirExprKind::Index { .. } = &target.kind {
                            let mut cur = target;
                            let mut depth = 0usize;
                            while let HirExprKind::Index { receiver, index } = &cur.kind {
                                self.expr(index);
                                cur = receiver;
                                depth += 1;
                            }
                            if field_path_from_local(cur, self.p).is_some() {
                                self.ok &= is_primitive_scalar(target.ty)
                                    && array_field_depth(self.registry, cur.ty).is_some_and(|d| d == depth);
                            } else {
                                self.expr(target);
                            }
                        } else {
                            self.expr(target);
                        }
                        self.expr(value);
                    }
                    HirStmt::For {
                        pattern_local,
                        iterable,
                        invariants,
                        body,
                        ..
                    } => {
                        if field_path_from_local(iterable, self.p).is_some() {
                            self.ok &= array_field_depth(self.registry, iterable.ty) == Some(1)
                                && *pattern_local != Some(self.p);
                        } else {
                            self.expr(iterable);
                        }
                        for c in invariants {
                            self.expr(&c.condition);
                        }
                        self.stmts(body);
                        continue;
                    }
                    _ => {
                        for e in stmt_direct_exprs(stmt) {
                            self.expr(e);
                        }
                    }
                }
                for list in child_stmt_lists(stmt) {
                    self.stmts(list);
                }
            }
        }

        fn expr(&mut self, e: &HirExpr) {
            if !self.ok {
                return;
            }
            match &e.kind {
                HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. } => {
                    self.ok &= count_expr_mentions(e, self.p) == 0;
                    return;
                }
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                    self.stmts(stmts);
                    return;
                }
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } if matches!(method.as_str(), "len" | "is_empty") && args.is_empty() => {
                    let mut base = receiver.as_ref();
                    let mut indices = Vec::new();
                    while let HirExprKind::Index { receiver: inner, index } = &base.kind {
                        indices.push(index.as_ref());
                        base = inner;
                    }
                    if field_path_from_local(base, self.p).is_some() && array_field_depth(self.registry, base.ty).is_some()
                    {
                        for idx in indices {
                            self.expr(idx);
                        }
                        return;
                    }
                }
                HirExprKind::Index { .. } => {
                    let mut cur = e;
                    let mut indices = Vec::new();
                    while let HirExprKind::Index { receiver, index } = &cur.kind {
                        indices.push(index.as_ref());
                        cur = receiver;
                    }
                    if field_path_from_local(cur, self.p).is_some() {
                        for idx in indices {
                            self.expr(idx);
                        }
                        self.ok &= is_scalar_array_leaf(e.ty);
                        return;
                    }
                }
                HirExprKind::FieldAccess { .. } if field_path_from_local(e, self.p).is_some() => {
                    self.ok &= is_primitive_scalar(e.ty);
                    return;
                }
                HirExprKind::Local(i) if *i == self.p => {
                    self.ok = false;
                    return;
                }
                _ => {}
            }
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for c in children {
                self.expr(c);
            }
        }
    }
    let mut walk = SafeCheck {
        p,
        registry,
        ok: true,
    };
    walk.stmts(body);
    walk.ok
}

#[allow(clippy::too_many_arguments)]
fn collect_discarded_struct_literals(
    func: &HirFunction,
    stmts: &[HirStmt],
    value_dead_after: bool,
    registry: &TypeRegistry,
    literal_value_struct: &dyn Fn(TypeId) -> bool,
    fresh_structs: &HashMap<String, TypeId>,
    fresh_struct_arrays: &HashMap<String, StructArrayFields>,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
    discarded: &mut HashSet<usize>,
    discarded_arrays: &mut HashMap<usize, (StructArrayFields, Vec<InnerFree>)>,
) {
    let denied = stmts.iter().any(is_bdd_example_start);
    for (i, stmt) in stmts.iter().enumerate() {
        let dead_after = value_dead_after
            || stmts[i + 1..]
                .iter()
                .any(|s| matches!(s, HirStmt::Expr(_) | HirStmt::Return(_)) || if_ends_value(s));
        if !denied && dead_after {
            if let HirStmt::Expr(e) = stmt {
                if let HirExprKind::StructInit { ty, fields } = &e.kind {
                    if *ty == e.ty && literal_value_struct(*ty) {
                        let key = stmt as *const HirStmt as usize;
                        discarded.insert(key);
                        let mut consumed = HashSet::new();
                        let arrays = struct_init_array_fields(
                            func,
                            stmts,
                            stmt,
                            e,
                            registry,
                            literal_value_struct,
                            fresh_structs,
                            fresh_struct_arrays,
                            fresh_scalar_arrays,
                            push_chains,
                            &mut consumed,
                        );
                        let inner = literal_inner_fields(fields, literal_value_struct);
                        if !arrays.is_empty() || !inner.is_empty() {
                            discarded_arrays.insert(key, (arrays, inner));
                        }
                    }
                }
            }
        }
        match stmt {
            HirStmt::If {
                then_block, else_block, ..
            } => {
                collect_discarded_struct_literals(
                    func,
                    then_block,
                    dead_after,
                    registry,
                    literal_value_struct,
                    fresh_structs,
                    fresh_struct_arrays,
                    fresh_scalar_arrays,
                    push_chains,
                    discarded,
                    discarded_arrays,
                );
                if let Some(b) = else_block {
                    collect_discarded_struct_literals(
                        func,
                        b,
                        dead_after,
                        registry,
                        literal_value_struct,
                        fresh_structs,
                        fresh_struct_arrays,
                        fresh_scalar_arrays,
                        push_chains,
                        discarded,
                        discarded_arrays,
                    );
                }
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                collect_discarded_struct_literals(
                    func,
                    body,
                    dead_after,
                    registry,
                    literal_value_struct,
                    fresh_structs,
                    fresh_struct_arrays,
                    fresh_scalar_arrays,
                    push_chains,
                    discarded,
                    discarded_arrays,
                );
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_stmt_temp_structs(
    func: &HirFunction,
    registry: &TypeRegistry,
    literal_value_struct: &dyn Fn(TypeId) -> bool,
    fresh_structs: &HashMap<String, TypeId>,
    fresh_inner: &HashMap<String, Vec<InnerFree>>,
    fresh_struct_arrays: &HashMap<String, StructArrayFields>,
    fresh_scalar_arrays: &HashMap<String, (TypeId, bool)>,
    push_chains: bool,
    plan: &mut StructReturnReleases,
) {
    struct TempCollector<'a> {
        func: &'a HirFunction,
        registry: &'a TypeRegistry,
        literal_value_struct: &'a dyn Fn(TypeId) -> bool,
        fresh_structs: &'a HashMap<String, TypeId>,
        fresh_inner: &'a HashMap<String, Vec<InnerFree>>,
        fresh_struct_arrays: &'a HashMap<String, StructArrayFields>,
        fresh_scalar_arrays: &'a HashMap<String, (TypeId, bool)>,
        push_chains: bool,
        plan: &'a mut StructReturnReleases,
    }
    impl TempCollector<'_> {
        fn try_admit_temp(
            &mut self,
            list: &[HirStmt],
            stmt: &HirStmt,
            temp: &HirExpr,
        ) {
            let key = temp as *const HirExpr as usize;
            if self.plan.arg_temp_sources.contains(&key) || self.plan.stmt_temp_structs.contains_key(&key) {
                return;
            }
            match &temp.kind {
                HirExprKind::Call { .. } => {
                    if let Some(name) = fresh_call_name(temp, self.fresh_structs) {
                        let arrs = self.fresh_struct_arrays.get(name).cloned().unwrap_or_default();
                        let inner = self.fresh_inner.get(name).cloned().unwrap_or_default();
                        self.plan.arg_temp_sources.insert(key);
                        self.plan.stmt_temp_structs.insert(key, (temp.ty, arrs, inner));
                    }
                }
                HirExprKind::StructInit { ty, fields } if *ty == temp.ty && (self.literal_value_struct)(*ty) => {
                    let mut consumed = HashSet::new();
                    let arrs = struct_init_array_fields(
                        self.func,
                        list,
                        stmt,
                        temp,
                        self.registry,
                        self.literal_value_struct,
                        self.fresh_structs,
                        self.fresh_struct_arrays,
                        self.fresh_scalar_arrays,
                        self.push_chains,
                        &mut consumed,
                    );
                    let inner = literal_inner_fields(fields, self.literal_value_struct);
                    self.plan.arg_temp_sources.insert(key);
                    self.plan.stmt_temp_structs.insert(key, (temp.ty, arrs, inner));
                }
                _ => {}
            }
        }

        fn field_chain_temp<'e>(&self, mut e: &'e HirExpr) -> Option<(&'e HirExpr, &'e HirExpr)> {
            let top = e;
            while let HirExprKind::FieldAccess { receiver, .. } = &e.kind {
                e = receiver;
            }
            if std::ptr::eq(e, top) {
                return None;
            }
            match &e.kind {
                HirExprKind::Call { .. } if fresh_call_name(e, self.fresh_structs).is_some() => Some((e, top)),
                HirExprKind::StructInit { ty, .. } if *ty == e.ty && (self.literal_value_struct)(*ty) => Some((e, top)),
                _ => None,
            }
        }

        fn walk_list(&mut self, list: &[HirStmt]) {
            for stmt in list {
                match stmt {
                    HirStmt::Let { value: Some(v), .. } => self.expr(list, stmt, v),
                    HirStmt::Assign { target, value } => {
                        let mut cur = target;
                        while let HirExprKind::Index { receiver, index } = &cur.kind {
                            self.expr(list, stmt, index);
                            cur = receiver;
                        }
                        self.expr(list, stmt, value);
                    }
                    HirStmt::Expr(e) | HirStmt::Return(Some(e)) => self.expr(list, stmt, e),
                    HirStmt::If {
                        condition,
                        then_block,
                        else_block,
                        ..
                    } => {
                        self.expr(list, stmt, condition);
                        self.walk_list(then_block);
                        if let Some(b) = else_block {
                            self.walk_list(b);
                        }
                        continue;
                    }
                    HirStmt::While { condition, body, .. } => {
                        self.expr(list, stmt, condition);
                        self.walk_list(body);
                        continue;
                    }
                    HirStmt::Loop { body, .. } => {
                        self.walk_list(body);
                        continue;
                    }
                    HirStmt::For { body, .. } => {
                        self.walk_list(body);
                        continue;
                    }
                    _ => {}
                }
            }
        }

        fn expr(&mut self, list: &[HirStmt], stmt: &HirStmt, e: &HirExpr) {
            match &e.kind {
                HirExprKind::If { .. }
                | HirExprKind::Block(_)
                | HirExprKind::UnsafeBlock { .. }
                | HirExprKind::LetIn { .. }
                | HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. } => return,
                HirExprKind::Binary {
                    op: BinOp::And | BinOp::Or,
                    ..
                } => return,
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } if matches!(method.as_str(), "len" | "is_empty") && args.is_empty() => {
                    let mut base = receiver.as_ref();
                    let mut indices = Vec::new();
                    while let HirExprKind::Index { receiver: inner, index } = &base.kind {
                        indices.push(index.as_ref());
                        base = inner;
                    }
                    if let Some((temp, top)) = self.field_chain_temp(base) {
                        if array_field_depth(self.registry, top.ty).is_some() {
                            for idx in indices {
                                self.expr(list, stmt, idx);
                            }
                            self.visit_temp_children(list, stmt, temp);
                            self.try_admit_temp(list, stmt, temp);
                            return;
                        }
                    }
                }
                HirExprKind::Index { .. } => {
                    let mut cur = e;
                    let mut indices = Vec::new();
                    while let HirExprKind::Index { receiver, index } = &cur.kind {
                        indices.push(index.as_ref());
                        cur = receiver;
                    }
                    if let Some((temp, _)) = self.field_chain_temp(cur) {
                        if is_scalar_array_leaf(e.ty) {
                            for idx in indices {
                                self.expr(list, stmt, idx);
                            }
                            self.visit_temp_children(list, stmt, temp);
                            self.try_admit_temp(list, stmt, temp);
                            return;
                        }
                    }
                }
                HirExprKind::FieldAccess { .. } => {
                    if let Some((temp, top)) = self.field_chain_temp(e) {
                        if is_primitive_scalar(top.ty) {
                            self.visit_temp_children(list, stmt, temp);
                            self.try_admit_temp(list, stmt, temp);
                            return;
                        }
                    }
                }
                _ => {}
            }
            let mut children = Vec::new();
            expr_children(e, &mut children);
            for c in children {
                self.expr(list, stmt, c);
            }
        }

        fn visit_temp_children(&mut self, list: &[HirStmt], stmt: &HirStmt, temp: &HirExpr) {
            let mut children = Vec::new();
            expr_children(temp, &mut children);
            for c in children {
                self.expr(list, stmt, c);
            }
        }
    }
    let mut walk = TempCollector {
        func,
        registry,
        literal_value_struct,
        fresh_structs,
        fresh_inner,
        fresh_struct_arrays,
        fresh_scalar_arrays,
        push_chains,
        plan,
    };
    walk.walk_list(&func.body);
}

#[cfg(test)]
mod array_literal_param_moves_tests {
    use super::*;
    use crate::hir::{ConcurrencyMode, HirContractClause, LocalVar};
    use simple_parser::ast::{Mutability, Visibility};

    fn make_func(param_ty: TypeId, body: Vec<HirStmt>) -> HirFunction {
        HirFunction {
            name: "f".to_string(),
            span: None,
            params: vec![LocalVar {
                name: "x".to_string(),
                ty: param_ty,
                type_name_hint: None,
                trait_dispatch_owner: None,
                mutability: Mutability::Immutable,
                borrowed_mut: false,
                inject: false,
                is_ghost: false,
            }],
            locals: vec![],
            return_type: TypeId::ANY,
            body,
            visibility: Visibility::Public,
            contract: None,
            is_pure: false,
            inject: false,
            concurrency_mode: ConcurrencyMode::Actor,
            module_path: String::new(),
            attributes: vec![],
            effects: vec![],
            layout_hint: None,
            verification_mode: Default::default(),
            is_ghost: false,
            is_sync: false,
            has_suspension: false,
            generic_params: vec![],
            generic_bounds: vec![],
        }
    }

    #[test]
    fn array_literal_param_moves_counts_while_invariants_symmetrically_and_rejects_invariant_lambda() {
        let struct_ty = TypeId::ANY;
        let x = HirExpr {
            kind: HirExprKind::Local(0),
            ty: struct_ty,
        };
        let false_lit = HirExpr {
            kind: HirExprKind::Bool(false),
            ty: TypeId::BOOL,
        };

        // Case A: `x` used outside the literal AND also inside a `While` invariant
        // nested in an `UnsafeBlock` element of the returned array literal.
        // Symmetric counting sees in_body == 3 > in_literal == 2 and rejects the move.
        let unsafe_with_inv = HirExpr {
            kind: HirExprKind::UnsafeBlock {
                statements: vec![HirStmt::While {
                    condition: false_lit.clone(),
                    invariants: vec![HirContractClause {
                        condition: x.clone(),
                        message: None,
                    }],
                    body: vec![],
                    simd_requested: false,
                    span: None,
                }],
                capabilities: vec![],
            },
            ty: TypeId::I64,
        };
        let func_outside_and_inv = make_func(
            struct_ty,
            vec![
                HirStmt::Expr(x.clone()),
                HirStmt::Return(Some(HirExpr {
                    kind: HirExprKind::Array(vec![unsafe_with_inv, x.clone()]),
                    ty: TypeId::ANY,
                })),
            ],
        );
        let moves_a = array_literal_param_moves(&func_outside_and_inv, &|i| i == 0);
        assert!(
            moves_a.is_empty(),
            "outside mention + invariant mention in literal must not falsely equalize counts"
        );

        // Case B: a `Lambda` inside an outside `While` invariant capturing `x`
        // must trip `deferred_body` (and count `in_body > in_literal`) and reject moving `[x]`.
        let inv_lambda = HirExpr {
            kind: HirExprKind::Lambda {
                params: vec![],
                body: Box::new(x.clone()),
                captures: vec![0],
                param_local_indices: vec![],
            },
            ty: TypeId::ANY,
        };
        let func_inv_lambda = make_func(
            struct_ty,
            vec![
                HirStmt::While {
                    condition: false_lit,
                    invariants: vec![HirContractClause {
                        condition: inv_lambda,
                        message: None,
                    }],
                    body: vec![],
                    simd_requested: false,
                    span: None,
                },
                HirStmt::Return(Some(HirExpr {
                    kind: HirExprKind::Array(vec![x.clone()]),
                    ty: TypeId::ANY,
                })),
            ],
        );
        let moves_b = array_literal_param_moves(&func_inv_lambda, &|i| i == 0);
        assert!(
            moves_b.is_empty(),
            "lambda inside While invariant must inhibit array_literal_param_moves"
        );

        // Case C (positive control): `[x, x]` with no outside mentions moves the last element.
        let func_pair = make_func(
            struct_ty,
            vec![HirStmt::Return(Some(HirExpr {
                kind: HirExprKind::Array(vec![x.clone(), x]),
                ty: TypeId::ANY,
            }))],
        );
        let moves_c = array_literal_param_moves(&func_pair, &|i| i == 0);
        assert_eq!(moves_c.len(), 1, "clean [x, x] return must still move last element");
    }
}
