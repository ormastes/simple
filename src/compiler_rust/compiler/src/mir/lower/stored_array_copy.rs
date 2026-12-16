//! Value-semantics copies for an array LOCAL stored into a container or
//! rebound, on every lane that lowers through this MIR.
//!
//! Runtime arrays are pointer-represented handles, so `P(arr: a)`, `[a]`,
//! `{"k": a}`, `Some(a)`, `last = a` and `w[j] = r` stored the handle and a
//! later `a[1] = 20` showed through the container. The tree-walk interpreter
//! (`Arc::make_mut`) and Stage 2 copy; this lowering did not.
//! Bug: doc/08_tracking/bug/seed_shares_stored_arrays_value_semantics_2026-12-13.md
//!
//! A copy can outlive its last use, so a blanket copy at every store
//! re-creates the leak `array_move::struct_arg_gets_private_buffer` measured
//! and rejected (`S(buf: b, n: i)` in a loop: 39 MB -> 2.46 GB). Sharing is
//! only observable when a holder is written IN PLACE while the other one is
//! still read, so this pre-pass plans a copy only where that may happen:
//!
//! * the stored value is an array local `r`, or a field/index place rooted at
//!   one (`st.data`, `w[0]`; the root is checked), or such a value passed to
//!   a non-`mut` parameter of an in-module function that keeps it without
//!   writing it in place (`wrap(a)`; a callee that writes its parameter shares
//!   the caller's array, as the tree-walk interpreter does); globals keep the
//!   base behaviour; when the parameter may reach a non-scalar result, the
//!   place the call is stored at (`var w = mk(v)`) is checked like a
//!   container holder, and one place kept twice by the same call
//!   (`mk(v, v)`) is copied outright after its first occurrence;
//!   a `push`/`append`/`insert`/`unshift` argument is stored too;
//! * and either `r` is SYNTACTICALLY written in place after the store in this
//!   function, or the new holder (the `Let` / assigned local, the root of an
//!   index-store target or of a `push` receiver) is, while `r` is still
//!   mentioned or already held by another container.
//!
//! A write is: an index store through the local, a `MUTATING_METHODS` call on
//! it, an owner method, passing it to a writing or `mut` parameter of an
//! in-module function or method, or passing it to a callee with no single body
//! to scan here (same-named overloads, imported, `extern` / `rt_*`, a function
//! value, a trait or type-parameter method, `T.f(..)`). UFCS on a builtin
//! receiver (`n.f(a)` for an argument, `a.f(..)` for the receiver) resolves
//! only by bare name: a same-named function of THIS module is scanned, an
//! overload or an import of that name counts as a write. Other spellings
//! codegen may bind for a builtin receiver are not covered.
//! Reads, comparisons, captures, returns, stores into other holders and
//! hand-offs to read-only in-module bodies are not writes; sharing that remains
//! through such escapes is documented as open in the bug doc rather than paid
//! for with never-freed copies.
//!
//! "After" is the rest of the statement list, the rest of every enclosing
//! list, and the whole body (and `while` condition) of every enclosing loop.
//! An independent top-level rebinding of the local (`Let` / `r = ..`) ends the scan of the
//! list it appears in: the old buffer is no longer reachable through `r`.
//!
//! A store inside a loop copies like any other when the probe hits (the scan
//! covers enclosing loop bodies and conditions). The JIT can release the previous
//! scalar buffer on a whole-local replacement when array_move proves that
//! the literal is its sole holder. A temporary passed to a proven scalar
//! projection also cannot retain the array. Other holders need separate proofs.
//!
//! Arguments to a `mut` parameter are an alias by contract: the store before
//! the call is copied, the call itself never copies.

use std::collections::HashSet;

use super::array_move::{child_stmt_lists, expr_children, stmt_direct_exprs};
use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{HirExpr, HirExprKind, HirStmt, HirType, TypeId};
use crate::mir::effects::CallTarget;
use crate::mir::instructions::{MirInst, VReg};
use crate::mir::Terminator;

/// Builtin array methods that write their receiver in place. Any other
/// method on an array receiver (`len`, `sum`, `contains`, `map`, ..) reads it.
const MUTATING_METHODS: &[&str] = &[
    "push",
    "pop",
    "insert",
    "remove",
    "remove_at",
    "clear",
    "sort",
    "sort_by",
    "reverse",
    "set",
    "append",
    "extend",
    "push_all",
    "fill",
    "swap",
    "truncate",
    "resize",
    "retain",
    "dedup",
    "shift",
    "unshift",
    "splice",
    "write_span",
    "drain",
];

#[derive(Clone, Copy)]
struct Frame<'h> {
    /// Statements after the enclosing statement in its list.
    rest: &'h [HirStmt],
    /// Body of the enclosing statement when it is a loop (re-run).
    loop_body: Option<&'h [HirStmt]>,
    /// `while` condition (re-evaluated).
    loop_cond: Option<&'h HirExpr>,
}

pub(super) struct StoredArrayCopyPlanner<'p> {
    pub is_array: &'p dyn Fn(TypeId) -> bool,
    /// A class (reference) type, or a struct whose kind was never recorded:
    /// two places of this type may name the same object.
    pub is_ref: &'p dyn Fn(TypeId) -> bool,
    /// `(ty, c)`: a value of type `ty` can hold an object of class `c` below
    /// it (through fields, elements, variants), `c` itself excluded.
    pub reaches: &'p dyn Fn(TypeId, TypeId) -> bool,
    /// A builtin receiver (array, dict, tuple, `Option`/`Result`, scalar):
    /// only its `MUTATING_METHODS` write what it holds.
    pub builtin_receiver: &'p dyn Fn(TypeId) -> bool,
    scalar_projection: &'p dyn Fn(&str, &HirExpr) -> bool,
    /// `reads_param_only(callee, pos, nargs)`.
    pub ro: &'p dyn Fn(&str, usize, usize) -> bool,
    /// For `(callee, arg position)` naming a non-`mut` parameter of an in-module
    /// function with one definition: that body and the parameter's local index.
    pub callee_param: &'p dyn Fn(&str, usize) -> Option<(&'p [HirStmt], usize)>,
    /// `(callee, arg position)` names a `mut` parameter of an in-module function.
    pub mut_param: &'p dyn Fn(&str, usize) -> bool,
    /// `(receiver type, method, arg position)`: `None` for a builtin receiver
    /// method (it never writes an argument) unless a user free function of that
    /// name binds through UFCS, `Some(None)` when the call may
    /// write it (a `mut` parameter, or no single resolvable body: trait or
    /// type-parameter receiver, another module, overloads), else that body and
    /// the parameter's local index.
    pub method_param: &'p dyn Fn(TypeId, &str, usize) -> Option<Option<(&'p [HirStmt], usize)>>,
    /// `(receiver type, method)` for a free function bound through UFCS on a
    /// builtin receiver (the receiver is its first parameter): `None` when no
    /// user function of that name exists, `Some(None)` when it may write the
    /// receiver with no single body to scan, else that body and the index.
    pub ufcs_receiver: &'p dyn Fn(TypeId, &str) -> Option<Option<(&'p [HirStmt], usize)>>,
    /// `(receiver type, method)`: the single in-module body of that instance
    /// method and its `self` local index; `None` when there is no single body
    /// to scan (builtin, trait or type-parameter receiver, another module,
    /// overloads, a static method).
    pub method_self: &'p dyn Fn(TypeId, &str) -> Option<(&'p [HirStmt], usize)>,
    /// A callee with no single body in this module (same-named overloads,
    /// imported, `extern` / `rt_*`, a function-value global): it may write a
    /// by-value array argument.
    pub foreign_callee: &'p dyn Fn(&str) -> bool,
    /// For a value-struct type: the field-index paths (through value-struct
    /// fields only, as `AggregateCopy` deep-copies them) to its array fields.
    /// Empty for anything else.
    pub struct_arrays: &'p dyn Fn(TypeId) -> Vec<Vec<usize>>,
    /// The declared type of field `i` of struct type `ty`.
    pub struct_field_ty: &'p dyn Fn(TypeId, usize) -> Option<TypeId>,
    /// A value of the type cannot hold an array, dict or object handle
    /// (scalars, text, and structs / enums / tuples of them: `LocalId?`).
    pub no_buffer: &'p dyn Fn(TypeId) -> bool,
    /// Addresses of the stored value expressions that get `rt_array_copy`.
    pub out: HashSet<usize>,
    /// Stored value-struct places (expression address) and the array-field
    /// paths their copy gives a private buffer.
    pub out_struct: std::collections::HashMap<usize, Vec<Vec<usize>>>,
    /// Locals bound by a take of a put-back idiom (`put_back`) and the place
    /// they were taken from; their store back is not a store.
    takes: std::collections::HashMap<usize, HirExpr>,
    /// Every exempted take in the function (pass 1), once per object on its
    /// place: the root (with its local) and each class node below it (no
    /// local: another name can hold that object), with the steps from it.
    /// Writes through the taken local are writes to that place, which the
    /// `Changes` scans cannot see, so any other store from an overlapping
    /// place is copied (`taken_place_overlaps`).
    exempt: Vec<(Option<usize>, TypeId, Vec<Pat>)>,
    /// Declared types of the function's locals (`HirFunction::locals`): the
    /// type a `Let` copies as (`effective_declared_ty` in lowering_stmt.rs).
    pub local_tys: &'p [TypeId],
    /// A module global's type can hold an object of this class (or is erased).
    pub global_reaches: &'p dyn Fn(TypeId) -> bool,
    /// Store sites per source local (pass 1).
    pub stores: std::collections::HashMap<usize, usize>,
    pub counting: bool,
    /// Caller-visible roots can be observed even after their last local use.
    param_count: usize,
    /// Memoized by stable HIR body address and parameter index for this plan.
    writes: std::cell::RefCell<std::collections::HashMap<(usize, usize), bool>>,
    /// `owner_method_may_write`, memoized by method body address, the
    /// watched path below its `self` and the alias key.
    owner_writes: std::cell::RefCell<std::collections::HashMap<OwnerKey, bool>>,
    /// Owner-method scans in progress (a recursion edge back to one of them
    /// is assumed write-free), the lowest stack index such an edge hit in the
    /// current scan, and the provisional "no write" results that depend on
    /// an assumption still open (`owner_method_may_write`).
    owner_stack: std::cell::RefCell<Vec<OwnerKey>>,
    owner_low: std::cell::Cell<usize>,
    owner_pending: std::cell::RefCell<Vec<(OwnerKey, usize)>>,
    depth: std::cell::Cell<usize>,
}

type OwnerKey = (usize, Option<Vec<Pat>>, Option<(TypeId, Vec<Pat>)>);

/// How a scan looks at one local.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Probe<'w> {
    /// Written in place through a path that `Pat`-extends the watched one:
    /// the stored place (source side) or the store slot (holder side).
    /// The flag marks a holder probe: rebinding statements do not end its
    /// scan, because a holder's aliases (`holder_names`) are bound by them.
    /// The [`Alias`] key, when set, also matches writes through any other
    /// place that reaches the same class object.
    Changes(&'w [Pat], bool, Alias<'w>),
    /// Mentioned at all.
    Mentions,
}

/// The innermost class-typed object on a watched place and the steps from it
/// to the stored array (`r.live.data` with `live: Pixels` -> `(Pixels,
/// [data])`). Field paths below one root are disjoint storage only through
/// value steps: below a class step another place (`r.shadow`, a local `px`,
/// a global `G`, `xs[i].live`) may hold the same object, so a write through
/// any place reaching a `C` object and then the steps `S` may write the
/// stored array. `None` when the place has no class step.
/// Bug: doc/08_tracking/bug/db/stored_array_copy_planner_class_field_aliasing_2026-12-15.sdn
type Alias<'w> = Option<(TypeId, &'w [Pat])>;

/// One step of a watched place path.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Pat {
    Field(usize),
    Index,
    /// Any step (a slot whose exact position is not tracked).
    Any,
}

impl<'p> StoredArrayCopyPlanner<'p> {
    pub fn plan(&mut self, body: &[HirStmt]) {
        // Pass 1 counts the store sites of every source; pass 2 decides.
        self.counting = true;
        self.walk_list(body, &mut Vec::new());
        self.counting = false;
        self.takes.clear();
        self.walk_list(body, &mut Vec::new());
    }

    fn walk_list<'h>(&mut self, list: &'h [HirStmt], frames: &mut Vec<Frame<'h>>) {
        for (i, stmt) in list.iter().enumerate() {
            let rest = &list[i + 1..];
            self.plan_stmt(stmt, rest, frames);
            let (loop_body, loop_cond) = match stmt {
                HirStmt::While { body, condition, .. } => (Some(body.as_slice()), Some(condition)),
                HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => (Some(body.as_slice()), None),
                _ => (None, None),
            };
            for child in child_stmt_lists(stmt) {
                frames.push(Frame {
                    rest,
                    loop_body,
                    loop_cond,
                });
                self.walk_list(child, frames);
                frames.pop();
            }
        }
    }

    fn plan_stmt(&mut self, stmt: &HirStmt, rest: &[HirStmt], frames: &[Frame<'_>]) {
        match stmt {
            HirStmt::Let {
                local_index,
                ty,
                value: Some(value),
            } => {
                // A rebinding ends a take (re-added below when it is one).
                self.takes.remove(local_index);
                // `var v2 = v`: the binding copies the struct block (site G),
                // as the declared type; `val o: V? = v` copies nothing.
                // Lowering copies as the local's declared type (`effective_declared_ty`).
                let copy_ty = local_index
                    .checked_sub(self.param_count)
                    .and_then(|i| self.local_tys.get(i).copied())
                    .unwrap_or(*ty);
                if let Some((r, paths)) = self
                    .struct_local(value)
                    .filter(|(_, p)| (self.struct_arrays)(copy_ty) == *p)
                {
                    if r == *local_index {
                    } else if put_back(value, *local_index, rest, self) {
                        self.take(*local_index, value);
                    } else {
                        self.decide_struct(value, r, &paths, Some((*local_index, Vec::new())), rest, frames);
                    }
                }
                self.plan_expr(value, Some(*local_index), Some(Vec::new()), rest, frames)
            }
            HirStmt::Assign { target, value } => {
                let holder = assign_holder(target);
                // A rebinding ends a take (re-added below when it is one).
                let rebound = match target.kind {
                    HirExprKind::Local(b) => Some(b),
                    _ => None,
                };
                if let Some(b) = rebound {
                    self.takes.remove(&b);
                }
                // Lowering copies as the target's type (the value's when `ANY`).
                let copy_ty = if target.ty == TypeId::ANY { value.ty } else { target.ty };
                if let Some((r, paths)) = self
                    .struct_local(value)
                    .filter(|(_, p)| (self.struct_arrays)(copy_ty) == *p)
                {
                    // A field store of a value struct copies its block too, so
                    // the target's root is the holder (`w.b = v`).
                    // `b = self.builder` .. `self.builder = b` is a put-back too.
                    let taken = matches!(target.kind, HirExprKind::Local(b) if put_back(value, b, rest, self));
                    // The store back `P = b` of a take, with `b` dead after it,
                    // restores the slot `b` was taken from: no second holder.
                    let stored_back = matches!(value.kind, HirExprKind::Local(b)
                        if self.takes.get(&b).is_some_and(|p| p == target)
                            && !self.after(b, Probe::Mentions, rest, frames));
                    if !is_local(target, r) && !taken && !stored_back {
                        if let Some((h, slot)) = place_pats(target) {
                            self.decide_struct(value, r, &paths, Some((h, slot)), rest, frames);
                        }
                    }
                    if let (Some(b), true) = (rebound, taken) {
                        self.take(b, value);
                    }
                } else if let Some(r) = self.array_local(value) {
                    // `x = x` creates no second holder.
                    if holder.is_some() && !is_local(target, r) {
                        // The holder slot is the target place itself.
                        let slot = place_pats(target).map(|(_, p)| p).unwrap_or_default();
                        self.decide(value, r, holder.map(|h| (h, slot)), rest, frames);
                    }
                } else {
                    let prefix = place_pats(target).map(|(_, p)| p);
                    self.plan_expr(value, holder, prefix, rest, frames);
                }
                self.plan_expr(target, None, None, rest, frames);
            }
            _ => {
                for e in stmt_direct_exprs(stmt) {
                    self.plan_expr(e, None, None, rest, frames);
                }
            }
        }
    }

    /// Plan the container-literal stores inside `e`. `holder` is the local
    /// the whole expression is bound to, when known; `prefix` is the place
    /// path from that holder to `e` (`None` when `e` is not reachable from it
    /// by a plain path, e.g. a call argument).
    fn plan_expr(
        &mut self,
        e: &HirExpr,
        holder: Option<usize>,
        prefix: Option<Vec<Pat>>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        // Ignore the unused array in both passes. The proof admits only
        // leaf initializers, so there are no nested stores to plan.
        if let HirExprKind::Call { func, args } = &e.kind {
            if let (HirExprKind::Global(name), [literal]) = (&func.kind, args.as_slice()) {
                if e.ty == TypeId::I64 && !is_wrap_ctor(func) && (self.scalar_projection)(name, literal) {
                    return;
                }
            }
        }
        let step = |p: &Option<Vec<Pat>>, s: Pat| -> Option<Vec<Pat>> {
            p.as_ref().map(|p| {
                let mut p = p.clone();
                p.push(s);
                p
            })
        };
        // (child, its place path from the holder) for the slots of a literal.
        let slots: Vec<(&HirExpr, Option<Vec<Pat>>)> = match &e.kind {
            HirExprKind::StructInit { fields, .. } => fields
                .iter()
                .enumerate()
                .map(|(i, f)| (f, step(&prefix, Pat::Field(i))))
                .collect(),
            HirExprKind::Array(items) => items.iter().map(|v| (v, step(&prefix, Pat::Index))).collect(),
            HirExprKind::Dict(pairs) => pairs.iter().map(|(_, v)| (v, step(&prefix, Pat::Any))).collect(),
            HirExprKind::Call { func, args } if is_wrap_ctor(func) => {
                args.iter().map(|v| (v, step(&prefix, Pat::Any))).collect()
            }
            _ => Vec::new(),
        };
        // Lowering copies a value-struct place only as a struct-literal field
        // or a repeated array-literal element (`array_literal_dup_place`); a
        // dict value, wrapper payload or single element keeps the source block,
        // so there is no struct copy to give private buffers.
        // A struct-literal field copies as its DECLARED type (`P(o: v)` with
        // `o: V?` copies nothing).
        let struct_copied = |i: usize| match &e.kind {
            HirExprKind::StructInit { ty, fields } => (self.struct_field_ty)(*ty, i)
                .is_some_and(|d| (self.struct_arrays)(d) == (self.struct_arrays)(fields[i].ty)),
            HirExprKind::Array(items) => super::returned_struct_free::array_literal_dup_place(items, i),
            _ => false,
        };
        for (i, (v, slot)) in slots.iter().enumerate() {
            // An unknown path watches every write below the holder.
            if let Some(r) = self.array_local(v) {
                let slot = slot.clone().unwrap_or_else(|| vec![Pat::Any]);
                self.decide(v, r, holder.map(|h| (h, slot)), rest, frames);
            } else if let Some((r, paths)) = self.struct_local(v).filter(|_| struct_copied(i)) {
                let slot = slot.clone().unwrap_or_else(|| vec![Pat::Any]);
                self.decide_struct(v, r, &paths, holder.map(|h| (h, slot)), rest, frames);
            }
        }
        // `rows.push(a)`: the receiver becomes a holder of `a`.
        if let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        {
            if (self.is_array)(receiver.ty) && matches!(method.as_str(), "push" | "append" | "insert" | "unshift") {
                let h = place_pats(receiver).map(|(h, mut p)| {
                    p.push(Pat::Index);
                    (h, p)
                });
                for v in args {
                    if let Some(r) = self.array_local(v) {
                        self.decide(v, r, h.clone(), rest, frames);
                    }
                }
            }
        }
        // By-value argument to an in-module callee that may keep it (`wrap(a)`
        // stores `Some(a)`): copy when the caller writes the source afterwards.
        // A `mut` parameter is an alias by contract (copy-out), and an unknown
        // callee may declare one, so neither is copied.
        // (argument, the callee's parameter may reach the call's result).
        let passed: Vec<(&HirExpr, bool)> = match &e.kind {
            HirExprKind::Call { func, args } if !is_wrap_ctor(func) => match &func.kind {
                // The scalar-reader exemption holds only when no other
                // argument can reach (and so write) the buffer during the
                // call: `addret(mut xs, ys)` called as `addret(b, b)`.
                HirExprKind::Global(callee) => {
                    let sole_buffer = args.iter().filter(|a| !is_scalar(a.ty)).count() <= 1;
                    // A scalar result holds no buffer.
                    let result_holds = !is_scalar(e.ty);
                    args.iter()
                        .enumerate()
                        .filter(|(pos, _)| {
                            !(self.ro)(callee, *pos, args.len()) && self.callee_keeps_param(callee, *pos, sole_buffer)
                        })
                        .map(|(pos, a)| (a, result_holds && self.param_may_reach_result(callee, pos)))
                        .collect()
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        // The call result may hold an argument its callee keeps, so when the
        // call is the whole value stored at a known place (`var w = mk(v)`:
        // holder `w`, slot below the place unknown) that holder is the
        // argument's holder too: a write through `w.a` must not show through
        // `v`. One place kept twice by the same call (`mk(v, v)`) leaves the
        // result holding one buffer twice, which no later write can tell
        // apart wherever the result goes, so every occurrence after the first
        // is copied outright. Arguments whose parameter cannot reach the
        // result (only read, or iterated) keep the base rule.
        let places: Vec<Option<(usize, Vec<Pat>)>> = passed
            .iter()
            .map(|(v, reach)| if *reach { self.array_local(v).and_then(|_| place_pats(v)) } else { None })
            .collect();
        let result_holder = match (holder, &prefix) {
            (Some(h), Some(p)) => {
                let mut slot = p.clone();
                slot.push(Pat::Any);
                Some((h, slot))
            }
            _ => None,
        };
        for (i, (v, reach)) in passed.iter().enumerate() {
            let Some(r) = self.array_local(v) else { continue };
            if !*reach {
                self.decide(v, r, None, rest, frames);
                continue;
            }
            if !self.counting && places[i].is_some() && places[..i].contains(&places[i]) {
                self.out.insert(*v as *const HirExpr as usize);
                continue;
            }
            self.decide(v, r, result_holder.clone(), rest, frames);
        }
        // Lambda / block bodies are not planned (status quo there).
        if matches!(
            e.kind,
            HirExprKind::Lambda { .. } | HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. }
        ) {
            return;
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            let child_prefix = slots
                .iter()
                .find(|(v, _)| std::ptr::eq(*v, c))
                .and_then(|(_, p)| p.clone());
            self.plan_expr(c, holder, child_prefix, rest, frames);
        }
    }

    fn decide(
        &mut self,
        v: &HirExpr,
        r: usize,
        holder: Option<(usize, Vec<Pat>)>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if self.counting {
            *self.stores.entry(r).or_insert(0) += 1;
            return;
        }
        let src = place_pats(v).map(|(_, p)| p).unwrap_or_default();
        let alias = self.alias_key(v);
        let alias = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        if self.needs_copy(r, &src, alias, holder.as_ref(), false, rest, frames) {
            self.out.insert(v as *const HirExpr as usize);
        }
    }

    /// A value-struct place `v` (rooted at local `r`) stored into `holder`'s
    /// slot: the struct block is copied by lowering, but its array fields
    /// would stay one buffer. Each array field path `F` is decided like a
    /// stored array `v.F` held at `slot.F`.
    /// Bug: doc/08_tracking/bug/db/value_struct_stored_twice_shares_array_field_2026-12-15.sdn
    fn decide_struct(
        &mut self,
        v: &HirExpr,
        r: usize,
        paths: &[Vec<usize>],
        holder: Option<(usize, Vec<Pat>)>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if self.counting {
            *self.stores.entry(r).or_insert(0) += 1;
            return;
        }
        let base = place_pats(v).map(|(_, p)| p).unwrap_or_default();
        let alias = self.alias_key(v);
        let mut hit = Vec::new();
        for path in paths {
            let below =
                |p: &[Pat]| -> Vec<Pat> { p.iter().copied().chain(path.iter().map(|i| Pat::Field(*i))).collect() };
            let src = below(&base);
            let alias = alias.as_ref().map(|(c, s)| (*c, below(s)));
            let holder = holder.as_ref().map(|(h, slot)| (*h, below(slot)));
            if self.needs_copy(
                r,
                &src,
                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                holder.as_ref(),
                true,
                rest,
                frames,
            ) {
                hit.push(path.clone());
            }
        }
        if !hit.is_empty() {
            self.out_struct.insert(v as *const HirExpr as usize, hit);
        }
    }

    /// The stored place `src` of local `r` (alias key `alias`) held at
    /// `holder`'s slot needs a private buffer.
    fn needs_copy(
        &self,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        holder: Option<&(usize, Vec<Pat>)>,
        escape: bool,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        // The cheap liveness test runs before the holder-name fixpoint.
        self.taken_place_overlaps(r, src, alias)
            || self.after(r, Probe::Changes(src, false, alias), rest, frames)
            || (r < self.param_count
                || self.after(r, Probe::Mentions, rest, frames)
                // `val p = P(arr: a); b = a; b[0] = 9`: another container
                // already holds the buffer the new holder writes.
                || self.stores.get(&r).is_some_and(|n| *n >= 2))
                && holder.is_some_and(|(h, slot)| {
                    // The holder, or a name it is later bound to (`rows2 = rows`,
                    // `var al = st`: a shallow copy shares what it holds), is
                    // written below the slot.
                    *h != r
                        && holder_names(*h, slot, rest, frames).map_or(true, |names| {
                            names.into_iter().any(|(n, s)| {
                                self.after(n, Probe::Changes(&s, true, None), rest, frames)
                                    || escape && self.holder_escapes_after(n, rest, frames)
                            })
                        })
                })
    }

    /// Record the exempted take `b = P` (`put_back`).
    fn take(&mut self, b: usize, place: &HirExpr) {
        if self.counting {
            if let (Some((chain, pats)), Some(r)) = (place_chain(place), root_local(place)) {
                self.exempt.push((Some(r), chain[0].ty, pats.clone()));
                for i in 1..chain.len() - 1 {
                    if (self.is_ref)(chain[i].ty) {
                        self.exempt.push((None, chain[i].ty, pats[i..].to_vec()));
                    }
                }
            }
        }
        self.takes.insert(b, place.clone());
    }

    /// The stored place `src` of `r` (alias key `alias`) overlaps a place an
    /// exempted take writes in place through its taken local: `val snap =
    /// self.builder; var b = self.builder; b.emit(1); self.builder = b`.
    fn taken_place_overlaps(&self, r: usize, src: &[Pat], alias: Alias<'_>) -> bool {
        let overlap = |a: &[Pat], b: &[Pat]| pats_prefix(a, b) || pats_prefix(b, a);
        self.exempt.iter().any(|(er, ety, ep)| {
            (*er == Some(r) && overlap(ep, src)) || alias.is_some_and(|(c, s)| c == *ety && overlap(ep, s))
        })
    }

    /// The callee keeps its parameter without writing it in place. A callee
    /// that writes it shares the caller's array, as the tree-walk interpreter
    /// does (`fn set_at(data, i, v): data[i] = v` is seen by the caller).
    /// A callee that only reads scalar elements and the length of the
    /// parameter cannot keep it, so the argument is no store: copying it there
    /// leaked one whole buffer per call (`_tldrp_slice_bytes(bytes, ..)` in a
    /// loop, 0.7 -> 7.1 GB; release_stage2_parse_rss_jump_7gb_2026-12-14).
    /// `sole_buffer`: no other argument of the call is non-scalar, so nothing
    /// else can write the buffer while the callee reads it.
    fn callee_keeps_param(&self, callee: &str, pos: usize, sole_buffer: bool) -> bool {
        (self.callee_param)(callee, pos).is_some_and(|(body, idx)| {
            !self.param_written(body, idx) && !(sole_buffer && param_only_scalar_reads(body, idx))
        })
    }

    /// The parameter may reach the callee's result: false only when its
    /// single in-module body uses it for scalar reads (`xs[i]`, `xs.len()`)
    /// or as the iterable of a `for` loop, none of which can hand its buffer
    /// to the result. No single body counts as reaching.
    fn param_may_reach_result(&self, callee: &str, pos: usize) -> bool {
        (self.callee_param)(callee, pos).map_or(true, |(body, idx)| !body.iter().all(|s| stmt_not_retained(s, idx)))
    }

    /// A non-mut parameter can still write through the shared handle. Keep
    /// that call aliased, but snapshot earlier stores before such a call.
    fn param_written(&self, body: &[HirStmt], idx: usize) -> bool {
        let key = (body.as_ptr() as usize, idx);
        if let Some(hit) = self.writes.borrow().get(&key) {
            return *hit;
        }
        let depth = self.depth.get();
        if depth >= 16 {
            return true;
        }
        // Treat recursive edges as potential writes until the scan completes.
        self.writes.borrow_mut().insert(key, true);
        self.depth.set(depth + 1);
        let hit = self.scan_list(body, idx, Probe::Changes(&[], false, None));
        self.depth.set(depth);
        self.writes.borrow_mut().insert(key, hit);
        hit
    }

    /// Method `method` of `recv` may write the place `watch` below its `self`.
    /// Cleared only when its single in-module body never mentions a `self`
    /// place overlapping `watch` (a mention, not only a syntactic write: the
    /// take-off `var a = self.pixels; a[i] = v; self.pixels = a` writes it
    /// through an alias), never lets bare `self` escape, and every method it
    /// calls on `self` is cleared the same way. No single body and the depth
    /// cap count as a write.
    ///
    /// Recursion (`scan_token -> handle_indentation -> scan_token`) is the
    /// least fixpoint: an edge back to a method still being scanned assumes
    /// it writes nothing. A write found under that assumption is a real
    /// write; a "no write" result is final only once every assumption it
    /// used is closed (its own scan, or an ancestor's that ends "no write").
    /// Counting every cycle as a write copied CoreLexer.source_chars per
    /// token (stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16).
    /// `watch` is `None` when `self` is not on the watched path, only a
    /// holder of an object of the alias class somewhere below it.
    fn owner_method_may_write(&self, recv: TypeId, method: &str, watch: Option<&[Pat]>, alias: Alias<'_>) -> bool {
        let Some((body, me)) = (self.method_self)(recv, method) else {
            return true;
        };
        let key = (
            body.as_ptr() as usize,
            watch.map(|w| w.to_vec()),
            alias.map(|(c, s)| (c, s.to_vec())),
        );
        if let Some(hit) = self.owner_writes.borrow().get(&key) {
            return *hit;
        }
        if let Some(open) = self.owner_stack.borrow().iter().position(|k| *k == key) {
            self.owner_low.set(self.owner_low.get().min(open));
            return false;
        }
        // A provisional "no write" still waiting on an open scan is reused
        // with the assumption it rests on: rescanning it from every sibling
        // was factorial in a clique of read-only methods.
        if let Some((_, low)) = self.owner_pending.borrow().iter().find(|(k, _)| *k == key) {
            self.owner_low.set(self.owner_low.get().min(*low));
            return false;
        }
        let depth = self.depth.get();
        if depth >= 16 {
            return true;
        }
        let at = self.owner_stack.borrow().len();
        self.owner_stack.borrow_mut().push(key.clone());
        let outer_low = self.owner_low.replace(usize::MAX);
        let pending_mark = self.owner_pending.borrow().len();
        self.depth.set(depth + 1);
        let hit = body.iter().any(|s| self.self_stmt_touches(s, me, watch, alias));
        self.depth.set(depth);
        self.owner_stack.borrow_mut().pop();
        let low = self.owner_low.get();
        if hit {
            // Provisional "no write" results below may have assumed this
            // method writes nothing: drop them, they are rescanned on demand.
            self.owner_pending.borrow_mut().truncate(pending_mark);
            self.owner_writes.borrow_mut().insert(key, true);
        } else if low >= at {
            // Every assumption made in this scan is closed, and it held.
            let settled: Vec<(OwnerKey, usize)> = self.owner_pending.borrow_mut().drain(pending_mark..).collect();
            let mut writes = self.owner_writes.borrow_mut();
            for (k, _) in settled {
                writes.insert(k, false);
            }
            writes.insert(key, false);
        } else {
            // What this scan settled rests on its own open assumptions now.
            let mut pending = self.owner_pending.borrow_mut();
            for (_, l) in pending[pending_mark..].iter_mut() {
                *l = (*l).min(low);
            }
            pending.push((key, low));
        }
        let closed = !hit && low >= at;
        self.owner_low.set(if closed { outer_low } else { outer_low.min(low) });
        hit
    }

    fn self_stmt_touches(&self, stmt: &HirStmt, me: usize, watch: Option<&[Pat]>, alias: Alias<'_>) -> bool {
        // An assignment target is a write, never a read: its own place gets
        // no scalar-read exemption (`self.chars[i] = c`).
        if let HirStmt::Assign { target, value } = stmt {
            return self.self_place_touches(target, me, watch, alias)
                || self.self_expr_touches(value, me, watch, alias);
        }
        matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == me)
            || stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| self.self_expr_touches(e, me, watch, alias))
            || child_stmt_lists(stmt)
                .into_iter()
                .any(|l| l.iter().any(|s| self.self_stmt_touches(s, me, watch, alias)))
    }

    fn self_expr_touches(&self, e: &HirExpr, me: usize, watch: Option<&[Pat]>, alias: Alias<'_>) -> bool {
        match &e.kind {
            // A scalar element read (`self.chars[i]`) or a length read
            // (`self.chars.len()`) of a builtin array place reads the buffer
            // and cannot write it or hand it on: only the index expressions
            // along the place can reach `self`. Without this, every owner
            // method that merely read a watched array field counted as a
            // write, and `var n = lexer; n.scan_token()` copied the whole
            // per-char source array on every token
            // (stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16).
            HirExprKind::Index { receiver, index }
                if is_scalar(e.ty) && (self.is_array)(receiver.ty) && place_root(receiver).is_some() =>
            {
                self.self_expr_touches(index, me, watch, alias) || self.place_indices_touch(receiver, me, watch, alias)
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if (method == "len" || method == "is_empty")
                && (self.is_array)(receiver.ty)
                && place_root(receiver).is_some() =>
            {
                args.iter().any(|a| self.self_expr_touches(a, me, watch, alias))
                    || self.place_indices_touch(receiver, me, watch, alias)
            }
            // `&self.chars[i]` may be written through: no read exemption.
            HirExprKind::Ref(inner) => self.self_place_touches(inner, me, watch, alias),
            _ => self.self_place_touches(e, me, watch, alias),
        }
    }

    /// The index expressions along place `e` (`self.rows[i].cells[j]`: `i`,
    /// `j`) touch `self`; the place's own steps are a read.
    fn place_indices_touch(&self, e: &HirExpr, me: usize, watch: Option<&[Pat]>, alias: Alias<'_>) -> bool {
        let mut cur = e;
        loop {
            match &cur.kind {
                HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                HirExprKind::Index { receiver, index } => {
                    if self.self_expr_touches(index, me, watch, alias) {
                        return true;
                    }
                    cur = receiver;
                }
                _ => return false,
            }
        }
    }

    /// `self_expr_touches` without the read exemptions, for write contexts.
    fn self_place_touches(&self, e: &HirExpr, me: usize, watch: Option<&[Pat]>, alias: Alias<'_>) -> bool {
        // A bare object of the alias class (a local, a parameter, a global)
        // escapes like bare `self`.
        let alias_object = |e: &HirExpr| alias.is_some_and(|(c, _)| e.ty == c);
        match &e.kind {
            // Bare `self` anywhere else (an argument, a binding, a return)
            // escapes to code not scanned here.
            HirExprKind::Local(x) => *x == me || alias_object(e),
            HirExprKind::Global(_) => alias_object(e),
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if is_local(receiver, me) => {
                args.iter().any(|a| self.self_expr_touches(a, me, watch, alias))
                    || self.owner_method_may_write(receiver.ty, method, watch, alias)
            }
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } if place_root(e).is_some() => {
                // Any place reaching an object of the alias class, then
                // overlapping the steps to the stored array (`self.shadow.data`
                // when `self.live` may be the same `Pixels`, `G.data`).
                if alias.is_some_and(|(c, s)| {
                    self.alias_rests(e, c)
                        .iter()
                        .any(|w| pats_prefix(w, s) || pats_prefix(s, w))
                }) {
                    return true;
                }
                if let (Some(watch), Some(me_root)) = (watch, root_local(e)) {
                    let path = place_pats(e).map(|(_, p)| p).unwrap_or_default();
                    if me_root == me && (pats_prefix(&path, watch) || pats_prefix(watch, &path)) {
                        return true;
                    }
                }
                // A disjoint place: only its index expressions can reach `self`.
                let mut cur = e;
                loop {
                    match &cur.kind {
                        HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                        HirExprKind::Index { receiver, index } => {
                            if self.self_expr_touches(index, me, watch, alias) {
                                return true;
                            }
                            cur = receiver;
                        }
                        _ => return false,
                    }
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(|s| self.self_stmt_touches(s, me, watch, alias))
            }
            // A closure body may run later, with its captures numbered apart
            // from this body's locals.
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => true,
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .any(|c| self.self_expr_touches(c, me, watch, alias))
            }
        }
    }

    /// An array-typed local, or a field/index place rooted at a local (`st.data`,
    /// `w[0]`): the root local is what later writes are checked against.
    fn array_local(&self, v: &HirExpr) -> Option<usize> {
        if !(self.is_array)(v.ty) {
            return None;
        }
        match v.kind {
            HirExprKind::Local(r) => Some(r),
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } => root_local(v),
            _ => None,
        }
    }

    /// A value-struct place rooted at a local whose copy holds array fields:
    /// the root local and the field paths to those arrays.
    fn struct_local(&self, v: &HirExpr) -> Option<(usize, Vec<Vec<usize>>)> {
        if !matches!(
            v.kind,
            HirExprKind::Local(_) | HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. }
        ) {
            return None;
        }
        let paths = (self.struct_arrays)(v.ty);
        if paths.is_empty() {
            return None;
        }
        root_local(v).map(|r| (r, paths))
    }

    /// The alias key of stored place `v`: its innermost class-typed object
    /// (the root included) and the steps from it to `v`.
    fn alias_key(&self, v: &HirExpr) -> Option<(TypeId, Vec<Pat>)> {
        let (chain, pats) = place_chain(v)?;
        // The last node is the stored array itself.
        (0..chain.len() - 1)
            .rev()
            .find(|i| (self.is_ref)(chain[*i].ty))
            .map(|i| (chain[i].ty, pats[i..].to_vec()))
    }

    /// For every object of class `c` on place `e` (the root included), the
    /// steps from it to the end of `e`.
    fn alias_rests(&self, e: &HirExpr, c: TypeId) -> Vec<Vec<Pat>> {
        let Some((chain, pats)) = place_chain(e) else {
            return Vec::new();
        };
        chain
            .iter()
            .enumerate()
            .filter(|(_, n)| n.ty == c)
            .map(|(i, _)| pats[i..].to_vec())
            .collect()
    }

    /// `x.method(..)` writes the stored array through an alias of its class
    /// object: a mutating builtin on a place at or below the array, or an owner
    /// method of an object at or above it that may write the rest of the path.
    fn alias_method_writes(&self, receiver: &HirExpr, method: &str, probe: Probe<'_>) -> bool {
        let Probe::Changes(_, _, Some((c, s))) = probe else {
            return false;
        };
        self.alias_rests(receiver, c).iter().any(|w| {
            if (self.is_array)(receiver.ty) {
                pats_prefix(s, w) && MUTATING_METHODS.contains(&method)
            } else {
                pats_prefix(w, s) && self.owner_method_may_write(receiver.ty, method, Some(&s[w.len()..]), Some((c, s)))
            }
        }) || !(self.is_array)(receiver.ty)
            && (self.reaches)(receiver.ty, c)
            && if (self.builtin_receiver)(receiver.ty) {
                // `d.get(k)` / `opt.is_some()` on a builtin holder reads it;
                // only a mutating builtin can store into or take from it.
                MUTATING_METHODS.contains(&method)
            } else {
                // `r2.poke_live()`: a holder of a `C` object below its `self`.
                self.owner_method_may_write(receiver.ty, method, None, Some((c, s)))
            }
    }

    /// Argument `a` is (inside, or an owner of) the watched place of `r`, or
    /// of an alias of its class object, so a callee writing it writes that place.
    fn arg_reaches(&self, a: &HirExpr, r: usize, probe: Probe<'_>) -> bool {
        let Probe::Changes(watch, _, alias) = probe else {
            return false;
        };
        !is_scalar(a.ty)
            && (root_local(a) == Some(r)
                && place_pats(a).is_some_and(|(_, w)| pats_prefix(watch, &w) || pats_prefix(&w, watch))
                || alias.is_some_and(|(c, s)| {
                    // `poke(r2)` with `r2` holding a `C` object below it.
                    (self.reaches)(a.ty, c)
                        || self
                            .alias_rests(a, c)
                            .iter()
                            .any(|w| pats_prefix(s, w) || pats_prefix(w, s))
                }))
    }

    fn after(&self, r: usize, probe: Probe<'_>, rest: &[HirStmt], frames: &[Frame<'_>]) -> bool {
        if self.scan_list(rest, r, probe) {
            return true;
        }
        for f in frames.iter().rev() {
            if let Some(body) = f.loop_body {
                if f.loop_cond.is_some_and(|c| self.expr_hits(c, r, probe)) || self.scan_list(body, r, probe) {
                    return true;
                }
            }
            if self.scan_list(f.rest, r, probe) {
                return true;
            }
        }
        false
    }

    /// Scan `list` in order; only an independent rebinding kills the old handle.
    fn scan_list(&self, list: &[HirStmt], r: usize, probe: Probe<'_>) -> bool {
        for stmt in list {
            let rebinds = match stmt {
                HirStmt::Let { local_index, .. } => *local_index == r,
                HirStmt::Assign { target, value } => {
                    matches!(target.kind, HirExprKind::Local(t) if t == r) && !mentions(value, r)
                }
                _ => false,
            };
            // The rebinding's own value is evaluated before it takes effect.
            if self.stmt_hits(stmt, r, probe) {
                return true;
            }
            // Rebinding `r` does not end the other holders of an aliased
            // class object.
            if rebinds && !matches!(probe, Probe::Changes(_, true, _) | Probe::Changes(_, _, Some(_))) {
                return false;
            }
        }
        false
    }

    /// Holder `h` of a value-struct copy (or a name bound to it) leaves the
    /// function after this point: returned, the final value of a list, stored
    /// anywhere but a bare local alias (`holder_names` follows those), or
    /// passed as a call argument. Whoever gets it may write its array fields,
    /// so they need private buffers even when this function only reads them
    /// (fable review of the read-only elision: `var n = l; n.step(); n` handed
    /// the caller `l`'s buffer and `m.grow()` grew `l`).
    fn holder_escapes_after(&self, h: usize, rest: &[HirStmt], frames: &[Frame<'_>]) -> bool {
        self.list_escapes(rest, h)
            || frames
                .iter()
                .any(|f| f.loop_body.is_some_and(|b| self.list_escapes(b, h)) || self.list_escapes(f.rest, h))
    }

    fn list_escapes(&self, list: &[HirStmt], h: usize) -> bool {
        list.iter().enumerate().any(|(at, stmt)| {
            let carries = |v: &HirExpr| mentions(v, h) && !(self.no_buffer)(v.ty);
            let stored = match stmt {
                HirStmt::Return(Some(v)) => carries(v),
                HirStmt::Expr(v) => at + 1 == list.len() && carries(v),
                HirStmt::Let { value: Some(v), .. } => !is_local(v, h) && carries(v),
                HirStmt::Assign { target, value } => {
                    !(is_local(value, h) && matches!(target.kind, HirExprKind::Local(_))) && carries(value)
                }
                _ => false,
            };
            stored
                || stmt_direct_exprs(stmt).into_iter().any(|e| self.arg_carries(e, h))
                || child_stmt_lists(stmt).into_iter().any(|l| self.list_escapes(l, h))
        })
    }

    /// A call or method-call argument inside `e` carries `h`'s buffers.
    fn arg_carries(&self, e: &HirExpr, h: usize) -> bool {
        let args = match &e.kind {
            HirExprKind::Call { args, .. } | HirExprKind::MethodCall { args, .. } => args.as_slice(),
            _ => &[],
        };
        if args.iter().any(|a| mentions(a, h) && !(self.no_buffer)(a.ty)) {
            return true;
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        children.into_iter().any(|c| self.arg_carries(c, h))
    }

    fn stmt_hits(&self, stmt: &HirStmt, r: usize, probe: Probe<'_>) -> bool {
        match stmt {
            HirStmt::Let { value, .. } => match value {
                // `val b = r` copies (or moves a dead `r`): not a write.
                Some(v) if is_local(v, r) => probe == Probe::Mentions,
                Some(v) => self.expr_hits(v, r, probe),
                None => false,
            },
            HirStmt::Assign { target, value } => {
                if let Probe::Changes(watch, _, alias) = probe {
                    // A write strictly below the watched place writes its buffer,
                    // through `r` or through any place holding its class object.
                    if place_pats(target)
                        .is_some_and(|(t, w)| t == r && w.len() > watch.len() && pats_prefix(watch, &w))
                        || alias.is_some_and(|(c, s)| {
                            self.alias_rests(target, c)
                                .iter()
                                .any(|w| w.len() > s.len() && pats_prefix(s, w))
                        })
                    {
                        return true;
                    }
                }
                let target_hits = match &target.kind {
                    HirExprKind::Local(_) => false,
                    _ => self.place_hits(target, r, probe),
                };
                let value_hits = if is_local(value, r) {
                    // A store of `r` is planned on its own.
                    probe == Probe::Mentions
                } else {
                    self.expr_hits(value, r, probe)
                };
                target_hits || value_hits
            }
            HirStmt::For { iterable, body, .. } => {
                let iter_hits = if is_local(iterable, r) {
                    probe == Probe::Mentions
                } else {
                    self.expr_hits(iterable, r, probe)
                };
                iter_hits || self.scan_list(body, r, probe)
            }
            _ => {
                stmt_direct_exprs(stmt).into_iter().any(|e| self.expr_hits(e, r, probe))
                    || child_stmt_lists(stmt).into_iter().any(|l| self.scan_list(l, r, probe))
            }
        }
    }

    /// The index/receiver sub-expressions of an assignment target.
    fn place_hits(&self, target: &HirExpr, r: usize, probe: Probe<'_>) -> bool {
        match &target.kind {
            HirExprKind::Index { receiver, index } => {
                self.place_hits(receiver, r, probe) || self.expr_hits(index, r, probe)
            }
            HirExprKind::FieldAccess { receiver, .. } => self.place_hits(receiver, r, probe),
            HirExprKind::Local(x) => probe == Probe::Mentions && *x == r,
            _ => self.expr_hits(target, r, probe),
        }
    }

    fn expr_hits(&self, e: &HirExpr, r: usize, probe: Probe<'_>) -> bool {
        if probe == Probe::Mentions {
            return mentions(e, r);
        }
        // POSITIVE mutation only: reads, comparisons, captures, returns,
        // stores into other holders and read-only hand-offs are not writes.
        match &e.kind {
            HirExprKind::MethodCall { receiver, method, .. } if self.alias_method_writes(receiver, method, probe) => {
                true
            }
            // A user method writing its by-value parameter writes the
            // caller's array, exactly like `set_at(a, ..)` below.
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.iter().enumerate().any(|(pos, a)| {
                self.arg_reaches(a, r, probe)
                    && (self.method_param)(receiver.ty, method, pos).is_some_and(|p| {
                        p.map_or(true, |(body, idx)| self.param_written(body, idx))
                    })
            }) =>
            {
                true
            }
            // UFCS free function writing its first parameter writes the receiver.
            HirExprKind::MethodCall { receiver, method, .. }
                if self.arg_reaches(receiver, r, probe)
                    && (self.ufcs_receiver)(receiver.ty, method)
                        .is_some_and(|p| p.map_or(true, |(body, idx)| self.param_written(body, idx))) =>
            {
                true
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if root_local(receiver) == Some(r) => {
                let deep = matches!(probe, Probe::Changes(watch, _, _)
                    if place_pats(receiver).is_some_and(|(_, w)| pats_prefix(watch, &w)));
                // A user method on an enclosing object can write its array
                // field -- unless its body (and every method it calls on
                // `self`) never touches the watched path below `self`: a
                // scalar-field setter after `S(buf: self.live.pixels)` copied
                // the whole buffer per call
                // (fresh_seed_prepare_text_copies_atlas_2026-12-15).
                let owner = !(self.is_array)(receiver.ty)
                    && match probe {
                        Probe::Changes(watch, _, alias) => place_pats(receiver).is_some_and(|(_, w)| {
                            pats_prefix(&w, watch)
                                && self.owner_method_may_write(receiver.ty, method, Some(&watch[w.len()..]), alias)
                        }),
                        Probe::Mentions => false,
                    };
                owner || deep && MUTATING_METHODS.contains(&method.as_str())
                    || args.iter().any(|a| self.expr_hits(a, r, probe))
            }
            HirExprKind::Call { func, args }
                if matches!(&func.kind, HirExprKind::Global(callee)
                if args.iter().enumerate().any(|(pos, a)| {
                    self.arg_reaches(a, r, probe)
                            && ((self.mut_param)(callee, pos)
                                || (self.foreign_callee)(callee)
                                || (self.callee_param)(callee, pos)
                                    .is_some_and(|(body, idx)| self.param_written(body, idx)))
                })) =>
            {
                true
            }
            // A callee with no body to scan -- a function value (`cb(a)`) or a
            // trait static on a type parameter (`T.poke(a)`) -- may write.
            HirExprKind::Call { func, args }
                if !matches!(func.kind, HirExprKind::Global(_))
                    && args.iter().any(|a| self.arg_reaches(a, r, probe)) =>
            {
                true
            }
            HirExprKind::TypeParamStaticCall { args, .. } if args.iter().any(|a| self.arg_reaches(a, r, probe)) => true,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(|s| self.stmt_hits(s, r, probe))
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(|c| self.expr_hits(c, r, probe))
            }
        }
    }
}

impl<'a> MirLowerer<'a> {
    /// Read-only callees can return or retain an array. Require a single
    /// direct i64 projection and check the exact constructor and field types.
    fn literal_scalar_projection(&self, name: &str, literal: &HirExpr) -> bool {
        let HirExprKind::StructInit { ty, fields } = &literal.kind else {
            return false;
        };
        if *ty != literal.ty || self.private_dup_overloads.contains_key(name) {
            return false;
        }
        let (Some(f), Some(registry)) = (self.hir_functions_by_name.get(name), self.type_registry) else {
            return false;
        };
        // An injected constructor can observe or retain the array before projection.
        if !registry.get_type_name(*ty).is_some_and(|name| {
            self.type_value_kinds.get(name) == Some(&true)
                && !self.inject_functions.contains_key(&format!("{name}.new"))
        }) {
            return false;
        }
        let [param] = f.params.as_slice() else { return false };
        if param.name == "self"
            || param.ty != *ty
            || param.is_mutable()
            || param.inject
            || f.return_type != TypeId::I64
            || f.contract.is_some()
            || !f.generic_params.is_empty()
            || f.has_suspension
        {
            return false;
        }
        let [HirStmt::Expr(result) | HirStmt::Return(Some(result))] = f.body.as_slice() else {
            return false;
        };
        let HirExprKind::FieldAccess { receiver, field_index } = &result.kind else {
            return false;
        };
        let Some(HirType::Struct {
            fields: layout,
            has_snapshot: false,
            is_generic_template: false,
            generic_params,
            type_bindings,
            ..
        }) = registry.get(*ty) else {
            return false;
        };
        result.ty == TypeId::I64
            && receiver.ty == *ty
            && matches!(receiver.kind, HirExprKind::Local(0))
            && generic_params.is_empty()
            && type_bindings.is_empty()
            && layout.get(*field_index).is_some_and(|(_, t)| *t == TypeId::I64)
            && fields.len() == layout.len()
            && fields.iter().zip(layout).all(|(value, (_, declared))| {
                if *declared == TypeId::I64 {
                    value.ty == TypeId::I64 && matches!(value.kind, HirExprKind::Local(_) | HirExprKind::Integer(_))
                } else {
                    matches!(value.kind, HirExprKind::Local(_))
                        && registry.get_array_element(*declared) == Some(TypeId::I64)
                        && registry.get_array_element(value.ty) == Some(TypeId::I64)
                }
            })
    }

    /// The stored array-local values in `body` that need a private copy.
    pub(super) fn plan_stored_array_copies(
        &self,
        body: &[HirStmt],
        param_count: usize,
        local_tys: &[TypeId],
    ) -> (HashSet<usize>, std::collections::HashMap<usize, Vec<Vec<usize>>>) {
        let Some(registry) = self.type_registry else {
            return Default::default();
        };
        let is_array = |ty: TypeId| registry.get_array_element(ty).is_some();
        // A struct not known to be a value struct may be shared by reference.
        let is_ref = |ty: TypeId| match registry.get(ty) {
            Some(HirType::Struct { name, .. }) => self.type_value_kinds.get(name) != Some(&true),
            Some(HirType::ExternClass { .. }) => true,
            _ => false,
        };
        // Memoized per type registry (cleared where it is set), not per function.
        let reach_memo = &self.stored_array_reach_memo;
        let reaches = |ty: TypeId, c: TypeId| -> bool {
            if let Some(hit) = reach_memo.borrow().get(&(ty, c)) {
                return *hit;
            }
            let mut seen = HashSet::new();
            let mut stack = vec![ty];
            let mut hit = false;
            while let Some(t) = stack.pop() {
                if !seen.insert(t) {
                    continue;
                }
                let inner: Vec<TypeId> = match registry.get(t) {
                    Some(HirType::Struct { fields, .. }) => fields.iter().map(|(_, f)| *f).collect(),
                    Some(HirType::Enum { variants, .. }) => {
                        variants.iter().flat_map(|(_, v)| v.iter().flatten().copied()).collect()
                    }
                    Some(HirType::Array { element, .. }) => vec![*element],
                    Some(HirType::Dict { key, value }) => vec![*key, *value],
                    Some(HirType::Tuple(items)) | Some(HirType::Union { variants: items }) => items.clone(),
                    Some(HirType::LabeledTuple(items)) => items.iter().map(|(_, t)| *t).collect(),
                    Some(HirType::Pointer { inner, .. }) => vec![*inner],
                    _ => Vec::new(),
                };
                if inner.contains(&c) {
                    hit = true;
                    break;
                }
                stack.extend(inner);
            }
            reach_memo.borrow_mut().insert((ty, c), hit);
            hit
        };
        let summary = &self.borrow_summary;
        let ro = |callee: &str, pos: usize, nargs: usize| summary.reads_param_only(callee, pos, nargs);
        let callee_param = |callee: &str, pos: usize| -> Option<(&[HirStmt], usize)> {
            if self.private_dup_overloads.contains_key(callee) {
                return None;
            }
            let f = self.hir_functions_by_name.get(callee)?;
            let (idx, p) = f.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(pos)?;
            (!p.is_mutable()).then_some((f.body.as_slice(), idx))
        };
        let mut_param = |callee: &str, pos: usize| {
            !self.private_dup_overloads.contains_key(callee)
                && self.hir_functions_by_name.get(callee).is_some_and(|f| {
                    f.params
                        .iter()
                        .filter(|p| p.name != "self")
                        .nth(pos)
                        .is_some_and(|p| p.is_mutable())
                })
        };
        // A free function bound through UFCS on a builtin receiver: `None` when
        // no user function of that name exists (a builtin method), `Some(None)`
        // when it may write parameter `fn_pos` with no single body to scan
        // (overloads, imported, `mut`, past the parameters), else its body and
        // the parameter's local index.
        let ufcs_param = |method: &str, fn_pos: usize| -> Option<Option<(&[HirStmt], usize)>> {
            if self.private_dup_overloads.contains_key(method) {
                return Some(None);
            }
            if let Some(f) = self.hir_functions_by_name.get(method) {
                let Some((idx, p)) = f.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(fn_pos) else {
                    return Some(None);
                };
                return Some((!p.is_mutable()).then_some((f.body.as_slice(), idx)));
            }
            self.imported_function_names.contains(method).then_some(None)
        };
        let is_builtin = |recv: TypeId| {
            matches!(
                registry.get(recv),
                Some(
                    HirType::Array { .. }
                        | HirType::Dict { .. }
                        | HirType::String
                        | HirType::Int { .. }
                        | HirType::Float { .. }
                        | HirType::Bool
                        | HirType::Char
                        | HirType::Tuple(_)
                        | HirType::LabeledTuple(_)
                        | HirType::Simd { .. }
                        | HirType::Nil
                        | HirType::Void
                )
            )
        };
        let ufcs_receiver = |recv: TypeId, method: &str| -> Option<Option<(&[HirStmt], usize)>> {
            if is_builtin(recv) {
                ufcs_param(method, 0)
            } else {
                None
            }
        };
        let method_param = |recv: TypeId, method: &str, pos: usize| -> Option<Option<(&[HirStmt], usize)>> {
            // Builtin receivers: their methods never write an argument;
            if is_builtin(recv) {
                // ..but a user free function reaches a builtin receiver through
                // UFCS (`n.fill_into(a)` binds `fill_into(v, xs)`, receiver first).
                return ufcs_param(method, pos + 1);
            }
            // Anything else with no single scannable body (a trait or
            // type-parameter receiver, a method from another module, several
            // same-named bodies, a trait declaration) may write: `Some(None)`.
            let Some(type_name) = registry.get_type_name(recv) else {
                return Some(None);
            };
            if self.trait_infos.is_some_and(|t| t.contains_key(type_name)) {
                return Some(None);
            }
            let name = format!("{type_name}.{method}");
            if self.private_dup_overloads.contains_key(&name) {
                return Some(None);
            }
            let Some(f) = self.hir_functions_by_name.get(&name) else {
                return Some(None);
            };
            let Some((idx, p)) = f.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(pos) else {
                return Some(None);
            };
            Some((!p.is_mutable()).then_some((f.body.as_slice(), idx)))
        };
        let method_self = |recv: TypeId, method: &str| -> Option<(&[HirStmt], usize)> {
            if is_builtin(recv) {
                return None;
            }
            let type_name = registry.get_type_name(recv)?;
            if self.trait_infos.is_some_and(|t| t.contains_key(type_name)) {
                return None;
            }
            let name = format!("{type_name}.{method}");
            if self.private_dup_overloads.contains_key(&name) {
                return None;
            }
            let f = self.hir_functions_by_name.get(&name)?;
            let idx = f.params.iter().position(|p| p.name == "self")?;
            Some((f.body.as_slice(), idx))
        };
        let mut planner = StoredArrayCopyPlanner {
            is_array: &is_array,
            is_ref: &is_ref,
            reaches: &reaches,
            builtin_receiver: &|ty| {
                is_builtin(ty)
                    || matches!(registry.get(ty), Some(HirType::Enum { name, .. })
                        if name == "Option" || name == "Result" || name.starts_with("Option<") || name.starts_with("Result<"))
            },
            scalar_projection: &|name, literal| self.literal_scalar_projection(name, literal),
            ro: &ro,
            callee_param: &callee_param,
            mut_param: &mut_param,
            method_param: &method_param,
            ufcs_receiver: &ufcs_receiver,
            method_self: &method_self,
            foreign_callee: &|callee| {
                // Same-named overloads have no single body to scan either.
                self.private_dup_overloads.contains_key(callee)
                    || !self.hir_functions_by_name.contains_key(callee)
                        && (self.imported_function_names.contains(callee)
                            || self.extern_fn_name_set.contains(callee)
                            || self.function_value_globals.contains(callee)
                            || callee.starts_with("rt_"))
            },
            struct_arrays: &|ty| self.value_struct_array_paths(ty),
            no_buffer: &|ty| holds_no_buffer(registry, ty, 0),
            struct_field_ty: &|ty, i| match registry.get(ty) {
                Some(HirType::Struct { fields, .. }) => fields.get(i).map(|(_, t)| *t),
                _ => None,
            },
            out: HashSet::new(),
            out_struct: Default::default(),
            takes: Default::default(),
            exempt: Vec::new(),
            local_tys,
            // `HirModule::globals` also lists functions, externs and type
            // constructors; only the variables can hold an object.
            global_reaches: &|c| {
                self.global_types.iter().any(|(name, t)| {
                    !self.hir_functions_by_name.contains_key(name)
                        && !self.extern_fn_name_set.contains(name)
                        && registry.get_type_name(*t) != Some(name.as_str())
                        && (*t == TypeId::ANY || *t == c || reaches(*t, c))
                })
            },
            stores: Default::default(),
            counting: false,
            param_count,
            writes: Default::default(),
            owner_writes: Default::default(),
            owner_stack: Default::default(),
            owner_low: std::cell::Cell::new(usize::MAX),
            owner_pending: Default::default(),
            depth: Default::default(),
        };
        planner.plan(body);
        (planner.out, planner.out_struct)
    }

    /// For a value struct ([`Self::copies_as_value_struct`]): the field-index
    /// paths to its array fields, descending only into the nested value
    /// structs `AggregateCopy` gives blocks of their own (`struct_deep_fields`
    /// rules: recorded value kind, concrete fields, no repeated type, depth 16).
    pub(super) fn value_struct_array_paths(&self, ty: TypeId) -> Vec<Vec<usize>> {
        fn walk(
            registry: &crate::hir::TypeRegistry,
            kinds: &std::collections::HashMap<String, bool>,
            fields: &[(String, TypeId)],
            names: &mut Vec<String>,
            at: &mut Vec<usize>,
            out: &mut Vec<Vec<usize>>,
        ) {
            if names.len() >= 16 {
                return;
            }
            for (i, (_, fty)) in fields.iter().enumerate() {
                at.push(i);
                if registry.get_array_element(*fty).is_some() {
                    out.push(at.clone());
                } else if let Some(n) = registry.get_type_name(*fty).map(str::to_owned) {
                    if kinds.get(&n) == Some(&true) && !names.contains(&n) {
                        if let Some(HirType::Struct { fields: inner, .. }) = registry.get(*fty) {
                            names.push(n);
                            walk(registry, kinds, inner, names, at, out);
                            names.pop();
                        }
                    }
                }
                at.pop();
            }
        }
        if !self.copies_as_value_struct(ty) {
            return Vec::new();
        }
        let Some(registry) = self.type_registry else {
            return Vec::new();
        };
        let (Some(name), Some(HirType::Struct { fields, .. })) = (registry.get_type_name(ty), registry.get(ty)) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        walk(registry, &self.type_value_kinds, fields, &mut vec![name.to_owned()], &mut Vec::new(), &mut out);
        out
    }

    /// Every planned value-struct store must have reached the
    /// `copy_if_value_type` that gives its array fields private buffers. A
    /// store path that skipped the struct copy would leave the holder sharing
    /// the source's buffers, which a later in-place write makes visible, so a
    /// leftover is reported with its function and place instead of passing
    /// silently.
    pub(super) fn check_struct_array_copies_consumed(&mut self, function: &str) -> MirLowerResult<()> {
        if self.pending_struct_array_copies.is_empty() {
            return Ok(());
        }
        let mut regs: Vec<String> = self
            .pending_struct_array_copies
            .iter()
            .map(|(r, (_, place))| format!("{r:?}: {place}"))
            .collect();
        regs.sort();
        self.pending_struct_array_copies.clear();
        let msg = format!(
            "in function '{function}', a value-struct store planned for private array-field buffers was \
             lowered without its struct copy ({}); the holder shares the source's arrays \
             (stored_array_copy.rs decide_struct)",
            regs.join(", ")
        );
        // Fatal under test so a new store path is caught where it is added;
        // a located warning elsewhere, since failing here would drop a whole
        // module to the interpreter (or fail a native build) for a store that
        // only keeps the pre-planner sharing.
        if cfg!(test) {
            return Err(super::lowering_core::MirLowerError::Unsupported(format!("internal: {msg}")));
        }
        eprintln!("warning[value-struct-copy-miss]: {msg}");
        Ok(())
    }

    /// Give the array fields at `paths` of the fresh struct copy `dest` (of
    /// type `ty`, copied from `src`) private buffers (`decide_struct`).
    ///
    /// `src` can be nil: a dict-miss or absent optional read stored at a
    /// struct-typed place (`val e = self.env[k]` before `e.?`). The field
    /// reads run only when `src` is present; loading field 0 of the nil copy
    /// was the Stage 2 SEGV in `_bind_module_constants`
    /// (native_build_module_level_binding_segv_bind_module_constants_2026-12-16).
    pub(super) fn copy_struct_array_fields(
        &mut self,
        src: VReg,
        dest: VReg,
        ty: TypeId,
        paths: &[Vec<usize>],
    ) -> MirLowerResult<()> {
        let Some(registry) = self.type_registry else {
            return Ok(());
        };
        if paths.is_empty() {
            return Ok(());
        }
        let (present_id, merge_id) = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let present_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![src],
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: present_id,
                else_block: merge_id,
            };
            (present_id, merge_id)
        })?;
        self.set_current_block(present_id)?;
        for path in paths {
            // Resolve the owner and field type of every step first.
            let mut steps = Vec::new();
            let mut cur = ty;
            for idx in path {
                let (Some(owner), Some(HirType::Struct { fields, .. })) =
                    (registry.get_type_name(cur), registry.get(cur))
                else {
                    break;
                };
                let Some((_, fty)) = fields.get(*idx) else {
                    break;
                };
                steps.push((owner.to_owned(), (*idx as u32) * 8, *fty));
                cur = *fty;
            }
            if steps.len() != path.len() {
                continue;
            }
            self.with_func(|func, current_block| {
                let mut object = dest;
                let last = steps.len() - 1;
                for (k, (owner, byte_offset, field_type)) in steps.into_iter().enumerate() {
                    let field = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::FieldGet {
                        dest: field,
                        object,
                        owner_name: Some(owner.clone()),
                        owner_has_vtable: None,
                        byte_offset,
                        field_type,
                    });
                    if k < last {
                        object = field;
                        continue;
                    }
                    let copy = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(copy),
                        target: CallTarget::from_name("rt_array_copy"),
                        args: vec![field],
                    });
                    block.instructions.push(MirInst::FieldSet {
                        object,
                        owner_name: Some(owner),
                        owner_has_vtable: None,
                        byte_offset,
                        field_type,
                        value: copy,
                    });
                }
            })?;
        }
        self.finalize_block_jump(merge_id)?;
        self.set_current_block(merge_id)
    }

    /// `rt_array_copy` of a stored array local planned above.
    pub(super) fn copy_stored_array(&mut self, value: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_array_copy"),
                args: vec![value],
            });
            dest
        })
    }
}

/// The root local of a place and its steps (`st.log[0]` -> `st`, [Field, Index]).
fn place_pats(e: &HirExpr) -> Option<(usize, Vec<Pat>)> {
    match &e.kind {
        HirExprKind::Local(x) => Some((*x, Vec::new())),
        HirExprKind::FieldAccess { receiver, field_index } => place_pats(receiver).map(|(r, mut p)| {
            p.push(Pat::Field(*field_index));
            (r, p)
        }),
        HirExprKind::Index { receiver, .. } => place_pats(receiver).map(|(r, mut p)| {
            p.push(Pat::Index);
            (r, p)
        }),
        _ => None,
    }
}

/// `watch` is a prefix of `path` (`Any` matches any step).
fn pats_prefix(watch: &[Pat], path: &[Pat]) -> bool {
    watch.len() <= path.len()
        && watch
            .iter()
            .zip(path)
            .all(|(a, b)| *a == Pat::Any || *b == Pat::Any || a == b)
}

/// The nodes of a place rooted at a local or a global, root first, and its
/// steps (`steps[i]` leads from `nodes[i]` to `nodes[i + 1]`).
fn place_chain(e: &HirExpr) -> Option<(Vec<&HirExpr>, Vec<Pat>)> {
    let mut nodes = vec![e];
    let mut cur = e;
    loop {
        match &cur.kind {
            HirExprKind::FieldAccess { receiver, .. } | HirExprKind::Index { receiver, .. } => {
                cur = receiver;
                nodes.push(cur);
            }
            HirExprKind::Local(_) | HirExprKind::Global(_) => break,
            _ => return None,
        }
    }
    nodes.reverse();
    let steps = nodes[1..]
        .iter()
        .map(|n| match &n.kind {
            HirExprKind::FieldAccess { field_index, .. } => Pat::Field(*field_index),
            _ => Pat::Index,
        })
        .collect();
    Some((nodes, steps))
}

/// The root of a place, when it is a local or a global.
fn place_root(e: &HirExpr) -> Option<&HirExpr> {
    place_chain(e).map(|(nodes, _)| nodes[0])
}

/// A value of `ty` holds no array, dict, object or erased handle: scalars,
/// text, and structs, enums, tuples and optionals of them (depth-bounded).
fn holds_no_buffer(registry: &crate::hir::TypeRegistry, ty: TypeId, depth: usize) -> bool {
    if is_scalar(ty) || ty == TypeId::VOID || ty == TypeId::NIL {
        return true;
    }
    if depth > 8 {
        return false;
    }
    let all = |ts: Vec<TypeId>| ts.into_iter().all(|t| holds_no_buffer(registry, t, depth + 1));
    match registry.get(ty) {
        Some(HirType::Struct { fields, .. }) => all(fields.iter().map(|(_, t)| *t).collect()),
        Some(HirType::Enum { variants, .. }) => {
            all(variants.iter().flat_map(|(_, p)| p.iter().flatten().copied()).collect())
        }
        Some(HirType::Tuple(ts)) => all(ts.clone()),
        // `T?` is a shared pointer to its payload.
        Some(HirType::Pointer { inner, .. }) => all(vec![*inner]),
        Some(
            HirType::Bool
            | HirType::Char
            | HirType::Int { .. }
            | HirType::Float { .. }
            | HirType::String
            | HirType::UnitType { .. },
        ) => true,
        _ => false,
    }
}

fn is_scalar(ty: TypeId) -> bool {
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
            | TypeId::STRING
    )
}

/// Past this many tracked `(local, slot)` names a store is copied instead.
const MAX_HOLDER_NAMES: usize = 256;

/// `(h, slot)` plus every `(local, path to the stored slot)` that comes to
/// hold the same slot, transitively, in the code after the store:
/// * `n = m` -> `(n, slot_m)`; `n = m.f` / `n = m[i]` along the slot path ->
///   the rest of the path (`r3 = h.rows`);
/// * `n = H(f: m, ..)` / `[m]` / `{k: m}` / `Some(m)` -> the field / element
///   step then `slot_m` (`h = H(rows: rows)`);
/// * the non-scalar result of a call taking `m` (`first(rows)`, `mk(rows)`)
///   -> `slot_m` and `[Any] ++ slot_m` (it may return `m` or wrap it).
/// A fixpoint over rebinding chains (`r2 = rows; r3 = r2`).
///
/// `None` when a tracked path exceeds 8 steps (the set would be partial) or
/// the set outgrows [`MAX_HOLDER_NAMES`]: the caller then copies,
/// the pre-planner behaviour. A long method body whose locals all derive from
/// `self` grew the set without bound and `add` deduped it linearly, so one
/// 1,745-line function never finished planning (Stage 2 timeout,
/// doc/08_tracking/bug/seed_stored_array_planner_holder_names_blowup_2026-12-13.md).
fn holder_names(h: usize, slot: &[Pat], rest: &[HirStmt], frames: &[Frame<'_>]) -> Option<Vec<(usize, Vec<Pat>)>> {
    type Set = Vec<(usize, Vec<Pat>)>;
    fn slots_of(set: &Set, m: usize) -> Vec<Vec<Pat>> {
        set.iter().filter(|(x, _)| *x == m).map(|(_, p)| p.clone()).collect()
    }
    fn prepend(step: Pat, p: &[Pat]) -> Vec<Pat> {
        let mut out = vec![step];
        out.extend_from_slice(p);
        out
    }
    /// Slots a value `v` holds, given the tracked set, without duplicates: a
    /// call yields `p` and `[Any] ++ p`, so nested calls would otherwise
    /// double the list at every level.
    fn held(v: &HirExpr, set: &Set) -> Vec<Vec<Pat>> {
        let mut out = held_raw(v, set);
        let mut uniq = HashSet::new();
        out.retain(|p| uniq.insert(p.clone()));
        out
    }
    fn held_raw(v: &HirExpr, set: &Set) -> Vec<Vec<Pat>> {
        if is_scalar(v.ty) {
            return Vec::new();
        }
        match &v.kind {
            HirExprKind::Local(m) => slots_of(set, *m),
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } => {
                let Some((m, proj)) = place_pats(v) else {
                    return Vec::new();
                };
                slots_of(set, m)
                    .into_iter()
                    .filter_map(|p| {
                        if pats_prefix(&proj, &p) {
                            Some(p[proj.len()..].to_vec())
                        } else if pats_prefix(&p, &proj) {
                            // The value IS (inside) the stored buffer.
                            Some(Vec::new())
                        } else {
                            None
                        }
                    })
                    .collect()
            }
            HirExprKind::StructInit { fields, .. } => fields
                .iter()
                .enumerate()
                .flat_map(|(i, f)| held(f, set).into_iter().map(move |p| prepend(Pat::Field(i), &p)))
                .collect(),
            HirExprKind::Array(items) => items
                .iter()
                .flat_map(|f| held(f, set).into_iter().map(|p| prepend(Pat::Index, &p)))
                .collect(),
            HirExprKind::Dict(pairs) => pairs
                .iter()
                .flat_map(|(_, f)| held(f, set).into_iter().map(|p| prepend(Pat::Any, &p)))
                .collect(),
            HirExprKind::Call { func, args } if is_wrap_ctor(func) => args
                .iter()
                .flat_map(|f| held(f, set).into_iter().map(|p| prepend(Pat::Any, &p)))
                .collect(),
            HirExprKind::Call { args, .. } => args
                .iter()
                .flat_map(|a| held(a, set))
                .flat_map(|p| [prepend(Pat::Any, &p), p])
                .collect(),
            HirExprKind::MethodCall { receiver, args, .. } => std::iter::once(&**receiver)
                .chain(args.iter())
                .flat_map(|a| held(a, set))
                .flat_map(|p| [prepend(Pat::Any, &p), p])
                .collect(),
            _ => Vec::new(),
        }
    }
    fn add(set: &mut Set, seen: &mut HashSet<(usize, Vec<Pat>)>, n: usize, slots: Vec<Vec<Pat>>) {
        for p in slots {
            if set.len() > MAX_HOLDER_NAMES {
                return;
            }
            if seen.insert((n, p.clone())) {
                set.push((n, p));
            }
        }
    }
    fn walk(list: &[HirStmt], set: &mut Set, seen: &mut HashSet<(usize, Vec<Pat>)>) {
        for s in list {
            if set.len() > MAX_HOLDER_NAMES {
                return;
            }
            match s {
                HirStmt::Let {
                    local_index,
                    value: Some(v),
                    ..
                } => {
                    let slots = held(v, set);
                    add(set, seen, *local_index, slots);
                }
                HirStmt::Assign { target, value } => {
                    if let HirExprKind::Local(n) = target.kind {
                        let slots = held(value, set);
                        add(set, seen, n, slots);
                    }
                }
                _ => {}
            }
            for l in child_stmt_lists(s) {
                walk(l, set, seen);
            }
        }
    }
    let mut set: Set = vec![(h, slot.to_vec())];
    let mut seen: HashSet<(usize, Vec<Pat>)> = set.iter().cloned().collect();
    loop {
        let before = set.len();
        walk(rest, &mut set, &mut seen);
        for f in frames {
            walk(f.rest, &mut set, &mut seen);
            if let Some(b) = f.loop_body {
                walk(b, &mut set, &mut seen);
            }
        }
        if set.len() > MAX_HOLDER_NAMES {
            return None;
        }
        // Bound the path growth of self-feeding chains (`x = [x]` in a loop).
        // A dropped path leaves the set partial, and a partial set would read
        // as "no write": give up instead, so the caller copies.
        let tracked = set.len();
        set.retain(|(_, p)| p.len() <= 8);
        if set.len() != tracked {
            return None;
        }
        if set.len() == before {
            return Some(set);
        }
    }
}

fn is_local(e: &HirExpr, r: usize) -> bool {
    matches!(e.kind, HirExprKind::Local(x) if x == r)
}

/// `Some(..)` / `Ok(..)` / `Err(..)`, bare or `Option::`/`Result::` qualified.
fn is_wrap_ctor(func: &HirExpr) -> bool {
    match &func.kind {
        HirExprKind::Global(name) => matches!(
            name.as_str(),
            "Some"
                | "Ok"
                | "Err"
                | "Option::Some"
                | "Option.Some"
                | "Result::Ok"
                | "Result.Ok"
                | "Result::Err"
                | "Result.Err"
        ),
        _ => false,
    }
}

/// The local an assignment stores into: the target itself, or the root of an
/// index-store target. Field stores already copy (`lowering_stmt.rs`).
fn assign_holder(target: &HirExpr) -> Option<usize> {
    match &target.kind {
        HirExprKind::Local(t) => Some(*t),
        HirExprKind::Index { .. } => root_local(target),
        _ => None,
    }
}

fn root_local(e: &HirExpr) -> Option<usize> {
    match &e.kind {
        HirExprKind::Local(x) => Some(*x),
        HirExprKind::Index { receiver, .. } | HirExprKind::FieldAccess { receiver, .. } => root_local(receiver),
        _ => None,
    }
}

fn mentions(e: &HirExpr, r: usize) -> bool {
    if is_local(e, r) {
        return true;
    }
    if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
        return stmts.iter().any(|s| stmt_mentions(s, r));
    }
    let mut children = Vec::new();
    expr_children(e, &mut children);
    children.into_iter().any(|c| mentions(c, r))
}

/// Every mention of parameter `r` in `body` is a scalar element read
/// (`p[i]`) or `p.len()` / `p.is_empty()`, and no closure appears (a capture
/// could keep it). Such a callee cannot retain the caller's buffer.
fn param_only_scalar_reads(body: &[HirStmt], r: usize) -> bool {
    body.iter().all(|s| stmt_scalar_reads(s, r))
}

fn stmt_scalar_reads(stmt: &HirStmt, r: usize) -> bool {
    !matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == r)
        && stmt_direct_exprs(stmt).into_iter().all(|e| expr_scalar_reads(e, r))
        && child_stmt_lists(stmt)
            .into_iter()
            .all(|l| l.iter().all(|s| stmt_scalar_reads(s, r)))
}

/// `stmt_scalar_reads`, plus `for x in r` (the loop binds elements, never
/// `r`'s own buffer).
fn stmt_not_retained(stmt: &HirStmt, r: usize) -> bool {
    if let HirStmt::For { iterable, body, .. } = stmt {
        if is_local(iterable, r) {
            return stmt_direct_exprs(stmt)
                .into_iter()
                .filter(|e| !std::ptr::eq(*e, iterable))
                .all(|e| expr_scalar_reads(e, r))
                && body.iter().all(|s| stmt_not_retained(s, r));
        }
    }
    !matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == r)
        && stmt_direct_exprs(stmt).into_iter().all(|e| expr_scalar_reads(e, r))
        && child_stmt_lists(stmt)
            .into_iter()
            .all(|l| l.iter().all(|s| stmt_not_retained(s, r)))
}

fn expr_scalar_reads(e: &HirExpr, r: usize) -> bool {
    match &e.kind {
        HirExprKind::Local(x) => *x != r,
        // A closure or a suspended body (generator, future, actor, yield,
        // await) can carry the parameter past the call.
        HirExprKind::Lambda { .. }
        | HirExprKind::GeneratorCreate { .. }
        | HirExprKind::FutureCreate { .. }
        | HirExprKind::ActorSpawn { .. }
        | HirExprKind::Yield(_)
        | HirExprKind::Await(_) => false,
        HirExprKind::Index { receiver, index } if is_local(receiver, r) => {
            is_scalar(e.ty) && expr_scalar_reads(index, r)
        }
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } if is_local(receiver, r) && (method == "len" || method == "is_empty") => {
            args.iter().all(|a| expr_scalar_reads(a, r))
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts.iter().all(|s| stmt_scalar_reads(s, r))
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().all(|c| expr_scalar_reads(c, r))
        }
    }
}

/// The take-and-put-back idiom `var b = P` (or `b = P`); ..b mutated..; `P = b`
/// (`var b = self.builder` .. `self.builder = b`, `var blk = self.blocks[i]`
/// .. `self.blocks[i] = blk`): `P` is overwritten with `b` before anything
/// can read it, so mutating `b` in place equals mutating `P` in place and the
/// copy is not a real dup place. `P` is a place rooted at a local whose first
/// step is a field; an index step must be a local (not rebound in the window)
/// or an integer literal. In the statements between the take and the store
/// back (same list):
/// - `b` is used only as the receiver of a method call whose result is a
///   scalar or nothing, as a scalar field read, or as the root of an
///   assignment target -- never as a value (`val snap = b`, `xs.push(b)`,
///   `P2(o: b)` would keep a second holder of `P`'s buffers);
/// - `P`'s root is only read through OTHER fields whose values cannot reach
///   the root's type, and nothing else has a type that can reach it (a second
///   name for the root object could read or write `P`);
/// - no exit (`return`, `break`, `continue`, also inside blocks) and no
///   closure, generator, future, actor or `await`.
/// The store back itself is planned on its own (`takes`); stores from places
/// overlapping `P` elsewhere in the function are copied (`exempt`).
fn put_back(value: &HirExpr, b: usize, rest: &[HirStmt], p: &StoredArrayCopyPlanner<'_>) -> bool {
    let Some((chain, pats)) = place_chain(value) else {
        return false;
    };
    let HirExprKind::Local(r) = chain[0].kind else {
        return false;
    };
    // Every object on `P` (the root, and each class node below it, which a
    // second name such as `c: Ctx` or a global may hold).
    let mut guards = vec![chain[0].ty];
    guards.extend(
        chain
            .iter()
            .skip(1)
            .take(pats.len().saturating_sub(1))
            .map(|n| n.ty)
            .filter(|t| (p.is_ref)(*t)),
    );
    let shared = (p.is_ref)(chain[0].ty) || guards.len() > 1;
    // A call in the window can reach a class object on `P` through a global.
    let calls_ok = !shared || !guards.iter().any(|g| (p.global_reaches)(*g));
    let Some(Pat::Field(f0)) = pats.first().copied() else {
        return false;
    };
    if r == b {
        return false;
    }
    // Index locals of `P`; any other index form is refused.
    let mut fixed = vec![r, b];
    for node in &chain {
        if let HirExprKind::Index { index, .. } = &node.kind {
            match index.kind {
                HirExprKind::Local(i) if i != b && i != r => fixed.push(i),
                HirExprKind::Integer(_) => {}
                _ => return false,
            }
        }
    }
    let w = Window {
        r,
        b,
        f0,
        guards: &guards,
        calls_ok,
        fixed: &fixed,
        reaches: p.reaches,
        plain: p.no_buffer,
    };
    for stmt in rest {
        if let HirStmt::Assign { target, value: stored } = stmt {
            if is_local(stored, b) && target == value {
                return true;
            }
        }
        if !w.stmt_ok(stmt) || stmt_may_exit(stmt) {
            return false;
        }
    }
    false
}

/// The statements between a take and its store back (`put_back`).
struct Window<'a> {
    r: usize,
    b: usize,
    f0: usize,
    /// The root's type and every class type on `P`: nothing else in the
    /// window may be of, or reach, one of them.
    guards: &'a [TypeId],
    /// Calls other than methods on `b` are allowed (no global can hold a
    /// class object on `P`).
    calls_ok: bool,
    /// Locals the window must not rebind: the root, `b` and `P`'s index locals.
    fixed: &'a [usize],
    reaches: &'a dyn Fn(TypeId, TypeId) -> bool,
    /// A method result of this type cannot hold `b`'s buffers (`LocalId?`).
    plain: &'a dyn Fn(TypeId) -> bool,
}

impl Window<'_> {
    fn stmt_ok(&self, stmt: &HirStmt) -> bool {
        match stmt {
            HirStmt::Let { local_index, .. } if self.fixed.contains(local_index) => false,
            HirStmt::Assign { target, .. } if matches!(target.kind, HirExprKind::Local(x) if self.fixed.contains(&x)) => {
                false
            }
            // `b.emit(x)` / `b.data.push(x)` as a statement: its result is dropped.
            HirStmt::Expr(HirExpr {
                kind: HirExprKind::MethodCall { receiver, args, .. },
                ..
            }) if self.b_fields(receiver) => args.iter().all(|a| self.expr_ok(a)),
            // A write below `b` (`b.count = n`, `b.m.insts[0] = x`).
            HirStmt::Assign { target, value } if place_root(target).is_some_and(|t| is_local(t, self.b)) => {
                self.target_indices_ok(target)
                    && match &value.kind {
                        // `b.insts = b.insts.push(x)`: the result returns to its own slot.
                        HirExprKind::MethodCall { receiver, args, .. } if **receiver == *target => {
                            args.iter().all(|a| self.expr_ok(a))
                        }
                        _ => self.expr_ok(value),
                    }
            }
            _ => {
                stmt_direct_exprs(stmt).into_iter().all(|e| self.expr_ok(e))
                    && child_stmt_lists(stmt)
                        .into_iter()
                        .all(|l| l.iter().all(|s| self.stmt_ok(s)))
            }
        }
    }

    fn target_indices_ok(&self, target: &HirExpr) -> bool {
        match &target.kind {
            HirExprKind::FieldAccess { receiver, .. } => self.target_indices_ok(receiver),
            HirExprKind::Index { receiver, index } => self.expr_ok(index) && self.target_indices_ok(receiver),
            _ => true,
        }
    }

    /// `e` is `b` or a chain of field accesses from it.
    fn b_fields(&self, e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Local(x) => *x == self.b,
            HirExprKind::FieldAccess { receiver, .. } => self.b_fields(receiver),
            _ => false,
        }
    }

    fn guarded(&self, ty: TypeId) -> bool {
        self.guards.iter().any(|g| ty == *g || (self.reaches)(ty, *g))
    }

    fn expr_ok(&self, e: &HirExpr) -> bool {
        match &e.kind {
            // `self.other` read: a field other than `P`'s that cannot reach the root.
            HirExprKind::FieldAccess { receiver, field_index } if is_local(receiver, self.r) => {
                *field_index != self.f0 && !self.guarded(e.ty)
            }
            HirExprKind::FieldAccess { .. } if self.b_fields(e) => is_scalar(e.ty),
            HirExprKind::MethodCall { receiver, args, .. } if self.b_fields(receiver) => {
                (is_scalar(e.ty) || e.ty == TypeId::VOID || e.ty == TypeId::NIL || (self.plain)(e.ty))
                    && args.iter().all(|a| self.expr_ok(a))
            }
            HirExprKind::Local(x) if *x == self.r || *x == self.b => false,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().all(|s| self.stmt_ok(s))
            }
            _ => {
                // A second name for an object on `P` could read or write it.
                if self.guarded(e.ty) {
                    return false;
                }
                if !self.calls_ok && matches!(e.kind, HirExprKind::Call { .. } | HirExprKind::MethodCall { .. }) {
                    return false;
                }
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().all(|c| self.expr_ok(c))
            }
        }
    }
}

/// `stmt` may leave the enclosing list early or hand control to code that
/// runs later (closures, generators, futures, actors, `await`).
fn stmt_may_exit(stmt: &HirStmt) -> bool {
    fn expr_may_exit(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(stmt_may_exit)
            }
            HirExprKind::Lambda { .. }
            | HirExprKind::Yield(_)
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::Await(_)
            | HirExprKind::ActorSpawn { .. } => true,
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(expr_may_exit)
            }
        }
    }
    matches!(stmt, HirStmt::Return(_) | HirStmt::Break | HirStmt::Continue)
        || stmt_direct_exprs(stmt).into_iter().any(expr_may_exit)
        || child_stmt_lists(stmt).into_iter().any(|l| l.iter().any(stmt_may_exit))
}

fn stmt_mentions(stmt: &HirStmt, r: usize) -> bool {
    matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == r)
        || stmt_direct_exprs(stmt).into_iter().any(|e| mentions(e, r))
        || child_stmt_lists(stmt)
            .into_iter()
            .any(|l| l.iter().any(|s| stmt_mentions(s, r)))
}
