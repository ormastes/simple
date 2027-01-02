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
//!   a `push`/`append`/`insert`/`unshift` argument is stored too (for value
//!   structs, `push`/`append`/`insert` are planned when pushed by place); a
//!   value-struct place (local, field, or index) stored into a local, field,
//!   index, struct-literal field, array-literal element, or array push
//!   is a store of each of its array fields (`decide_struct`; bounded
//!   take-and-put-back windows `var b = P .. P = b` keep no copy when sound);
//! * and either `r` is SYNTACTICALLY written in place after the store in this
//!   function, or the new holder (the `Let` / assigned local, the root of an
//!   index-store target or of a `push` receiver) is, while `r` can still be
//!   read (`read_after`: mentioned later and not overwritten first) or an
//!   earlier store already put the buffer in another container.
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

use std::collections::{HashMap, HashSet};

use super::array_move::{child_stmt_lists, expr_children, stmt_direct_exprs};
use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{BinOp, HirExpr, HirExprKind, HirStmt, HirType, TypeId};
use crate::mir::effects::{CallTarget, LocalKind};
use crate::mir::function::{MirFunction, MirLocal};
use crate::mir::instructions::{MirInst, VReg};
use crate::mir::Terminator;
use simple_parser::ast::Visibility;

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

/// Callees that operate on the caller's live heap pointer / root identity in
/// place (transient heap promotion/adoption, RC retain/release, shape probes,
/// raw free). Copying a by-value struct argument before calling one of these
/// makes the callee inspect or promote a throwaway clone while the caller's
/// original root stays unpromoted and dangles after scope end.
pub(super) fn is_pointer_identity_callee(callee: &str) -> bool {
    let base = callee.split('$').next().unwrap_or(callee);
    let tail = ["::", ".", "__"]
        .iter()
        .filter_map(|sep| base.rsplit_once(sep).map(|(_, suffix)| suffix))
        .min_by_key(|suffix| suffix.len())
        .unwrap_or(base);
    matches!(
        tail,
        "transient_promote"
            | "transient_heap_promote_v1"
            | "transient_adopt"
            | "transient_heap_adopt_v1"
            | "promote_and_release_transient_owner_root"
            | "promote_and_release_transient_owner_roots"
            | "native_build_parse_closure_stage_end_v1"
            | "hir_phase_memo_promote_raw"
            | "hir_phase_memo_promote_roots"
            | "hir_phase_memo_promote_global_caches"
            | "promote_phase_memo_transient_owners"
            | "module_surface_promote_roots"
            | "module_surface_promote"
            | "module_surface_promote_fields"
            | "module_surface_manifest_roots_v1"
            | "_sffi_mir_store_adopt_function"
            | "_sffi_mir_store_adopt_text"
            | "_mir_store_promote"
            | "_sffi_hir_store_adopt_row"
            | "_hir_store_promote"
            | "_promote_bootstrap_registry"
            | "_promote_bootstrap_registry_named"
            | "_hir_diagnostic_promote_raw"
            | "rt_transient_heap_promote"
            | "rt_transient_heap_adopt"
            | "rt_heap_ref_wellformed"
            | "rt_rc_retain_value"
            | "rt_rc_release_value"
            | "rt_rc_share_fresh_value"
            | "rt_num_box_rc_share_fresh"
            | "rt_num_box_rc_retain"
            | "rt_num_box_rc_release"
            | "rt_free"
    )
}

/// Exact bare runtime FFI deallocators whose sole effect on argument 0 is
/// releasing a sole-held handle (`hir::lower::readonly_params::is_runtime_release_callee`).
/// Matches exact bare runtime names only (no `.` / `::` / `__` suffix
/// stripping and no user-function names) so imported/shadowed `.spl` callees
/// are never exempted by name; cross-module `.spl` wrappers such as
/// `heap_release_sole_*` are verified by AST in `hir/lower/readonly_params.rs`
/// and in-module wrappers are scanned by body (`param_written` /
/// `body_param_not_retained`).
/// Bug: seed_copies_array_argument_released_later_2026-12-24.
pub(super) fn is_runtime_release_callee(callee: &str) -> bool {
    crate::hir::lower::readonly_params::is_runtime_release_callee(callee)
}

/// Transient-promotion carrier enums whose payloads must keep the caller's
/// live heap handle identity (never `rt_array_copy` / `rt_dict_copy` /
/// value-struct copy) so `rt_transient_heap_promote` retains the real owner
/// rather than a throwaway clone freed at scope end.
pub(super) fn is_pointer_identity_carrier_enum(name: &str) -> bool {
    let base = name.split('<').next().unwrap_or(name);
    let tail = ["::", ".", "__"]
        .iter()
        .filter_map(|sep| base.rsplit_once(sep).map(|(_, suffix)| suffix))
        .min_by_key(|suffix| suffix.len())
        .unwrap_or(base);
    matches!(tail, "HirPhaseMemoRoot" | "ModuleSurfaceRoot")
}

/// Match a constructor call of a transient-promotion carrier enum under any
/// HIR/mangled spelling (`HirPhaseMemoRoot.Ints`, `HirPhaseMemoRoot::Ints`,
/// `...__HirPhaseMemoRoot_dot_Ints`, `ModuleSurfaceRoot.*`, etc.).
pub(super) fn is_pointer_identity_carrier_ctor(callee: &str) -> bool {
    let base = callee.split('$').next().unwrap_or(callee);
    let owner = base
        .rsplit_once("_dot_")
        .or_else(|| base.rsplit_once("::"))
        .or_else(|| base.rsplit_once('.'))
        .map(|(head, _)| head);
    owner.is_some_and(is_pointer_identity_carrier_enum)
}

#[derive(Clone, Copy)]
struct Frame<'h> {
    /// Statements after the enclosing statement in its list.
    rest: &'h [HirStmt],
    /// Body of the enclosing statement when it is a loop (re-run).
    loop_body: Option<&'h [HirStmt]>,
    /// `while` condition (re-evaluated).
    loop_cond: Option<&'h HirExpr>,
    /// True when this frame holds a registered `defer` body.
    is_defer: bool,
}

pub(super) struct StoredArrayCopyPlanner<'p> {
    pub is_array: &'p dyn Fn(TypeId) -> bool,
    pub is_deep_array: &'p dyn Fn(TypeId) -> bool,
    pub is_plain_array: &'p dyn Fn(TypeId) -> bool,
    pub is_scalar_array: &'p dyn Fn(TypeId) -> bool,
    pub is_dict: &'p dyn Fn(TypeId) -> bool,
    /// A class (reference) type, or a struct whose kind was never recorded:
    /// two places of this type may name the same object.
    pub is_ref: &'p dyn Fn(TypeId) -> bool,
    /// `(ty, c)`: a value of type `ty` can hold an object of class `c` below
    /// it (through fields, elements, variants), `c` itself excluded.
    pub reaches: &'p dyn Fn(TypeId, TypeId) -> bool,
    /// Conservative class-aliasing predicate for unaliased class-root analysis:
    /// true for `ty == c`, `reaches(ty, c)`, closures (`Function`), trait types,
    /// `Mixin`, `ExternClass`, `Pointer`, generic templates, `Any`, `Unknown`.
    pub may_alias_class: &'p dyn Fn(TypeId, TypeId) -> bool,
    /// True if any module global's type satisfies `may_alias_class(ty, c)`.
    pub global_may_alias_class: &'p dyn Fn(TypeId) -> bool,
    /// True if constructing `StructInit { ty, .. }` invokes a DI `@inject` `new` constructor.
    pub has_inject_ctor: &'p dyn Fn(TypeId) -> bool,
    /// True when the enclosing function has contracts (`old(...)` captures at entry)
    /// or async/generator suspension points.
    pub has_contract_or_suspension: bool,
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
    /// `(receiver type, method)`: true when the method is a `me` method (or
    /// cannot be proven non-mutating) on `self`.
    pub method_self_mut: &'p dyn Fn(TypeId, &str) -> bool,
    /// `(callee)`: single in-module body of a free/static function (even 0-arg).
    pub fn_body: &'p dyn Fn(&str) -> Option<&'p [HirStmt]>,
    /// Any real module global (excluding functions, methods, types, and
    /// unannotated immutable constants) can reach an object of class `c`.
    pub global_reaches: &'p dyn Fn(TypeId) -> bool,
    /// `name` is a real module global that can reach one of `guards`.
    pub reaching_global_name: &'p dyn Fn(&str, &[TypeId]) -> bool,
    /// Target is a `FieldAccess` on a tuple (lowered via `rt_tuple_set`,
    /// which does not call `copy_if_value_type`).
    pub is_tuple_field: &'p dyn Fn(&HirExpr) -> bool,
    /// A callee with no single body in this module (same-named overloads,
    /// imported, `extern` / `rt_*`, a function-value global): it may write a
    /// by-value array argument.
    pub foreign_callee: &'p dyn Fn(&str) -> bool,
    /// `(callee, arg position)`: true when a foreign imported callee is proven
    /// read-only and non-retaining for parameter `pos` (no writes, no arbitrary
    /// calls in its body). Always false for extern, `rt_*`, overloaded,
    /// function-value, or unknown callees.
    pub foreign_param_readonly: &'p dyn Fn(&str, usize) -> bool,
    /// `(callee, arg position, arg count)`: true when a non-in-module,
    /// non-overloaded, non-function-value, non-imported-user callee is a unary
    /// runtime deallocator (`is_runtime_release_callee`, `pos == 0 && nargs == 1`),
    /// so releasing a buffer never counts as an in-place write or a retaining
    /// store. In-module definitions of those names are scanned by body instead,
    /// and cross-module `.spl` wrappers (`heap_release_sole_*`) are verified via
    /// `foreign_param_readonly` (`hir/lower/readonly_params.rs`).
    pub foreign_release_callee: &'p dyn Fn(&str, usize, usize) -> bool,
    /// For a value-struct type: the field-index paths (through value-struct
    /// fields only, as `AggregateCopy` deep-copies them) to its array fields.
    /// Empty for anything else.
    pub struct_arrays: &'p dyn Fn(TypeId) -> Vec<Vec<usize>>,
    /// A value of the type cannot hold an array, dict or object handle
    /// (scalars, text, and structs / enums / tuples of them: `LocalId?`).
    pub no_buffer: &'p dyn Fn(TypeId) -> bool,
    /// The declared type of field `i` of struct type `ty`.
    pub struct_field_ty: &'p dyn Fn(TypeId, usize) -> Option<TypeId>,
    /// Transitive per-callee by-value parameter escape summary (`(fn_name, local_idx)`).
    pub param_struct_escapes: &'p HashMap<String, Vec<bool>>,
    /// `(callee, arg_pos)`: single in-module callee's non-`mut` parameter local index
    /// and body (excluding `private_dup_overloads`).
    pub callee_param_info: &'p dyn Fn(&str, usize) -> Option<(&'p [HirStmt], usize)>,
    /// `(receiver_ty, method, arg_pos)`: for a non-builtin method call, `None`
    /// if the parameter is `mut`, `Some(Some((fn_name, body, local_idx)))` for a
    /// single in-module concrete method body, `Some(None)` if unknown/trait/imported.
    pub method_escape_info: &'p dyn Fn(TypeId, &str, usize) -> Option<Option<(String, &'p [HirStmt], usize)>>,
    /// Known imported/function-value global callees (conservative escape).
    pub escaping_unknown_callee: &'p dyn Fn(&str) -> bool,
    /// Cache for `callee_param_disjoint_from_field` keyed by `(body_ptr, local_idx, src)`.
    disjoint_cache: std::cell::RefCell<HashMap<(usize, usize, Vec<Pat>), bool>>,
    /// Cache for `body_param_not_retained` keyed by `(body_ptr, local_idx, allow_for_callee)`.
    /// `false` is inserted while active so recursive cycles conservatively count as retaining.
    non_retaining_cache: std::cell::RefCell<HashMap<(usize, usize, bool), bool>>,
    /// Cache for `body_param_reaches_external_sink` at depth 0, keyed by `(body_ptr, local_idx)`.
    external_sink_cache: std::cell::RefCell<HashMap<(usize, usize), bool>>,
    /// Addresses of the stored value expressions that get `rt_array_copy`.
    pub out: HashSet<usize>,
    /// Addresses of array place expressions that require deep element copying
    /// (`copy_container_value_with_depth`) instead of 1-level `rt_array_copy`.
    pub out_deep: HashSet<usize>,
    /// Stored value-struct locals (expression address) and the array-field
    /// paths their copy gives a private buffer.
    pub out_struct: HashMap<usize, Vec<Vec<usize>>>,
    /// Active duplicate-origin tracker while walking an escaping aggregate
    /// literal tree (`Two(p: d, q: d)`, `[d, d]`, `(d, d)`, `{"a": d, "b": d}`,
    /// `TwoNested(p: d, q: [d])`, etc.).
    escaping_agg_seen: Option<Vec<(usize, Vec<Pat>)>>,
    /// Active exempted takes `b = P`: `b -> (P, exempt_start, exempt_end)`.
    takes: HashMap<usize, (HirExpr, usize, usize)>,
    /// Places mutated in place through a take-and-put-back window, and the
    /// step boundary `[0..end_step)` before which earlier/looping stores overlap:
    /// `(root_local, guard_ty, path_from_guard, end_step)`.
    exempt: Vec<(Option<usize>, TypeId, Vec<Pat>, usize)>,
    /// Monotonic statement step counter across both passes.
    step: usize,
    cur_step: usize,
    /// Declared types of the function's parameters (`HirFunction::params`,
    /// local indices `0..param_count`).
    pub param_tys: &'p [TypeId],
    /// Declared types of the function's locals (`HirFunction::locals`,
    /// local indices `param_count..`): the type a `Let` copies as
    /// (`effective_declared_ty` in lowering_stmt.rs).
    pub local_tys: &'p [TypeId],
    /// Non-copied wrapper `Let` aliases (`subj = copy.items`): local -> `(root, path)`
    /// cleared when the alias or root is overwritten, used when resolving pattern
    /// extractions (`if val Some(a) = opt`).
    alias_origins: HashMap<usize, (usize, Vec<Pat>)>,
    /// True when `Call(func, args)` of result type `ty` is a user enum variant constructor.
    pub enum_ctor: &'p dyn Fn(TypeId, &HirExpr) -> bool,
    pub is_pointer_identity_enum: &'p dyn Fn(TypeId) -> bool,
    /// Store sites per source local (pass 1), numbered in walk order.
    pub stores: std::collections::HashMap<usize, Vec<usize>>,
    /// The next store site (both passes walk the same sites in order) and,
    /// in pass 2, the site being decided.
    site: usize,
    cur: usize,
    /// Per site (pass 1): one past the last site of its own statement, or of
    /// the outermost loop around it. A store of the same source at or past
    /// that point runs after everything that follows this one, so it cannot
    /// be an earlier holder of the buffer.
    site_end: Vec<usize>,
    pub counting: bool,
    /// Caller-visible roots can be observed even after their last local use.
    param_count: usize,
    /// Per parameter: `mut`, or the `self` of a `me` method. The callee's
    /// writes are written back, so the caller holds what the callee leaves.
    mut_params: &'p [bool],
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
    /// While planning the value of `x = f(.., x, ..)`: that statement and `x`
    /// (`self_reassign_call`).
    rebind: Option<(usize, usize)>,
    /// Loop-body `Let` statement address -> addresses of pure early-exit
    /// statements that `lower_loop_body` hoists above that `Let` window.
    hoisted_by_stmt: &'p HashMap<usize, Vec<usize>>,
    /// Address of the statement currently being planned in `walk_list`.
    cur_stmt_addr: usize,
    /// Locals captured by any closure/generator/future/actor anywhere in the
    /// function body: such locals remain observable through the closure even
    /// after `return` / `break` without a syntactic mention at the exit site.
    captured_locals: HashSet<usize>,
    /// Class-typed locals (`is_ref`) proven to be the sole handle to their
    /// class type in the function body: uncaptured, no global/other-local/expr
    /// may alias that class type (including closures, traits, mixins, pointers,
    /// generic templates, and ANY), never rebound, and only ever used as direct
    /// `FieldAccess` receivers.
    unaliased_class_roots: HashSet<usize>,
    /// Addresses of direct `HirStmt::Assign { target: Local(b), value: r.f }`
    /// statements immediately followed by `r.f = []` (with `r` in
    /// `unaliased_class_roots`, `b != r`, not inside a loop) whose control-flow
    /// prefix before the take executes no non-pure calls/closures/unsafe blocks
    /// and never reads or escapes `r.f` non-scalarly.
    clean_direct_class_field_takes: HashSet<usize>,
    /// Parameters already copied to a private buffer on function entry (`lowering_core.rs` Site J).
    pub entry_copied_params: &'p HashSet<usize>,
    /// Argument/value expressions inside `hir_functions_by_name` bodies already planned for `rt_array_copy`.
    pub preplanned_callee_copies: &'p HashSet<usize>,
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
        self.captured_locals = collect_captured_locals(body);
        self.unaliased_class_roots = collect_unaliased_class_roots(
            body,
            self.param_tys,
            self.local_tys,
            &self.captured_locals,
            self.is_ref,
            self.may_alias_class,
            self.global_may_alias_class,
        );
        self.clean_direct_class_field_takes = if self.has_contract_or_suspension {
            HashSet::new()
        } else {
            collect_clean_direct_class_field_takes(
                body,
                &self.unaliased_class_roots,
                self.param_count,
                &self.captured_locals,
                self.is_array,
                self.has_inject_ctor,
            )
        };
        // Pass 1 counts the store sites and exempted take windows; pass 2 decides.
        self.counting = true;
        self.walk_list(body, &mut Vec::new());
        self.takes.clear();
        self.alias_origins.clear();
        self.counting = false;
        self.site = 0;
        self.step = 0;
        self.walk_list(body, &mut Vec::new());
        self.alias_origins.clear();
    }

    fn walk_list<'h>(&mut self, list: &'h [HirStmt], frames: &mut Vec<Frame<'h>>) {
        let mut registered_defers = 0;
        for (i, stmt) in list.iter().enumerate() {
            let rest = &list[i + 1..];
            let first = self.site;
            let first_step = self.step;
            self.cur_step = first_step;
            self.step += 1;
            let prev_stmt_addr = self.cur_stmt_addr;
            self.cur_stmt_addr = stmt as *const HirStmt as usize;
            self.plan_stmt(stmt, rest, frames);
            self.cur_stmt_addr = prev_stmt_addr;
            let direct = self.site;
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
                    is_defer: false,
                });
                self.walk_list(child, frames);
                frames.pop();
            }
            if self.counting {
                let upto = if loop_body.is_some() { self.site } else { direct };
                for end in &mut self.site_end[first..upto] {
                    *end = self.site;
                }
                if loop_body.is_some() {
                    for (_, _, _, end) in &mut self.exempt {
                        if *end > first_step && *end <= self.step {
                            *end = self.step;
                        }
                    }
                }
            }
            // A deferred body runs when this list ends, after everything in
            // `rest`: for the statements that follow it is trailing code, like
            // the rest of an enclosing list. Without this frame a store after
            // `defer: print a[0]` saw no later read of `a` and shared it.
            // seed_array_move_defer_bodies_unaudited_in_stmt_walkers_2026-12-23
            if let HirStmt::Defer { body } = stmt {
                frames.push(Frame {
                    rest: body,
                    loop_body: None,
                    loop_cond: None,
                    is_defer: true,
                });
                registered_defers += 1;
            }
        }
        frames.truncate(frames.len() - registered_defers);
    }

    fn plan_stmt(&mut self, stmt: &HirStmt, rest: &[HirStmt], frames: &[Frame<'_>]) {
        match stmt {
            HirStmt::Let {
                local_index,
                ty,
                value: Some(value),
            } => {
                self.takes.remove(local_index);
                self.alias_origins.remove(local_index);
                self.alias_origins.retain(|_, (root, _)| *root != *local_index);
                // `var v2 = v`: the binding copies the struct block (site G),
                // as the declared type; `val o: V? = v` copies nothing.
                // Lowering copies as the local's declared type (`effective_declared_ty`).
                let copy_ty = local_index
                    .checked_sub(self.param_count)
                    .and_then(|i| self.local_tys.get(i).copied())
                    .unwrap_or(*ty);
                let let_array_ty = if (self.is_array)(copy_ty) { copy_ty } else { value.ty };
                if let Some((r, paths)) = self
                    .struct_local(value)
                    .filter(|(r, p)| r != local_index && (self.struct_arrays)(copy_ty) == *p)
                {
                    if put_back(value, *local_index, rest, frames, self).is_some() {
                        self.take(*local_index, value);
                    } else {
                        self.decide_struct(value, r, &paths, Some((*local_index, Vec::new())), rest, frames);
                    }
                } else if let Some(paths) = self
                    .struct_global(value)
                    .filter(|p| (self.struct_arrays)(copy_ty) == *p)
                {
                    if !self.counting {
                        self.add_out_struct(value, paths);
                    }
                } else if let Some((r, base, alias, paths)) = self
                    .getter_place(value)
                    .filter(|(r, _, _, p)| r != local_index && (self.struct_arrays)(copy_ty) == *p)
                {
                    self.decide_struct_parts(
                        value,
                        r,
                        &base,
                        alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                        &paths,
                        Some((*local_index, Vec::new())),
                        rest,
                        frames,
                    );
                } else if let Some((r, _)) = self
                    .array_local(value)
                    .and_then(|_| self.resolve_place_origin(value))
                    .filter(|(r, _)| (self.is_dict)(value.ty) && r != local_index)
                {
                    self.decide(value, r, Some((*local_index, Vec::new())), false, rest, frames);
                } else if (self.is_dict)(value.ty) && self.array_global(value) {
                    if !self.counting {
                        self.out.insert(value as *const HirExpr as usize);
                    }
                } else if (self.is_deep_array)(let_array_ty) && is_direct_place(value) {
                    self.plan_let_deep_array(value, *local_index, rest, frames);
                } else if (self.is_array)(value.ty) || (self.is_dict)(value.ty) {
                    if let Some(src_expr) = extracted_container_place(value) {
                        if let Some((r_orig, src_pats)) = self.resolve_place_origin(src_expr) {
                            if r_orig != *local_index {
                                let alias = self.alias_key(src_expr);
                                let alias = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                                self.decide_with_src(
                                    value,
                                    r_orig,
                                    &src_pats,
                                    alias,
                                    Some((*local_index, Vec::new())),
                                    false,
                                    rest,
                                    frames,
                                );
                            }
                        }
                    }
                } else if !(self.is_array)(copy_ty) && !(self.is_dict)(copy_ty) {
                    if let Some((r, pats)) = place_pats(value) {
                        if r != *local_index {
                            let resolved = if let Some((orig_r, mut orig_pats)) = self.alias_origins.get(&r).cloned() {
                                orig_pats.extend(pats);
                                (orig_r, orig_pats)
                            } else {
                                (r, pats)
                            };
                            self.alias_origins.insert(*local_index, resolved);
                        }
                    }
                }
                self.plan_expr(value, Some(*local_index), Some(Vec::new()), rest, frames)
            }
            HirStmt::Let {
                local_index,
                value: None,
                ..
            } => {
                self.takes.remove(local_index);
                self.alias_origins.remove(local_index);
                self.alias_origins.retain(|_, (root, _)| *root != *local_index);
            }
            HirStmt::Assign { target, value } => {
                if let HirExprKind::Local(b) = target.kind {
                    self.alias_origins.remove(&b);
                    self.alias_origins.retain(|_, (root, _)| *root != b);
                }
                // The store back `P = b` of a take, with `b` dead after it,
                // restores the slot `b` was taken from: no second holder.
                let stored_back = matches!(value.kind, HirExprKind::Local(b)
                    if self.takes.get(&b).is_some_and(|(p, _, _)| p == target)
                        && !self.after(b, Probe::Mentions, rest, frames));
                if let HirExprKind::Local(b) = value.kind {
                    if stored_back {
                        if let Some((_, start, end)) = self.takes.remove(&b) {
                            if self.counting {
                                for (_, _, _, step_end) in &mut self.exempt[start..end] {
                                    *step_end = self.cur_step + 1;
                                }
                            }
                        }
                    }
                }
                // A rebinding ends a take (re-added below when it is one).
                let rebound = match target.kind {
                    HirExprKind::Local(b) => Some(b),
                    _ => None,
                };
                if let Some(b) = rebound {
                    self.takes.remove(&b);
                }
                let holder = assign_holder(target);
                let target_place = place_pats(target);
                let ext_target = self.is_external_sink_target(target);
                let global_target = Self::global_place_pats(target);
                let is_non_field_global_target =
                    global_target.is_some() && !matches!(target.kind, HirExprKind::FieldAccess { .. });
                // Lowering copies as `target.ty` (or `value.ty` when `ANY`) for a
                // local target, and as `value.ty` for field/index targets
                // (`lowering_stmt.rs` sites H / index).
                let copy_ty = match &target.kind {
                    HirExprKind::Local(_) if target.ty != TypeId::ANY => target.ty,
                    _ => value.ty,
                };
                if let Some((r, paths)) = self
                    .struct_local(value)
                    .filter(|(_, p)| !(self.is_tuple_field)(target) && (self.struct_arrays)(copy_ty) == *p)
                {
                    let taken = matches!(
                        target.kind,
                        HirExprKind::Local(b) if put_back(value, b, rest, frames, self).is_some()
                    );
                    if is_non_field_global_target && !stored_back {
                        self.decide_struct_for_global(value, r, &paths, rest, frames);
                    } else if !is_local(target, r) && !taken && !stored_back {
                        if ext_target {
                            self.decide_struct(
                                value,
                                r,
                                &paths,
                                Some((EXTERNAL_SINK_HOLDER, Vec::new())),
                                rest,
                                frames,
                            );
                        } else if let Some((h, slot)) = target_place.clone() {
                            self.decide_struct(value, r, &paths, Some((h, slot)), rest, frames);
                        }
                    }
                    if let (Some(b), true) = (rebound, taken) {
                        self.take(b, value);
                    }
                } else if let Some(paths) = self
                    .struct_global(value)
                    .filter(|p| !(self.is_tuple_field)(target) && (self.struct_arrays)(copy_ty) == *p)
                {
                    let same_global = is_non_field_global_target && global_target == Self::global_place_pats(value);
                    if !same_global && (is_non_field_global_target || target_place.is_some()) && !self.counting {
                        self.add_out_struct(value, paths);
                    }
                } else if let Some((r, base, alias, paths)) = self
                    .getter_place(value)
                    .filter(|(_, _, _, p)| !(self.is_tuple_field)(target) && (self.struct_arrays)(copy_ty) == *p)
                {
                    if is_non_field_global_target {
                        self.decide_struct_parts_for_global(
                            value,
                            r,
                            &base,
                            alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                            &paths,
                            rest,
                            frames,
                        );
                    } else if !is_local(target, r) {
                        if ext_target {
                            self.decide_struct_parts(
                                value,
                                r,
                                &base,
                                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                                &paths,
                                Some((EXTERNAL_SINK_HOLDER, Vec::new())),
                                rest,
                                frames,
                            );
                        } else if let Some((h, slot)) = target_place.clone() {
                            self.decide_struct_parts(
                                value,
                                r,
                                &base,
                                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                                &paths,
                                Some((h, slot)),
                                rest,
                                frames,
                            );
                        }
                    }
                    let (val_holder, prefix) = if ext_target {
                        (Some(EXTERNAL_SINK_HOLDER), Some(Vec::new()))
                    } else {
                        match target_place {
                            Some((h, p)) => (Some(h), Some(p)),
                            None => (holder, None),
                        }
                    };
                    self.plan_expr(value, val_holder, prefix, rest, frames);
                } else if let Some(r) = self.array_local(value) {
                    // Direct non-tuple FieldAccess place stores already emit
                    // `rt_array_copy` / `rt_dict_copy` in `lowering_stmt.rs`.
                    let field_already_copies =
                        matches!(target.kind, HirExprKind::FieldAccess { .. }) && !(self.is_tuple_field)(target);
                    let (arr_holder, slot) = if !field_already_copies && ext_target {
                        (Some(EXTERNAL_SINK_HOLDER), Vec::new())
                    } else {
                        (holder, target_place.map(|(_, p)| p).unwrap_or_default())
                    };
                    // `x = x` creates no second holder.
                    if is_non_field_global_target {
                        self.decide_for_global(value, r, target.ty, rest, frames);
                    } else if matches!(target.kind, HirExprKind::FieldAccess { .. })
                        && !(self.is_tuple_field)(target)
                        && ((self.is_deep_array)(value.ty) || (self.is_deep_array)(target.ty))
                    {
                        self.plan_field_store_deep_array(value, r, rest, frames);
                    } else if arr_holder.is_some() && !is_local(target, r) {
                        // Direct local field-take (`b = r.f` immediately followed
                        // by `r.f = []`) proven clean by `collect_clean_direct_class_field_takes`:
                        // unaliased class receiver, not inside a loop, zero sibling
                        // sub-expressions in `stmt`, and no prior call/closure/unsafe
                        // block or non-scalar read/escape of `r.f` in the prefix.
                        let direct_class_field_take =
                            self.clean_direct_class_field_takes.contains(&(stmt as *const HirStmt as usize));
                        if direct_class_field_take {
                            self.decide_direct_class_field_take(value, r, rest, frames);
                        } else {
                            self.decide(value, r, arr_holder.map(|h| (h, slot)), false, rest, frames);
                        }
                    }
                } else if self.array_global(value) {
                    let same_global = is_non_field_global_target && global_target == Self::global_place_pats(value);
                    if !same_global && !self.counting {
                        let key = value as *const HirExpr as usize;
                        let is_deep = (self.is_deep_array)(value.ty) || (self.is_deep_array)(target.ty);
                        if is_non_field_global_target || holder.is_some() {
                            self.out.insert(key);
                            if is_deep {
                                self.out_deep.insert(key);
                            }
                        } else if matches!(target.kind, HirExprKind::FieldAccess { .. })
                            && !(self.is_tuple_field)(target)
                            && is_deep
                        {
                            self.out_deep.insert(key);
                        }
                    }
                } else if ((self.is_array)(value.ty) || (self.is_dict)(value.ty))
                    && (holder.is_some() || ext_target || is_non_field_global_target)
                    && extracted_container_place(value).is_some()
                {
                    let eff_holder = if ext_target {
                        Some(EXTERNAL_SINK_HOLDER)
                    } else {
                        holder
                    };
                    if let Some(src_expr) = extracted_container_place(value) {
                        if let Some((r_orig, src_pats)) = self.resolve_place_origin(src_expr) {
                            let alias = self.alias_key(src_expr);
                            let alias = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                            if is_non_field_global_target {
                                self.decide_for_global_with_src(value, r_orig, &src_pats, alias, target.ty, rest, frames);
                            } else if eff_holder.is_some_and(|h| h != r_orig) {
                                let slot = if ext_target {
                                    Vec::new()
                                } else {
                                    target_place.as_ref().map(|(_, p)| p.clone()).unwrap_or_default()
                                };
                                self.decide_with_src(
                                    value,
                                    r_orig,
                                    &src_pats,
                                    alias,
                                    eff_holder.map(|h| (h, slot)),
                                    false,
                                    rest,
                                    frames,
                                );
                            }
                        }
                    }
                    let eff_prefix = if ext_target {
                        Some(Vec::new())
                    } else {
                        target_place.map(|(_, p)| p)
                    };
                    self.plan_expr(value, eff_holder, eff_prefix, rest, frames);
                } else if let Some(x) = self_reassign_call(target, value).filter(|_| copy_move_enabled()) {
                    // `x = f(.., x, ..)` is planned as its two-statement
                    // spelling `val t = f(.., x, ..); x = t`: the call's holder
                    // is a fresh `t` and the scans see `x = t` first, so a later
                    // use of the NEW `x` no longer reads as a use of the buffer
                    // handed to `f`. Every other rule (a parameter's caller,
                    // class aliases, an earlier store of `x`, a later write
                    // through the new `x` while another holder keeps the old
                    // buffer) applies unchanged. `mir_function = pass(mir_function)`
                    // copied the whole MirFunction per pass.
                    let rebind = HirStmt::Assign {
                        target: target.clone(),
                        value: HirExpr {
                            kind: HirExprKind::Local(REBIND_TEMP),
                            ty: value.ty,
                        },
                    };
                    let rest2: Vec<HirStmt> = std::iter::once(rebind).chain(rest.iter().cloned()).collect();
                    let outer = self.rebind.replace((stmt as *const HirStmt as usize, x));
                    self.plan_expr(value, Some(REBIND_TEMP), Some(Vec::new()), &rest2, frames);
                    self.rebind = outer;
                } else {
                    let (val_holder, prefix) = if ext_target {
                        (Some(EXTERNAL_SINK_HOLDER), Some(Vec::new()))
                    } else {
                        match target_place {
                            Some((h, p)) => (Some(h), Some(p)),
                            None => (holder, None),
                        }
                    };
                    self.plan_expr(value, val_holder, prefix, rest, frames);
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
        // Pointer-identity / transient-promotion callees (`promote_and_release_transient_owner_roots([self.builder])`,
        // `rt_transient_heap_promote([owner])`, etc.) inspect or promote the caller's live heap
        // handles in place, so neither their arguments nor `[owner]` carrier literals may plan
        // private copies.
        let pointer_identity_call = match &e.kind {
            HirExprKind::Call { func, .. } => {
                if (self.is_pointer_identity_enum)(e.ty)
                    || matches!(&func.kind, HirExprKind::Global(callee) if is_pointer_identity_carrier_ctor(callee))
                {
                    true
                } else if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) {
                    matches!(&func.kind, HirExprKind::Global(callee) if is_pointer_identity_callee(callee))
                } else {
                    false
                }
            }
            HirExprKind::MethodCall { method, .. } => is_pointer_identity_callee(method),
            _ => false,
        };
        if pointer_identity_call {
            return;
        }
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
            HirExprKind::Tuple(items) => items.iter().map(|v| (v, step(&prefix, Pat::Any))).collect(),
            HirExprKind::Call { func, args } if is_wrap_ctor(func) || (self.enum_ctor)(e.ty, func) => {
                args.iter().map(|v| (v, step(&prefix, Pat::Any))).collect()
            }
            _ => Vec::new(),
        };
        // Lowering copies a value-struct place as a struct-literal field, a
        // repeated array-literal element (`array_literal_dup_place`), or any
        // planned array-literal element (including single-element `[v]`);
        // a dict value or wrapper payload keeps the source block.
        // A struct-literal field copies as its DECLARED type (`P(o: v)` with
        // `o: V?` copies nothing).
        let struct_copied = |i: usize| match &e.kind {
            HirExprKind::StructInit { ty, fields } => (self.struct_field_ty)(*ty, i)
                .is_some_and(|d| (self.struct_arrays)(d) == (self.struct_arrays)(fields[i].ty)),
            HirExprKind::Array(_) | HirExprKind::Tuple(_) => true,
            HirExprKind::Call { func, .. } if is_wrap_ctor(func) || (self.enum_ctor)(e.ty, func) => true,
            _ => false,
        };
        // Track duplicate places across an entire escaping aggregate literal tree
        // (`Two(p: d, q: d)`, `[d, d]`, `(d, d)`, `{"a": d, "b": d}`,
        // `TwoNested(p: d, q: [d])`, `Outer(a: Inner(xs: d), b: Inner(xs: d))`,
        // `Two(p: if c: d else: e, q: d)`, `var t = Two(p: d, q: d); return t`, etc.).
        let opened_escaping_agg = !slots.is_empty()
            && self.escaping_agg_seen.is_none()
            && self.is_escaping_aggregate(holder, prefix.as_deref(), rest, frames);
        if opened_escaping_agg {
            self.escaping_agg_seen = Some(Vec::new());
        }
        for (i, (v, slot)) in slots.iter().enumerate() {
            let allow_struct_copy = struct_copied(i);
            let slot_pats = slot.clone().unwrap_or_else(|| vec![Pat::Any]);
            self.plan_aggregate_slot(v, &slot_pats, allow_struct_copy, holder, rest, frames);
        }
        // `rows.push(a)` / `d.set(k, a)`: the receiver becomes a holder of `a`.
        if let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        {
            let ext_recv = self.is_external_sink_collection_receiver(receiver);
            if (self.is_array)(receiver.ty) && matches!(method.as_str(), "push" | "append" | "insert" | "unshift") {
                let recv_is_global = Self::global_place_pats(receiver).is_some();
                let recv_holder = if ext_recv {
                    Some((EXTERNAL_SINK_HOLDER, vec![Pat::Index]))
                } else {
                    place_pats(receiver).map(|(h, mut p)| {
                        p.push(Pat::Index);
                        (h, p)
                    })
                };
                let res_holder = prefix.as_ref().and_then(|p| {
                    holder.map(|h| {
                        let mut s = p.clone();
                        s.push(Pat::Index);
                        (h, s)
                    })
                });
                let in_loop = frames.iter().any(|f| f.loop_body.is_some());
                for v in args {
                    if let Some(r) = self.array_local(v) {
                        if recv_is_global {
                            self.decide_for_global(v, r, v.ty, rest, frames);
                        } else {
                            self.decide(v, r, recv_holder.clone(), false, rest, frames);
                            let (orig_r, orig_src) = self
                                .resolve_place_origin(v)
                                .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
                            let alias = self.alias_key(v);
                            let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                            let repeated_in_loop =
                                in_loop && self.read_after(orig_r, &orig_src, alias_ref, None, false, rest, frames);
                            if !self.counting
                                && (self.stores.get(&orig_r).is_some_and(|sites| {
                                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                                }) || repeated_in_loop)
                                && recv_holder.as_ref().is_some_and(|(h, s)| {
                                    self.is_escaping_aggregate(Some(*h), Some(s), rest, frames)
                                })
                            {
                                let key = v as *const HirExpr as usize;
                                self.out.insert(key);
                                if (self.is_deep_array)(v.ty) {
                                    self.out_deep.insert(key);
                                }
                            }
                        }
                    } else if self.array_global(v) && !self.counting {
                        let key = v as *const HirExpr as usize;
                        self.out.insert(key);
                        if (self.is_deep_array)(v.ty) {
                            self.out_deep.insert(key);
                        }
                    }
                }
                if matches!(method.as_str(), "push" | "append") && args.len() == 1 {
                    let v = &args[0];
                    if let Some((r, paths)) = self.struct_local(v) {
                        if recv_is_global {
                            self.decide_struct_for_global(v, r, &paths, rest, frames);
                        } else {
                            let target_holder = recv_holder.or(res_holder);
                            self.decide_struct(v, r, &paths, target_holder.clone(), rest, frames);
                            let (orig_r, orig_src) = self
                                .resolve_place_origin(v)
                                .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
                            let alias = self.alias_key(v);
                            let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                            let repeated_in_loop =
                                in_loop && self.read_after(orig_r, &orig_src, alias_ref, None, false, rest, frames);
                            if !self.counting
                                && (self.stores.get(&r).is_some_and(|sites| {
                                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                                }) || self.stores.get(&orig_r).is_some_and(|sites| {
                                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                                }) || repeated_in_loop)
                                && target_holder.as_ref().is_some_and(|(h, s)| {
                                    self.is_escaping_aggregate(Some(*h), Some(s), rest, frames)
                                })
                            {
                                self.add_out_struct(v, paths);
                            }
                        }
                    } else if let Some(paths) = self.struct_global(v) {
                        if !self.counting {
                            self.add_out_struct(v, paths);
                        }
                    } else if let Some((r, base, alias, paths)) = self.getter_place(v) {
                        if recv_is_global {
                            self.decide_struct_parts_for_global(
                                v,
                                r,
                                &base,
                                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                                &paths,
                                rest,
                                frames,
                            );
                        } else {
                            self.decide_struct_parts(
                                v,
                                r,
                                &base,
                                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                                &paths,
                                recv_holder.or(res_holder),
                                rest,
                                frames,
                            );
                        }
                    }
                } else if method == "insert" && args.len() == 2 {
                    let v = &args[1];
                    if let Some((r, paths)) = self.struct_local(v) {
                        if recv_is_global {
                            self.decide_struct_for_global(v, r, &paths, rest, frames);
                        } else {
                            let target_holder = res_holder.or(recv_holder);
                            self.decide_struct(v, r, &paths, target_holder.clone(), rest, frames);
                            let (orig_r, orig_src) = self
                                .resolve_place_origin(v)
                                .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
                            let alias = self.alias_key(v);
                            let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                            let repeated_in_loop =
                                in_loop && self.read_after(orig_r, &orig_src, alias_ref, None, false, rest, frames);
                            if !self.counting
                                && (self.stores.get(&r).is_some_and(|sites| {
                                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                                }) || self.stores.get(&orig_r).is_some_and(|sites| {
                                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                                }) || repeated_in_loop)
                                && target_holder.as_ref().is_some_and(|(h, s)| {
                                    self.is_escaping_aggregate(Some(*h), Some(s), rest, frames)
                                })
                            {
                                self.add_out_struct(v, paths);
                            }
                        }
                    } else if let Some(paths) = self.struct_global(v) {
                        if !self.counting {
                            self.add_out_struct(v, paths);
                        }
                    } else if let Some((r, base, alias, paths)) = self.getter_place(v) {
                        if recv_is_global {
                            self.decide_struct_parts_for_global(
                                v,
                                r,
                                &base,
                                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                                &paths,
                                rest,
                                frames,
                            );
                        } else {
                            self.decide_struct_parts(
                                v,
                                r,
                                &base,
                                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                                &paths,
                                res_holder.or(recv_holder),
                                rest,
                                frames,
                            );
                        }
                    }
                }
            } else if (self.is_dict)(receiver.ty) && matches!(method.as_str(), "insert" | "set") && args.len() == 2 {
                let recv_is_global = Self::global_place_pats(receiver).is_some();
                let recv_holder = if ext_recv {
                    Some((EXTERNAL_SINK_HOLDER, vec![Pat::Any]))
                } else {
                    place_pats(receiver).map(|(h, mut p)| {
                        p.push(Pat::Any);
                        (h, p)
                    })
                };
                let in_loop = frames.iter().any(|f| f.loop_body.is_some());
                let v = &args[1];
                if let Some(r) = self.array_local(v) {
                    if recv_is_global {
                        self.decide_for_global(v, r, v.ty, rest, frames);
                    } else {
                        self.decide(v, r, recv_holder.clone(), false, rest, frames);
                        let (orig_r, orig_src) = self
                            .resolve_place_origin(v)
                            .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
                        let alias = self.alias_key(v);
                        let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                        let repeated_in_loop =
                            in_loop && self.read_after(orig_r, &orig_src, alias_ref, None, false, rest, frames);
                        if !self.counting
                            && (self.stores.get(&r).is_some_and(|sites| {
                                sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                            }) || self.stores.get(&orig_r).is_some_and(|sites| {
                                sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                            }) || repeated_in_loop)
                            && recv_holder.as_ref().is_some_and(|(h, s)| {
                                self.is_escaping_aggregate(Some(*h), Some(s), rest, frames)
                            })
                        {
                            let key = v as *const HirExpr as usize;
                            self.out.insert(key);
                            if (self.is_deep_array)(v.ty) {
                                self.out_deep.insert(key);
                            }
                        }
                    }
                } else if self.array_global(v) && !self.counting {
                    let key = v as *const HirExpr as usize;
                    self.out.insert(key);
                    if (self.is_deep_array)(v.ty) {
                        self.out_deep.insert(key);
                    }
                } else if let Some((r, paths)) = self.struct_local(v) {
                    if recv_is_global {
                        self.decide_struct_for_global(v, r, &paths, rest, frames);
                    } else {
                        self.decide_struct(v, r, &paths, recv_holder.clone(), rest, frames);
                        let (orig_r, orig_src) = self
                            .resolve_place_origin(v)
                            .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
                        let alias = self.alias_key(v);
                        let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
                        let repeated_in_loop =
                            in_loop && self.read_after(orig_r, &orig_src, alias_ref, None, false, rest, frames);
                        if !self.counting
                            && (self.stores.get(&r).is_some_and(|sites| {
                                sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                            }) || self.stores.get(&orig_r).is_some_and(|sites| {
                                sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                            }) || repeated_in_loop)
                            && recv_holder.as_ref().is_some_and(|(h, s)| {
                                self.is_escaping_aggregate(Some(*h), Some(s), rest, frames)
                            })
                        {
                            self.add_out_struct(v, paths);
                        }
                    }
                } else if let Some(paths) = self.struct_global(v) {
                    if !self.counting {
                        self.add_out_struct(v, paths);
                    }
                } else if let Some((r, base, alias, paths)) = self.getter_place(v) {
                    if recv_is_global {
                        self.decide_struct_parts_for_global(
                            v,
                            r,
                            &base,
                            alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                            &paths,
                            rest,
                            frames,
                        );
                    } else {
                        self.decide_struct_parts(
                            v,
                            r,
                            &base,
                            alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                            &paths,
                            recv_holder,
                            rest,
                            frames,
                        );
                    }
                }
            }
        }
        // By-value argument to an in-module callee whose non-scalar result can
        // carry the uncopied buffer (`wrap(a)` -> `Some(a)`, `mk(buf, n)` -> `P`),
        // or where another argument/receiver aliases & writes it during the call.
        // External keeps inside the callee (`M = [b]`, `M.push(b)`, field/slot
        // stores) are decided at the keep site inside the callee itself.
        let passed: Vec<(&HirExpr, bool, bool)> = match &e.kind {
            HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) => match &func.kind {
                // The scalar-reader exemption holds only when every other
                // non-scalar argument is also scalar-read-only in this callee,
                // so nothing can mutate or retain the buffer through an alias
                // while the callee reads it.
                HirExprKind::Global(callee) => {
                    // A scalar/buffer-free result holds no buffer.
                    let result_holds = !is_scalar(e.ty) && !((self.no_buffer)(e.ty) && e.ty != TypeId::ANY);
                    args.iter()
                        .enumerate()
                        .filter_map(|(pos, a)| {
                            let aliased_write = self.call_arg_aliased_write(callee, args, pos, a);
                            let reach = result_holds && self.param_may_reach_result(callee, pos);
                            let no_other_arg_writes =
                                !aliased_write && self.callee_other_args_scalar_read_only(callee, args, pos);
                            if aliased_write
                                || (reach
                                    && !(self.ro)(callee, pos, args.len())
                                    && self.callee_keeps_param(callee, pos, no_other_arg_writes))
                            {
                                Some((a, reach, aliased_write))
                            } else {
                                None
                            }
                        })
                        .collect()
                }
                _ => Vec::new(),
            },
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if !((self.is_array)(receiver.ty) && matches!(method.as_str(), "push" | "append" | "insert" | "unshift")) => {
                args.iter()
                    .enumerate()
                    .filter_map(|(pos, a)| {
                        self.method_arg_aliased_write(receiver, method, args, pos, a)
                            .then_some((a, false, true))
                    })
                    .collect()
            }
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
            .map(|(v, reach, _)| {
                if *reach && (self.array_local(v).is_some() || self.struct_local(v).is_some()) {
                    place_pats(v)
                } else {
                    None
                }
            })
            .collect();
        let result_holder = match (holder, &prefix) {
            (Some(h), Some(p)) => {
                let mut slot = p.clone();
                slot.push(Pat::Any);
                Some((h, slot))
            }
            _ => None,
        };
        let mut passed_struct_sites: Vec<(usize, usize)> = Vec::new();
        for (i, (v, reach, force_copy)) in passed.iter().enumerate() {
            if let Some(r) = self.array_local(v) {
                if *force_copy {
                    if !self.next_site(r) {
                        let key = *v as *const HirExpr as usize;
                        self.out.insert(key);
                        if (self.is_deep_array)(v.ty) {
                            self.out_deep.insert(key);
                        }
                    }
                    continue;
                }
                if !*reach {
                    self.decide(v, r, None, false, rest, frames);
                    continue;
                }
                if !self.counting && places[i].is_some() && places[..i].contains(&places[i]) {
                    let key = *v as *const HirExpr as usize;
                    self.out.insert(key);
                    if (self.is_deep_array)(v.ty) {
                        self.out_deep.insert(key);
                    }
                    self.site += 1;
                    continue;
                }
                self.decide(v, r, result_holder.clone(), true, rest, frames);
            } else if let Some((r, paths)) = self.struct_local(v) {
                passed_struct_sites.push((*v as *const HirExpr as usize, self.site));
                if *force_copy {
                    if !self.next_site(r) {
                        self.add_out_struct(v, paths);
                    }
                    continue;
                }
                if !*reach {
                    self.decide_struct(v, r, &paths, None, rest, frames);
                    continue;
                }
                if !self.counting && places[i].is_some() && places[..i].contains(&places[i]) {
                    self.add_out_struct(v, paths);
                    self.site += 1;
                    continue;
                }
                self.decide_struct(v, r, &paths, result_holder.clone(), rest, frames);
            } else if (*force_copy || *reach) && !self.counting {
                if (self.is_array)(v.ty) || (self.is_dict)(v.ty) {
                    if Self::global_place_pats(v).is_some() {
                        let key = *v as *const HirExpr as usize;
                        self.out.insert(key);
                        if (self.is_deep_array)(v.ty) {
                            self.out_deep.insert(key);
                        }
                    }
                } else {
                    let paths = (self.struct_arrays)(v.ty);
                    if !paths.is_empty() && (Self::global_place_pats(v).is_some() || (*force_copy && self.getter_place(v).is_some())) {
                        self.add_out_struct(v, paths);
                    }
                }
            }
        }
        // By-value value-struct arguments to escaping calls or methods (`f_id(a)`,
        // `put(a)`, `h.set_direct(a)`): site-J only copies the struct block, so
        // copy array fields when the callee can escape the parameter AND the
        // caller can still observe those array fields (or another holder/repeated
        // escaping argument aliases them). Zero copies when the caller moved or
        // only reads scalar/disjoint fields afterwards (`lex_next`).
        let mut struct_esc_places: Vec<Option<(usize, Vec<Pat>)>> = Vec::new();
        match &e.kind {
            HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) => {
                match &func.kind {
                    HirExprKind::Global(callee) => {
                        if !is_pointer_identity_callee(callee) {
                            for (pos, v) in args.iter().enumerate() {
                                let Some((r, paths)) = self.struct_local(v) else {
                                    continue;
                                };
                                if (self.mut_param)(callee, pos) {
                                    continue;
                                }
                                let escapes = if let Some((_, local_idx)) = (self.callee_param_info)(callee, pos) {
                                    self.param_struct_escapes
                                        .get(callee.as_str())
                                        .and_then(|flags| flags.get(local_idx))
                                        .copied()
                                        .unwrap_or(false)
                                } else {
                                    (self.escaping_unknown_callee)(callee)
                                        && !(self.foreign_param_readonly)(callee, pos)
                                        && (e.ty == TypeId::ANY
                                            || e.ty == TypeId::VOID
                                            || e.ty == TypeId::NIL
                                            || !(self.no_buffer)(e.ty))
                                };
                                if escapes {
                                    let p = place_pats(v);
                                    let dup = p.is_some() && struct_esc_places.contains(&p);
                                    struct_esc_places.push(p);
                                    let reuse_site = passed_struct_sites
                                        .iter()
                                        .find(|(k, _)| *k == v as *const HirExpr as usize)
                                        .map(|(_, s)| *s);
                                    self.decide_struct_escape_arg(v, r, &paths, dup, reuse_site, rest, frames);
                                }
                            }
                        }
                    }
                    _ => {
                        // Indirect closure calls with a declared non-ANY param type
                        // skip the indirect snapshot in lowering_expr_call.rs.
                        for v in args {
                            let Some((r, paths)) = self.struct_local(v) else {
                                continue;
                            };
                            let p = place_pats(v);
                            let dup = p.is_some() && struct_esc_places.contains(&p);
                            struct_esc_places.push(p);
                            self.decide_struct_escape_arg(v, r, &paths, dup, None, rest, frames);
                        }
                    }
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if !((self.is_array)(receiver.ty) && matches!(method.as_str(), "push" | "append" | "insert" | "unshift"))
                && !is_pointer_identity_callee(method) => {
                for (pos, v) in args.iter().enumerate() {
                    let Some((r, paths)) = self.struct_local(v) else {
                        continue;
                    };
                    let Some(info) = (self.method_escape_info)(receiver.ty, method, pos) else {
                        continue;
                    };
                    let escapes = match info {
                        Some((fn_name, _, local_idx)) => {
                            !is_pointer_identity_callee(&fn_name)
                                && self
                                    .param_struct_escapes
                                    .get(&fn_name)
                                    .and_then(|flags| flags.get(local_idx))
                                    .copied()
                                    .unwrap_or(false)
                        }
                        None => false,
                    };
                    if escapes {
                        let p = place_pats(v);
                        let dup = p.is_some() && struct_esc_places.contains(&p);
                        struct_esc_places.push(p);
                        let reuse_site = passed_struct_sites
                            .iter()
                            .find(|(k, _)| *k == v as *const HirExpr as usize)
                            .map(|(_, s)| *s);
                        self.decide_struct_escape_arg(v, r, &paths, dup, reuse_site, rest, frames);
                    }
                }
            }
            _ => {}
        }
        // Lambda / block bodies are not planned (status quo there).
        if matches!(
            e.kind,
            HirExprKind::Lambda { .. } | HirExprKind::Block(_) | HirExprKind::UnsafeBlock { .. }
        ) {
            if opened_escaping_agg {
                self.escaping_agg_seen = None;
            }
            return;
        }
        if self.escaping_agg_seen.is_some() {
            if let HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } = &e.kind
            {
                self.plan_expr(condition, holder, None, rest, frames);
                let before = self.escaping_agg_seen.clone();
                self.plan_expr(then_branch, holder, prefix.clone(), rest, frames);
                let after_then = self.escaping_agg_seen.clone();
                if let Some(eb) = else_branch {
                    self.escaping_agg_seen = before;
                    self.plan_expr(eb, holder, prefix, rest, frames);
                    if let (Some(seen), Some(then_seen)) = (self.escaping_agg_seen.as_mut(), after_then) {
                        for item in then_seen {
                            if !seen.contains(&item) {
                                seen.push(item);
                            }
                        }
                    }
                }
                if opened_escaping_agg {
                    self.escaping_agg_seen = None;
                }
                return;
            }
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            if (self.no_buffer)(c.ty) && c.ty != TypeId::ANY {
                self.plan_expr(c, None, None, rest, frames);
                continue;
            }
            if let Some((_, p)) = slots.iter().find(|(v, _)| std::ptr::eq(*v, c)) {
                self.plan_expr(c, holder, p.clone(), rest, frames);
                continue;
            }
            let (child_holder, child_prefix) = match &e.kind {
                HirExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    if std::ptr::eq(c, condition.as_ref()) {
                        (None, None)
                    } else if std::ptr::eq(c, then_branch.as_ref())
                        || else_branch.as_deref().is_some_and(|eb| std::ptr::eq(c, eb))
                    {
                        (holder, prefix.clone())
                    } else {
                        (None, None)
                    }
                }
                HirExprKind::LetIn {
                    local_idx,
                    value,
                    body,
                } => {
                    if std::ptr::eq(c, body.as_ref()) {
                        (holder, prefix.clone())
                    } else if std::ptr::eq(c, value.as_ref()) {
                        if holder.is_some()
                            && mentions(body, *local_idx)
                            && !((self.no_buffer)(body.ty) && body.ty != TypeId::ANY)
                        {
                            (holder, step(&prefix, Pat::Any))
                        } else {
                            (Some(*local_idx), Some(Vec::new()))
                        }
                    } else {
                        (None, None)
                    }
                }
                HirExprKind::BuiltinCall { name, args }
                    if matches!(
                        name.as_str(),
                        "rt_enum_payload" | "rt_unwrap_or_self" | "rt_unwrap_or_trap" | "rt_tuple_get"
                    ) && args.first().is_some_and(|a0| std::ptr::eq(c, a0)) =>
                {
                    (holder, step(&prefix, Pat::Any))
                }
                HirExprKind::Cast { expr: inner, .. }
                | HirExprKind::FieldAccess { receiver: inner, .. }
                | HirExprKind::Index { receiver: inner, .. }
                    if std::ptr::eq(c, inner.as_ref()) && !((self.no_buffer)(e.ty) && e.ty != TypeId::ANY) =>
                {
                    (holder, step(&prefix, Pat::Any))
                }
                HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) => {
                    if let (HirExprKind::Global(callee), Some(pos)) =
                        (&func.kind, args.iter().position(|a| std::ptr::eq(c, a)))
                    {
                        let is_direct_place = self.array_local(c).is_some() || self.struct_local(c).is_some();
                        if !is_direct_place
                            && self.callee_param_reaches_external_sink(callee, pos, 0, &mut HashMap::new())
                        {
                            (Some(EXTERNAL_SINK_HOLDER), Some(vec![Pat::Any]))
                        } else if !is_direct_place
                            && !is_scalar(e.ty)
                            && !((self.no_buffer)(e.ty) && e.ty != TypeId::ANY)
                            && self.param_may_reach_result(callee, pos)
                        {
                            (holder, step(&prefix, Pat::Any))
                        } else {
                            (None, None)
                        }
                    } else {
                        (None, None)
                    }
                }
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } => {
                    if (self.is_array)(receiver.ty)
                        && matches!(method.as_str(), "push" | "append" | "insert" | "unshift")
                    {
                        let val_arg = if method == "insert" { args.get(1) } else { args.first() };
                        if val_arg.is_some_and(|a| std::ptr::eq(c, a)) {
                            if self.is_external_sink_collection_receiver(receiver) {
                                (Some(EXTERNAL_SINK_HOLDER), Some(vec![Pat::Index]))
                            } else if let Some((h, mut p)) = place_pats(receiver) {
                                p.push(Pat::Index);
                                (Some(h), Some(p))
                            } else {
                                (holder, step(&prefix, Pat::Index))
                            }
                        } else {
                            (None, None)
                        }
                    } else if (self.is_dict)(receiver.ty)
                        && matches!(method.as_str(), "insert" | "set")
                        && args.get(1).is_some_and(|a| std::ptr::eq(c, a))
                    {
                        if self.is_external_sink_collection_receiver(receiver) {
                            (Some(EXTERNAL_SINK_HOLDER), Some(vec![Pat::Any]))
                        } else if let Some((h, mut p)) = place_pats(receiver) {
                            p.push(Pat::Any);
                            (Some(h), Some(p))
                        } else {
                            (None, None)
                        }
                    } else if matches!(method.as_str(), "unwrap" | "unwrap_or" | "unwrap_or_else")
                        && std::ptr::eq(c, receiver.as_ref())
                    {
                        (holder, step(&prefix, Pat::Any))
                    } else {
                        (None, None)
                    }
                }
                _ => (None, None),
            };
            self.plan_expr(c, child_holder, child_prefix, rest, frames);
        }
        if opened_escaping_agg {
            self.escaping_agg_seen = None;
        }
    }

    fn decide(
        &mut self,
        v: &HirExpr,
        r: usize,
        holder: Option<(usize, Vec<Pat>)>,
        past_exits: bool,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        let (r, src) = self
            .resolve_place_origin(v)
            .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
        let alias = self.alias_key(v);
        let alias = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        self.decide_with_src(v, r, &src, alias, holder, past_exits, rest, frames);
    }

    fn decide_direct_class_field_take(
        &mut self,
        v: &HirExpr,
        r: usize,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        let (r, src) = self
            .resolve_place_origin(v)
            .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
        let alias = self.alias_key(v);
        let alias = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        if self.next_site(r) {
            return;
        }
        // Even for a direct field-take on an unaliased class receiver, still
        // copy if overlapping an active take, mutated in place later, or an
        // earlier/looping store of `r` already holds the buffer.
        let copy = self.taken_place_overlaps(r, &src, alias)
            || self.after(r, Probe::Changes(&src, false, alias), rest, frames)
            || self.stores.get(&r).is_some_and(|sites| {
                sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
            });
        if copy {
            let key = v as *const HirExpr as usize;
            self.out.insert(key);
            if (self.is_deep_array)(v.ty) {
                self.out_deep.insert(key);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn decide_with_src(
        &mut self,
        v: &HirExpr,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        holder: Option<(usize, Vec<Pat>)>,
        past_exits: bool,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if self.next_site(r) {
            return;
        }
        if self.needs_copy(r, src, alias, holder.as_ref(), false, false, past_exits, rest, frames) {
            let key = v as *const HirExpr as usize;
            self.out.insert(key);
            if (self.is_deep_array)(v.ty)
                && self.needs_deep_copy_for_array(r, src, alias, holder.as_ref(), rest, frames)
            {
                self.out_deep.insert(key);
            }
        }
    }

    /// Plan one slot expression of an aggregate literal (`StructInit`, `Array`,
    /// `Tuple`, `Dict`, wrap/enum ctor), recursively walking `HirExprKind::If`
    /// branches with save/restore + union of `escaping_agg_seen` so bare places
    /// (`Local`, `Global`) inside conditional slots participate in both
    /// duplicate detection and global-source copying.
    #[allow(clippy::too_many_arguments)]
    fn plan_aggregate_slot(
        &mut self,
        v: &HirExpr,
        slot_pats: &[Pat],
        allow_struct_copy: bool,
        holder: Option<usize>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if let HirExprKind::If {
            then_branch,
            else_branch,
            ..
        } = &v.kind
        {
            let before = self.escaping_agg_seen.clone();
            self.plan_aggregate_slot(then_branch, slot_pats, allow_struct_copy, holder, rest, frames);
            let after_then = self.escaping_agg_seen.clone();
            if let Some(eb) = else_branch {
                self.escaping_agg_seen = before;
                self.plan_aggregate_slot(eb, slot_pats, allow_struct_copy, holder, rest, frames);
                if let (Some(seen), Some(then_seen)) = (self.escaping_agg_seen.as_mut(), after_then) {
                    for item in then_seen {
                        if !seen.contains(&item) {
                            seen.push(item);
                        }
                    }
                }
            }
            return;
        }
        if let Some(r) = self.array_local(v) {
            let dup_in_escaping = self.record_or_detect_escaping_dup(v);
            self.decide(v, r, holder.map(|h| (h, slot_pats.to_vec())), false, rest, frames);
            if dup_in_escaping && !self.counting {
                let key = v as *const HirExpr as usize;
                self.out.insert(key);
                if (self.is_deep_array)(v.ty) {
                    self.out_deep.insert(key);
                }
            }
        } else if self.array_global(v) {
            if !self.counting {
                let key = v as *const HirExpr as usize;
                self.out.insert(key);
                if (self.is_deep_array)(v.ty) {
                    self.out_deep.insert(key);
                }
            }
        } else if let Some((r, paths)) = self.struct_local(v).filter(|_| allow_struct_copy) {
            let dup_in_escaping = self.record_or_detect_escaping_dup(v);
            self.decide_struct(v, r, &paths, holder.map(|h| (h, slot_pats.to_vec())), rest, frames);
            if dup_in_escaping && !self.counting {
                self.add_out_struct(v, paths);
            }
        } else if let Some(paths) = self.struct_global(v).filter(|_| allow_struct_copy) {
            if !self.counting {
                self.add_out_struct(v, paths);
            }
        } else if let Some((r, base, alias, paths)) = self.getter_place(v).filter(|_| allow_struct_copy) {
            self.decide_struct_parts(
                v,
                r,
                &base,
                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                &paths,
                holder.map(|h| (h, slot_pats.to_vec())),
                rest,
                frames,
            );
        }
    }

    fn is_escaping_aggregate(
        &self,
        holder: Option<usize>,
        prefix: Option<&[Pat]>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        holder.is_none()
            || holder.is_some_and(|h| {
                if h == EXTERNAL_SINK_HOLDER {
                    return true;
                }
                let slot = prefix.unwrap_or(&[]);
                holder_names(h, slot, rest, frames, self.is_array).map_or(true, |names| {
                    let mut lists = || {
                        std::iter::once(rest).chain(
                            frames
                                .iter()
                                .flat_map(|f| f.loop_body.into_iter().chain(std::iter::once(f.rest))),
                        )
                    };
                    names.iter().any(|(n, _)| lists().any(|l| self.list_escapes(l, *n)))
                })
            })
    }

    fn record_or_detect_escaping_dup(&mut self, v: &HirExpr) -> bool {
        if self.escaping_agg_seen.is_none() {
            return false;
        }
        let Some((r, p)) = self.resolve_place_origin(v) else {
            return false;
        };
        let seen = self.escaping_agg_seen.as_mut().unwrap();
        let is_dup = seen
            .iter()
            .any(|(pr, pp)| *pr == r && (pats_prefix(&p, pp) || pats_prefix(pp, &p)));
        if !is_dup {
            seen.push((r, p));
        }
        is_dup
    }

    fn needs_deep_copy_for_array(
        &self,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        holder: Option<&(usize, Vec<Pat>)>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        let Some((h, slot)) = holder else {
            return true;
        };
        if *h == EXTERNAL_SINK_HOLDER {
            return true;
        }
        let mut src_inner = src.to_vec();
        src_inner.push(Pat::Index);
        let alias_inner = alias.map(|(c, s)| {
            let mut p = s.to_vec();
            p.push(Pat::Index);
            (c, p)
        });
        let alias_inner_ref = alias_inner.as_ref().map(|(c, s)| (*c, s.as_slice()));
        if self.taken_place_overlaps(r, &src_inner, alias_inner_ref)
            || self.after(r, Probe::Changes(&src_inner, false, alias_inner_ref), rest, frames)
        {
            return true;
        }
        let mut h_inner = slot.clone();
        h_inner.push(Pat::Index);
        holder_names(*h, &h_inner, rest, frames, self.is_array).map_or(true, |names| {
            self.holder_reaches_external_sink(&names, rest, frames)
                || names.iter().any(|(n, s)| {
                    self.after(*n, Probe::Changes(s, true, None), rest, frames)
                        || self.holder_returns_or_globals(*n, rest, frames)
                })
        })
    }

    /// For `var a = buf` (`HirStmt::Let`) where the array element type holds
    /// nested lists/dicts/value-structs (`is_deep_array`), decide whether the
    /// `Let`'s existing 1-level `rt_array_copy` must be upgraded to a deep
    /// `copy_container_value_with_depth`. Flat lists (`[i64]`, `[text]`, etc.)
    /// and read-only / outer-only-mutated aliases stay on 1-level `rt_array_copy`.
    /// Registers a store site for local deep-array places so a prior shallow
    /// read-only alias (`var b = buf`) is visible to subsequent dead-source
    /// deep-array copies, field stores, or global assignments (`var a = buf;
    /// a[0].push(2)`, `h.rows = buf`, `g = buf`).
    fn plan_let_deep_array(&mut self, value: &HirExpr, local_index: usize, rest: &[HirStmt], frames: &[Frame<'_>]) {
        let root_key = value as *const HirExpr as usize;
        self.plan_let_deep_array_arm(value, root_key, local_index, rest, frames);
    }

    fn plan_let_deep_array_arm(
        &mut self,
        value: &HirExpr,
        root_key: usize,
        local_index: usize,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        match &value.kind {
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.plan_let_deep_array_arm(then_branch, root_key, local_index, rest, frames);
                if let Some(eb) = else_branch {
                    self.plan_let_deep_array_arm(eb, root_key, local_index, rest, frames);
                }
                return;
            }
            HirExprKind::LetIn { body, .. } => {
                self.plan_let_deep_array_arm(body, root_key, local_index, rest, frames);
                return;
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                if let Some(HirStmt::Expr(tail)) = stmts.last() {
                    self.plan_let_deep_array_arm(tail, root_key, local_index, rest, frames);
                }
                return;
            }
            HirExprKind::ContractOld(inner) => {
                self.plan_let_deep_array_arm(inner, root_key, local_index, rest, frames);
                return;
            }
            _ => {}
        }
        if let Some(r) = self.array_local(value).or_else(|| place_pats(value).map(|(r, _)| r)) {
            if r == local_index {
                return;
            }
            let (r, src_base) = self
                .resolve_place_origin(value)
                .unwrap_or_else(|| (r, place_pats(value).map(|(_, p)| p).unwrap_or_default()));
            if self.next_site(r) {
                return;
            }
            let holder_writes_or_escapes =
                holder_names(local_index, &[Pat::Index], rest, frames, self.is_array).map_or(true, |names| {
                    self.holder_reaches_external_sink(&names, rest, frames)
                        || names.iter().any(|(n, s)| {
                            self.after(*n, Probe::Changes(s, true, None), rest, frames)
                                || self.holder_returns_or_globals(*n, rest, frames)
                        })
                });
            let alias = self.alias_key(value);
            let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
            let mut src_inner = src_base.clone();
            src_inner.push(Pat::Index);
            let alias_inner = alias.as_ref().map(|(c, s)| {
                let mut p = s.clone();
                p.push(Pat::Index);
                (*c, p)
            });
            let alias_inner_ref = alias_inner.as_ref().map(|(c, s)| (*c, s.as_slice()));
            let source_inner_writes = self.taken_place_overlaps(r, &src_inner, alias_inner_ref)
                || self.after(r, Probe::Changes(&src_inner, false, alias_inner_ref), rest, frames);
            let earlier_or_looping_store = self.stores.get(&r).is_some_and(|sites| {
                sites.iter().any(|&s| s != self.cur && s < self.site_end[self.cur])
            });
            let source_live = self.read_after(
                r,
                &src_base,
                alias_ref,
                Some(&(local_index, vec![Pat::Index])),
                false,
                rest,
                frames,
            ) || earlier_or_looping_store;
            if source_inner_writes || (source_live && holder_writes_or_escapes) {
                self.out_deep.insert(root_key);
            }
        } else if let Some((gname, _)) = Self::global_place_pats(value) {
            if self.counting {
                return;
            }
            let holder_writes_or_escapes =
                holder_names(local_index, &[Pat::Index], rest, frames, self.is_array).map_or(true, |names| {
                    self.holder_reaches_external_sink(&names, rest, frames)
                        || names.iter().any(|(n, s)| {
                            self.after(*n, Probe::Changes(s, true, None), rest, frames)
                                || self.holder_returns_or_globals(*n, rest, frames)
                        })
                });
            if holder_writes_or_escapes || self.global_mutated_or_called_after(gname, rest, frames) {
                self.out_deep.insert(root_key);
            }
        }
    }

    /// Upgrade a field store `obj.xs = buf` from 1-level `rt_array_copy` to
    /// `copy_container_value_with_depth` when `buf` is a nested array whose
    /// source remains live, already has another shallow alias, or is mutated in place.
    fn plan_field_store_deep_array(&mut self, value: &HirExpr, r: usize, rest: &[HirStmt], frames: &[Frame<'_>]) {
        let (r, src_base) = self
            .resolve_place_origin(value)
            .unwrap_or_else(|| (r, place_pats(value).map(|(_, p)| p).unwrap_or_default()));
        if self.next_site(r) {
            return;
        }
        let alias = self.alias_key(value);
        let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        let earlier_or_looping_store = self.stores.get(&r).is_some_and(|sites| {
            sites.iter().any(|&s| s != self.cur && s < self.site_end[self.cur])
        });
        let live = self.taken_place_overlaps(r, &src_base, alias_ref)
            || alias_ref.is_some()
            || self.after(r, Probe::Changes(&src_base, false, alias_ref), rest, frames)
            || self.read_after(r, &src_base, alias_ref, None, false, rest, frames)
            || earlier_or_looping_store;
        if live {
            self.out_deep.insert(value as *const HirExpr as usize);
        }
    }

    /// Storing a local/place array into a module global (`g = a`, `g[i] = a`,
    /// `g.push(a)`): a module variable outlives the function and can be written
    /// anywhere, so copy unless `v` is a dead, uniquely owned local whose last
    /// use is this store.
    fn decide_for_global(
        &mut self,
        v: &HirExpr,
        r: usize,
        target_ty: TypeId,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        let (r, src) = self
            .resolve_place_origin(v)
            .unwrap_or_else(|| (r, place_pats(v).map(|(_, p)| p).unwrap_or_default()));
        let alias = self.alias_key(v);
        let alias = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        self.decide_for_global_with_src(v, r, &src, alias, target_ty, rest, frames);
    }

    #[allow(clippy::too_many_arguments)]
    fn decide_for_global_with_src(
        &mut self,
        v: &HirExpr,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        target_ty: TypeId,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if self.next_site(r) {
            return;
        }
        let copy = self.taken_place_overlaps(r, src, alias)
            || alias.is_some()
            || self.after(r, Probe::Changes(src, false, alias), rest, frames)
            || self.read_after(r, src, alias, None, false, rest, frames)
            || self.stores.get(&r).is_some_and(|sites| {
                sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
            });
        if copy {
            let key = v as *const HirExpr as usize;
            self.out.insert(key);
            if (self.is_deep_array)(v.ty) || (self.is_deep_array)(target_ty) {
                self.out_deep.insert(key);
            }
        }
    }

    fn decide_struct_for_global(
        &mut self,
        v: &HirExpr,
        r: usize,
        paths: &[Vec<usize>],
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        let base = place_pats(v).map(|(_, p)| p).unwrap_or_default();
        let alias = self.alias_key(v);
        self.decide_struct_parts_for_global(
            v,
            r,
            &base,
            alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
            paths,
            rest,
            frames,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn decide_struct_parts_for_global(
        &mut self,
        v: &HirExpr,
        r: usize,
        base: &[Pat],
        alias: Alias<'_>,
        paths: &[Vec<usize>],
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if self.next_site(r) {
            return;
        }
        let mut hit = Vec::new();
        for path in paths {
            let below =
                |p: &[Pat]| -> Vec<Pat> { p.iter().copied().chain(path.iter().map(|i| Pat::Field(*i))).collect() };
            let src = below(base);
            let path_alias = alias.map(|(c, s)| (c, below(s)));
            let alias_ref = path_alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
            let copy = self.taken_place_overlaps(r, &src, alias_ref)
                || alias_ref.is_some()
                || self.after(r, Probe::Changes(&src, false, alias_ref), rest, frames)
                || self.read_after(r, &src, alias_ref, None, false, rest, frames)
                || self.stores.get(&r).is_some_and(|sites| {
                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                });
            if copy {
                hit.push(path.clone());
            }
        }
        if !hit.is_empty() {
            self.add_out_struct(v, hit);
        }
    }

    fn holder_returns_or_globals(&self, h: usize, rest: &[HirStmt], frames: &[Frame<'_>]) -> bool {
        let lists = || {
            std::iter::once(rest).chain(
                frames
                    .iter()
                    .flat_map(|f| f.loop_body.into_iter().chain(std::iter::once(f.rest))),
            )
        };
        lists().any(|l| self.list_returns_or_globals(l, h))
    }

    fn list_returns_or_globals(&self, list: &[HirStmt], h: usize) -> bool {
        list.iter().enumerate().any(|(at, stmt)| {
            let carries = |v: &HirExpr| mentions(v, h) && !(self.no_buffer)(v.ty);
            let escapes = match stmt {
                HirStmt::Return(Some(v)) => carries(v),
                HirStmt::Expr(v) => {
                    (at + 1 == list.len() && carries(v)) || self.expr_restores_holder(v, h)
                }
                HirStmt::Assign { target, value } => {
                    ((Self::global_place_pats(target).is_some()
                        || matches!(target.kind, HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. }))
                        && carries(value))
                        || self.expr_restores_holder(value, h)
                }
                _ => stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| self.expr_restores_holder(e, h)),
            };
            escapes || child_stmt_lists(stmt).into_iter().any(|l| self.list_returns_or_globals(l, h))
        })
    }

    fn expr_restores_holder(&self, e: &HirExpr, h: usize) -> bool {
        let carries = |v: &HirExpr| mentions(v, h) && !(self.no_buffer)(v.ty);
        if let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        {
            let is_store_method = ((self.is_array)(receiver.ty)
                && matches!(method.as_str(), "push" | "append" | "insert" | "unshift"))
                || ((self.is_dict)(receiver.ty) && matches!(method.as_str(), "insert" | "set"));
            if is_store_method && args.iter().any(carries) {
                return true;
            }
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        children.into_iter().any(|c| self.expr_restores_holder(c, h))
    }

    fn global_mutated_or_called_after(&self, gname: &str, rest: &[HirStmt], frames: &[Frame<'_>]) -> bool {
        let lists = || {
            std::iter::once(rest).chain(
                frames
                    .iter()
                    .flat_map(|f| f.loop_body.into_iter().chain(std::iter::once(f.rest))),
            )
        };
        lists().any(|l| self.list_mutates_global_or_calls(l, gname))
    }

    fn list_mutates_global_or_calls(&self, list: &[HirStmt], gname: &str) -> bool {
        list.iter().any(|stmt| {
            let mutates = match stmt {
                HirStmt::Assign { target, .. } => {
                    Self::global_place_pats(target).is_some_and(|(g, steps)| g == gname && !steps.is_empty())
                }
                _ => false,
            };
            mutates
                || stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| self.expr_mutates_global_or_calls(e, gname))
                || child_stmt_lists(stmt)
                    .into_iter()
                    .any(|l| self.list_mutates_global_or_calls(l, gname))
        })
    }

    fn expr_mutates_global_or_calls(&self, e: &HirExpr, gname: &str) -> bool {
        match &e.kind {
            HirExprKind::Call { func, .. } if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) => true,
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                let mutates_g = Self::global_place_pats(receiver).is_some_and(|(g, _)| g == gname)
                    && (MUTATING_METHODS.contains(&method.as_str()) || !(self.builtin_receiver)(receiver.ty));
                mutates_g
                    || !(self.builtin_receiver)(receiver.ty)
                    || self.expr_mutates_global_or_calls(receiver, gname)
                    || args.iter().any(|a| self.expr_mutates_global_or_calls(a, gname))
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.list_mutates_global_or_calls(stmts, gname)
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .any(|c| self.expr_mutates_global_or_calls(c, gname))
            }
        }
    }

    fn resolve_place_origin(&self, e: &HirExpr) -> Option<(usize, Vec<Pat>)> {
        let (r, pats) = place_pats(e)?;
        if let Some((orig_r, mut orig_pats)) = self.alias_origins.get(&r).cloned() {
            orig_pats.extend(pats);
            Some((orig_r, orig_pats))
        } else {
            Some((r, pats))
        }
    }

    /// Number the store site of source `r`; true in the counting pass, which
    /// only records it.
    fn next_site(&mut self, r: usize) -> bool {
        self.cur = self.site;
        self.site += 1;
        if self.counting {
            self.stores.entry(r).or_default().push(self.cur);
            self.site_end.push(self.site);
        }
        self.counting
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
        let base = place_pats(v).map(|(_, p)| p).unwrap_or_default();
        let alias = self.alias_key(v);
        self.decide_struct_parts(
            v,
            r,
            &base,
            alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
            paths,
            holder,
            rest,
            frames,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn decide_struct_parts(
        &mut self,
        v: &HirExpr,
        r: usize,
        base: &[Pat],
        alias: Alias<'_>,
        paths: &[Vec<usize>],
        holder: Option<(usize, Vec<Pat>)>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        if self.next_site(r) {
            return;
        }
        let is_bare_non_mut_struct_param = r < self.param_count
            && !self.entry_copied_params.contains(&r)
            && !self.mut_params[r]
            && base.is_empty();
        let mut hit = Vec::new();
        for path in paths {
            let below =
                |p: &[Pat]| -> Vec<Pat> { p.iter().copied().chain(path.iter().map(|i| Pat::Field(*i))).collect() };
            let src = below(base);
            let alias = alias.map(|(c, s)| (c, below(s)));
            let holder = holder.as_ref().map(|(h, slot)| {
                if slot.last() == Some(&Pat::Any) {
                    (*h, slot.clone())
                } else {
                    (*h, below(slot))
                }
            });
            if self.needs_copy(
                r,
                &src,
                alias.as_ref().map(|(c, s)| (*c, s.as_slice())),
                holder.as_ref(),
                true,
                is_bare_non_mut_struct_param,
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
    /// `holder`'s slot needs a private buffer. `past_exits`: see `read_after`.
    #[allow(clippy::too_many_arguments)]
    fn needs_copy(
        &self,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        holder: Option<&(usize, Vec<Pat>)>,
        escape: bool,
        is_bare_non_mut_struct_param: bool,
        past_exits: bool,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        // The cheap liveness test runs before the holder-name fixpoint.
        self.taken_place_overlaps(r, src, alias)
            || self.after(r, Probe::Changes(src, false, alias), rest, frames)
            || (self.read_after(r, src, alias, holder, past_exits, rest, frames)
                // `val p = P(arr: a); b = a; b[0] = 9`: another container
                // already holds the buffer the new holder writes.
                || self.stores.get(&r).is_some_and(|sites| {
                    sites.iter().any(|s| *s != self.cur && *s < self.site_end[self.cur])
                }))
                && holder.is_some_and(|(h, slot)| {
                    if *h == EXTERNAL_SINK_HOLDER {
                        return !is_bare_non_mut_struct_param;
                    }
                    // The holder, or a name it is later bound to (`rows2 = rows`,
                    // `var al = st`: a shallow copy shares what it holds), is
                    // written below the slot or stored into an external sink.
                    *h != r
                        && holder_names(*h, slot, rest, frames, self.is_array).map_or(true, |names| {
                            names
                                .iter()
                                .any(|(n, s)| self.after(*n, Probe::Changes(s, true, None), rest, frames))
                                || (!is_bare_non_mut_struct_param
                                    && self.holder_reaches_external_sink(&names, rest, frames))
                                || escape && self.holder_escapes_after(&names, rest, frames)
                        })
                })
    }

    fn is_external_sink_target(&self, target: &HirExpr) -> bool {
        if let HirExprKind::Array(elems) | HirExprKind::Tuple(elems) = &target.kind {
            return elems.iter().any(|e| self.is_external_sink_target(e));
        }
        if Self::global_place_pats(target).is_some() {
            return true;
        }
        let Some((chain, _)) = place_chain(target) else {
            return !matches!(target.kind, HirExprKind::Local(_));
        };
        let HirExprKind::Local(t) = chain[0].kind else {
            return true;
        };
        let param = t < self.param_count && !self.entry_copied_params.contains(&t);
        if matches!(target.kind, HirExprKind::Local(_)) {
            return param && self.mut_params[t];
        }
        if param && self.mut_params[t] {
            return true;
        }
        let prefix_nodes = &chain[..chain.len().saturating_sub(1)];
        if param
            && prefix_nodes
                .iter()
                .any(|n| (self.is_ref)(n.ty) || (self.is_array)(n.ty) || (self.is_dict)(n.ty))
        {
            return true;
        }
        !param
            && !self.unaliased_class_roots.contains(&t)
            && prefix_nodes.iter().any(|n| (self.is_ref)(n.ty))
    }

    fn is_external_sink_collection_receiver(&self, receiver: &HirExpr) -> bool {
        if Self::global_place_pats(receiver).is_some() {
            return true;
        }
        let Some((chain, _)) = place_chain(receiver) else {
            return true;
        };
        let HirExprKind::Local(t) = chain[0].kind else {
            return true;
        };
        let param = t < self.param_count && !self.entry_copied_params.contains(&t);
        if param {
            return true;
        }
        !self.unaliased_class_roots.contains(&t) && chain.iter().any(|n| (self.is_ref)(n.ty))
    }

    fn holder_reaches_external_sink(
        &self,
        names: &[(usize, Vec<Pat>)],
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        let mut seen = HashMap::new();
        self.list_reaches_external_sink(names, rest, 0, &mut seen)
            || frames.iter().any(|f| {
                f.loop_cond
                    .is_some_and(|c| self.expr_reaches_external_sink(names, c, 0, &mut seen))
                    || f.loop_body
                        .is_some_and(|b| self.list_reaches_external_sink(names, b, 0, &mut seen))
                    || self.list_reaches_external_sink(names, f.rest, 0, &mut seen)
            })
    }

    fn list_reaches_external_sink(
        &self,
        names: &[(usize, Vec<Pat>)],
        list: &[HirStmt],
        depth: usize,
        seen: &mut HashMap<(usize, usize), usize>,
    ) -> bool {
        let carries = |e: &HirExpr| {
            (!(self.no_buffer)(e.ty) || e.ty == TypeId::ANY) && names.iter().any(|(n, _)| mentions(e, *n))
        };
        list.iter().any(|stmt| {
            let direct_assign = matches!(
                stmt,
                HirStmt::Assign { target, value }
                    if self.is_external_sink_target(target) && carries(value)
            );
            direct_assign
                || stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| self.expr_reaches_external_sink(names, e, depth, seen))
                || child_stmt_lists(stmt)
                    .into_iter()
                    .any(|l| self.list_reaches_external_sink(names, l, depth, seen))
        })
    }

    fn expr_reaches_external_sink(
        &self,
        names: &[(usize, Vec<Pat>)],
        e: &HirExpr,
        depth: usize,
        seen: &mut HashMap<(usize, usize), usize>,
    ) -> bool {
        let carries = |arg: &HirExpr| {
            (!(self.no_buffer)(arg.ty) || arg.ty == TypeId::ANY) && names.iter().any(|(n, _)| mentions(arg, *n))
        };
        match &e.kind {
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if is_pointer_identity_callee(method) {
                    return false;
                }
                let is_mut_coll = ((self.is_array)(receiver.ty)
                    && matches!(
                        method.as_str(),
                        "push" | "append" | "insert" | "unshift" | "extend" | "push_all"
                    ))
                    || ((self.is_dict)(receiver.ty) && matches!(method.as_str(), "insert" | "set"));
                if is_mut_coll && self.is_external_sink_collection_receiver(receiver) && args.iter().any(carries) {
                    return true;
                }
                if depth < 6 {
                    for (pos, a) in args.iter().enumerate() {
                        if carries(a) {
                            if let Some(Some((body, idx))) = (self.method_param)(receiver.ty, method, pos) {
                                if self.body_param_reaches_external_sink(body, idx, depth + 1, seen) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) => {
                if let HirExprKind::Global(callee) = &func.kind {
                    if is_pointer_identity_callee(callee) || is_pointer_identity_carrier_ctor(callee) {
                        return false;
                    }
                    if depth < 6 {
                        for (pos, a) in args.iter().enumerate() {
                            if carries(a) && self.callee_param_reaches_external_sink(callee, pos, depth + 1, seen) {
                                return true;
                            }
                        }
                    }
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                if self.list_reaches_external_sink(names, stmts, depth, seen) {
                    return true;
                }
            }
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        children
            .into_iter()
            .any(|c| self.expr_reaches_external_sink(names, c, depth, seen))
    }

    fn callee_param_reaches_external_sink(
        &self,
        callee: &str,
        pos: usize,
        depth: usize,
        seen: &mut HashMap<(usize, usize), usize>,
    ) -> bool {
        if depth >= 6 || is_pointer_identity_callee(callee) {
            return false;
        }
        let Some((body, idx)) = (self.callee_param)(callee, pos) else {
            return false;
        };
        self.body_param_reaches_external_sink(body, idx, depth, seen)
    }

    fn body_param_reaches_external_sink(
        &self,
        body: &[HirStmt],
        idx: usize,
        depth: usize,
        seen: &mut HashMap<(usize, usize), usize>,
    ) -> bool {
        if depth >= 6 {
            return false;
        }
        let key = (body.as_ptr() as usize, idx);
        if let Some(&cached) = self.external_sink_cache.borrow().get(&key) {
            if !cached || depth == 0 {
                return cached;
            }
        }
        if seen.get(&key).is_some_and(|&best| best <= depth) {
            return false;
        }
        seen.insert(key, depth);
        let hit = match holder_names(idx, &[], body, &[], self.is_array) {
            Some(names) => self.list_reaches_external_sink(&names, body, depth, seen),
            None => false,
        };
        if depth == 0 {
            self.external_sink_cache.borrow_mut().insert(key, hit);
        }
        hit
    }

    fn add_out_struct(&mut self, v: &HirExpr, paths: Vec<Vec<usize>>) {
        let entry = self.out_struct.entry(v as *const HirExpr as usize).or_default();
        for path in paths {
            if !entry.contains(&path) {
                entry.push(path);
            }
        }
    }

    /// The stored place `src` of local `r` (alias key `alias`) passed at an
    /// escaping by-value value-struct parameter position needs private array
    /// buffers when the caller can still observe `src` afterwards, already
    /// holds another store of `r`, or passes the same place twice to the same call.
    #[allow(clippy::too_many_arguments)]
    fn decide_struct_escape_arg(
        &mut self,
        v: &HirExpr,
        r: usize,
        paths: &[Vec<usize>],
        force_copy: bool,
        reuse_site: Option<usize>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) {
        let cur_site = if let Some(s) = reuse_site {
            if self.counting {
                return;
            }
            s
        } else {
            if self.next_site(r) {
                return;
            }
            self.cur
        };
        if force_copy {
            self.add_out_struct(v, paths.to_vec());
            return;
        }
        let base = place_pats(v).map(|(_, p)| p).unwrap_or_default();
        let alias = self.alias_key(v);
        let mut hit = Vec::new();
        for path in paths {
            let src: Vec<Pat> = base.iter().copied().chain(path.iter().map(|i| Pat::Field(*i))).collect();
            let path_alias = alias.as_ref().map(|(c, s)| {
                let mut ap = s.clone();
                ap.extend(path.iter().map(|i| Pat::Field(*i)));
                (*c, ap)
            });
            let alias_ref = path_alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
            let copy = self.taken_place_overlaps(r, &src, alias_ref)
                || self.after(r, Probe::Changes(&src, false, alias_ref), rest, frames)
                || self.reads_struct_field_after(r, &src, alias_ref, rest, frames)
                || self.stores.get(&r).is_some_and(|sites| {
                    sites.iter().any(|s| *s != cur_site && *s < self.site_end[cur_site])
                });
            if copy {
                hit.push(path.clone());
            }
        }
        if !hit.is_empty() {
            self.add_out_struct(v, hit);
        }
    }

    /// True if array field `src` below `r` can still be read in the caller
    /// after an escaping value-struct argument call. Reads strictly of disjoint
    /// scalar/other fields (`loaded.pos`, `loaded.cur_text`) or calls whose
    /// parameter only accesses disjoint fields (`current_core_lexer_save(loaded)`)
    /// do not read `src`, keeping `lex_next` and `lex_next_in_place` zero-copy.
    fn reads_struct_field_after(
        &self,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        if alias.is_some() {
            return true;
        }
        let mut_param = r < self.param_count && self.mut_params[r];
        if r >= self.param_count || mut_param {
            for stmt in rest {
                if let HirStmt::Assign { target, value } = stmt {
                    if place_pats(target).is_some_and(|(t, w)| {
                        t == r && src.starts_with(&w) && w.iter().all(|s| matches!(s, Pat::Field(_)))
                    }) {
                        if self.expr_reads_struct_field(value, r, src) {
                            break;
                        }
                        return false;
                    }
                }
                if stmt_may_exit(stmt, false) {
                    continue;
                }
                if self.stmt_reads_struct_field(stmt, r, src) || stmt_defers(stmt) {
                    break;
                }
            }
            if mut_param {
                return true;
            }
        }
        // Scan rest (checking for whole overwrite of `r` in rest) then enclosing frames.
        let overwritten_in_rest = self.list_overwrites_before_struct_read(rest, r, src);
        if overwritten_in_rest == Some(false) {
            return false;
        }
        if overwritten_in_rest == Some(true) {
            return true;
        }
        for f in frames.iter().rev() {
            if let Some(body) = f.loop_body {
                if f.loop_cond.is_some_and(|c| self.expr_reads_struct_field(c, r, src))
                    || self.scan_list_reads_struct_field(body, r, src)
                {
                    return true;
                }
            }
            match self.list_overwrites_before_struct_read(f.rest, r, src) {
                Some(true) => return true,
                Some(false) => return false,
                None => {}
            }
        }
        false
    }

    fn scan_list_reads_struct_field(&self, list: &[HirStmt], r: usize, src: &[Pat]) -> bool {
        self.list_overwrites_before_struct_read(list, r, src) == Some(true)
    }

    /// Returns `Some(true)` if a statement in `list` reads `src` before `r` is
    /// independently rebound or exits, `Some(false)` if `r` (or prefix) is cleanly
    /// overwritten first, or `None` if neither occurs before exit/end.
    fn list_overwrites_before_struct_read(&self, list: &[HirStmt], r: usize, src: &[Pat]) -> Option<bool> {
        for stmt in list {
            if self.stmt_reads_struct_field(stmt, r, src) {
                return Some(true);
            }
            if stmt_may_exit(stmt, false) || stmt_defers(stmt) {
                return None;
            }
            let rebinds = match stmt {
                HirStmt::Let { local_index, .. } => *local_index == r,
                HirStmt::Assign { target, .. } => place_pats(target).is_some_and(|(t, w)| {
                    t == r && src.starts_with(&w) && w.iter().all(|s| matches!(s, Pat::Field(_)))
                }),
                _ => false,
            };
            if rebinds {
                return Some(false);
            }
        }
        None
    }

    fn stmt_reads_struct_field(&self, stmt: &HirStmt, r: usize, src: &[Pat]) -> bool {
        match stmt {
            HirStmt::Assign { target, value } => {
                let target_reads = match &target.kind {
                    HirExprKind::Local(_) => false,
                    _ => self.place_indices_read_struct_field(target, r, src),
                };
                target_reads || self.expr_reads_struct_field(value, r, src)
            }
            _ => {
                stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| self.expr_reads_struct_field(e, r, src))
                    || child_stmt_lists(stmt)
                        .into_iter()
                        .any(|l| l.iter().any(|s| self.stmt_reads_struct_field(s, r, src)))
            }
        }
    }

    fn place_indices_read_struct_field(&self, e: &HirExpr, r: usize, src: &[Pat]) -> bool {
        let mut cur = e;
        loop {
            match &cur.kind {
                HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                HirExprKind::Index { receiver, index } => {
                    if self.expr_reads_struct_field(index, r, src) {
                        return true;
                    }
                    cur = receiver;
                }
                HirExprKind::Local(_) => return false,
                _ => return self.expr_reads_struct_field(cur, r, src),
            }
        }
    }

    fn expr_reads_struct_field(&self, e: &HirExpr, r: usize, src: &[Pat]) -> bool {
        match &e.kind {
            HirExprKind::Local(x) => *x == r,
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } if root_local(e) == Some(r) => {
                let path = place_pats(e).map(|(_, p)| p).unwrap_or_default();
                if pats_prefix(&path, src) || pats_prefix(src, &path) {
                    return true;
                }
                self.place_indices_read_struct_field(e, r, src)
            }
            HirExprKind::Call { func, args } => {
                if let HirExprKind::Global(callee) = &func.kind {
                    let disjoint_ok = |pos: usize, a: &HirExpr| -> bool {
                        if let HirExprKind::Local(x) = a.kind {
                            if x == r {
                                if let Some((body, idx)) = (self.callee_param_info)(callee, pos) {
                                    return !self
                                        .param_struct_escapes
                                        .get(callee.as_str())
                                        .and_then(|v| v.get(idx))
                                        .copied()
                                        .unwrap_or(false)
                                        && self.callee_param_disjoint_from_field(body, idx, src, 0);
                                }
                            }
                        }
                        false
                    };
                    return self.expr_reads_struct_field(func, r, src)
                        || args
                            .iter()
                            .enumerate()
                            .any(|(pos, a)| !disjoint_ok(pos, a) && self.expr_reads_struct_field(a, r, src));
                }
                self.expr_reads_struct_field(func, r, src)
                    || args.iter().any(|a| self.expr_reads_struct_field(a, r, src))
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let recv_disjoint = if let HirExprKind::Local(x) = receiver.kind {
                    if x == r && !(self.method_self_mut)(receiver.ty, method) {
                        if let Some((body, me)) = (self.method_self)(receiver.ty, method) {
                            self.callee_param_disjoint_from_field(body, me, src, 0)
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                } else {
                    false
                };
                (!recv_disjoint && self.expr_reads_struct_field(receiver, r, src))
                    || args.iter().any(|a| self.expr_reads_struct_field(a, r, src))
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(|s| self.stmt_reads_struct_field(s, r, src))
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .any(|c| self.expr_reads_struct_field(c, r, src))
            }
        }
    }

    /// True when every mention of `local_idx` in `body` ONLY reads field paths
    /// strictly disjoint from `src` (and does not mutate or escape `local_idx`).
    fn callee_param_disjoint_from_field(
        &self,
        body: &[HirStmt],
        local_idx: usize,
        src: &[Pat],
        depth: usize,
    ) -> bool {
        if depth >= 8 {
            return false;
        }
        let key = (body.as_ptr() as usize, local_idx, src.to_vec());
        if let Some(cached) = self.disjoint_cache.borrow().get(&key) {
            return *cached;
        }
        // Conservative on recursive cycles.
        self.disjoint_cache.borrow_mut().insert(key.clone(), false);
        let ok = !body.iter().any(|s| self.callee_stmt_touches_field(s, local_idx, src, depth));
        self.disjoint_cache.borrow_mut().insert(key, ok);
        ok
    }

    fn callee_stmt_touches_field(&self, stmt: &HirStmt, r: usize, src: &[Pat], depth: usize) -> bool {
        match stmt {
            HirStmt::Let { local_index, .. } if *local_index == r => true,
            HirStmt::Assign { target, .. } if root_local(target) == Some(r) => true,
            _ => {
                stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| self.callee_expr_touches_field(e, r, src, depth))
                    || child_stmt_lists(stmt)
                        .into_iter()
                        .any(|l| l.iter().any(|s| self.callee_stmt_touches_field(s, r, src, depth)))
            }
        }
    }

    fn callee_expr_touches_field(&self, e: &HirExpr, r: usize, src: &[Pat], depth: usize) -> bool {
        match &e.kind {
            HirExprKind::Local(x) => *x == r,
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => mentions(e, r),
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } if root_local(e) == Some(r) => {
                let path = place_pats(e).map(|(_, p)| p).unwrap_or_default();
                if pats_prefix(&path, src) || pats_prefix(src, &path) {
                    return true;
                }
                let mut cur = e;
                loop {
                    match &cur.kind {
                        HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                        HirExprKind::Index { receiver, index } => {
                            if self.callee_expr_touches_field(index, r, src, depth) {
                                return true;
                            }
                            cur = receiver;
                        }
                        _ => return false,
                    }
                }
            }
            HirExprKind::Call { func, args } => {
                if let HirExprKind::Global(callee) = &func.kind {
                    return self.callee_expr_touches_field(func, r, src, depth)
                        || args.iter().enumerate().any(|(pos, a)| {
                            if let HirExprKind::Local(x) = a.kind {
                                if x == r {
                                    if let Some((body, idx)) = (self.callee_param_info)(callee, pos) {
                                        let escapes = self
                                            .param_struct_escapes
                                            .get(callee.as_str())
                                            .and_then(|v| v.get(idx))
                                            .copied()
                                            .unwrap_or(false);
                                        if !escapes && self.callee_param_disjoint_from_field(body, idx, src, depth + 1) {
                                            return false;
                                        }
                                    }
                                    return true;
                                }
                            }
                            self.callee_expr_touches_field(a, r, src, depth)
                        });
                }
                self.callee_expr_touches_field(func, r, src, depth)
                    || args.iter().any(|a| self.callee_expr_touches_field(a, r, src, depth))
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let recv_disjoint = if let HirExprKind::Local(x) = receiver.kind {
                    if x == r && !(self.method_self_mut)(receiver.ty, method) {
                        if let Some((body, me)) = (self.method_self)(receiver.ty, method) {
                            self.callee_param_disjoint_from_field(body, me, src, depth + 1)
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                } else {
                    false
                };
                (!recv_disjoint && self.callee_expr_touches_field(receiver, r, src, depth))
                    || args.iter().any(|a| self.callee_expr_touches_field(a, r, src, depth))
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(|s| self.callee_stmt_touches_field(s, r, src, depth))
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .any(|c| self.callee_expr_touches_field(c, r, src, depth))
            }
        }
    }

    /// The stored place `src` of `r` can still be read after the store: `r`
    /// is mentioned later (`after`), unless the place is first overwritten as
    /// a whole. `var nx = pack(acc.items, i); nx.items.push(i); acc = nx` in a
    /// loop mentions `acc` again only through the next iteration, by which
    /// time `acc` holds `nx`: the old buffer has one holder, and a copy per
    /// iteration that is never freed made the loop quadratic (16000 calls
    /// 8 ms / 49 MB -> 1.5 s / 2 GB,
    /// doc/08_tracking/bug/db/stored_array_copy_arg_passed_twice_to_storing_callee_2026-12-15.sdn).
    /// The overwrite is an assignment, later in the same list, to `r` or to a
    /// field path of `r` leading to the place, of a value that does not read
    /// the place; no statement before it reads the place (`reads_place`: `r`
    /// as a whole, or a place of `r` at, above or below it; `acc.n` beside
    /// `acc.items` is no read), leaves the list or defers code. A class object
    /// on the place (`alias`) can be read through another name, so it keeps
    /// the plain rule.
    /// A parameter is read by the caller after the call whatever this body
    /// mentions. Only a `mut` parameter (or a `me` method's `self`) overwritten
    /// that way is not: the caller gets the overwritten value back (`me
    /// step(x)`: `var st = pack(self.items, x)` .. `self.items = st.items`).
    /// `past_exits`: a statement that may exit before the overwrite (`if c:
    /// break`, `if c: return acc.items.len()`) is skipped, reads included.
    /// Set only for stores base never copied (a call result holder, a whole
    /// value-struct local): a copy there on an exit shape ran once per
    /// iteration and made the loop quadratic (16k: 0.05 s / 48 MB -> 1.62 s /
    /// 2.0 GB). The old buffer read on the exit path then shares the holder's
    /// writes, as on base:
    /// doc/08_tracking/bug/db/stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17.sdn.
    #[allow(clippy::too_many_arguments)]
    fn read_after(
        &self,
        r: usize,
        src: &[Pat],
        alias: Alias<'_>,
        holder: Option<&(usize, Vec<Pat>)>,
        past_exits: bool,
        rest: &[HirStmt],
        frames: &[Frame<'_>],
    ) -> bool {
        let param = r < self.param_count && !self.entry_copied_params.contains(&r);
        if alias.is_none() && (!param || self.mut_params[r]) {
            let hoisted = self.hoisted_by_stmt.get(&self.cur_stmt_addr);
            let h_names = holder.and_then(|(h, slot)| holder_names(*h, slot, rest, frames, self.is_array));
            let mut holder_changed = h_names.is_none();
            for stmt in rest {
                if let HirStmt::Assign { target, value } = stmt {
                    if place_pats(target).is_some_and(|(t, w)| {
                        t == r && src.starts_with(&w) && w.iter().all(|s| matches!(s, Pat::Field(_)))
                    }) {
                        if reads_place(value, r, src) {
                            break;
                        }
                        return false;
                    }
                }
                if !holder_changed {
                    if let Some(names) = &h_names {
                        if names
                            .iter()
                            .any(|(n, s)| self.scan_list(std::slice::from_ref(stmt), *n, Probe::Changes(s, true, None)))
                        {
                            holder_changed = true;
                        }
                    }
                }
                let exits = stmt_may_exit(stmt, false);
                if exits {
                    let stmt_addr = stmt as *const HirStmt as usize;
                    if hoisted.is_some_and(|hs| hs.contains(&stmt_addr)) {
                        continue;
                    }
                    // An exit BEFORE the first write to the new holder cannot
                    // observe any mutation of the shared buffer — provided the
                    // new holder itself dies on that exit and cannot mutate
                    // the shared buffer afterwards (Fable #8).
                    if past_exits
                        && !holder_changed
                        && !stmt_reads_place(stmt, r, src)
                        && !stmt_defers(stmt)
                        && self.exit_leaves_holders_dead(stmt, h_names.as_deref(), frames)
                    {
                        continue;
                    }
                    if past_exits && self.exit_leaves_source_dead(stmt, r, src, param, frames) {
                        continue;
                    }
                    break;
                }
                if stmt_reads_place(stmt, r, src) || stmt_defers(stmt) {
                    break;
                }
            }
        }
        param || self.captured_locals.contains(&r) || self.after(r, Probe::Mentions, rest, frames)
    }

    /// True when every exit in `stmt` leaves `(r, src)` provably dead and
    /// `stmt` itself never reads `(r, src)` or defers code (Fable decision
    /// 2026-12-23 #8: exits after which the old holder is dead keep the path
    /// without a copy; exits after which the old holder can still be read must
    /// copy).
    fn exit_leaves_source_dead(
        &self,
        stmt: &HirStmt,
        r: usize,
        src: &[Pat],
        param: bool,
        frames: &[Frame<'_>],
    ) -> bool {
        if stmt_reads_place(stmt, r, src) || stmt_defers(stmt) || self.captured_locals.contains(&r) {
            return false;
        }
        let mut has_return = false;
        let mut has_break = false;
        let mut has_continue = false;
        stmt_exit_kinds(stmt, false, &mut has_return, &mut has_break, &mut has_continue);
        if has_continue {
            return false;
        }
        if has_return || has_break {
            if param {
                return false;
            }
            if frames
                .iter()
                .any(|f| f.is_defer && self.scan_list(f.rest, r, Probe::Mentions))
            {
                return false;
            }
        }
        if has_break {
            let Some(loop_idx) = frames.iter().rposition(|f| f.loop_body.is_some()) else {
                return false;
            };
            if self.after(r, Probe::Mentions, frames[loop_idx].rest, &frames[..loop_idx]) {
                return false;
            }
        }
        true
    }

    /// True when every holder local in `h_names` dies on every exit reachable
    /// inside `stmt` (not mentioned in `stmt` itself, not read by an active
    /// `defer`, and not live past `return`, `break`, or `continue`).
    fn exit_leaves_holders_dead(
        &self,
        stmt: &HirStmt,
        h_names: Option<&[(usize, Vec<Pat>)]>,
        frames: &[Frame<'_>],
    ) -> bool {
        let Some(names) = h_names else {
            return false;
        };
        let mut has_return = false;
        let mut has_break = false;
        let mut has_continue = false;
        stmt_exit_kinds(stmt, false, &mut has_return, &mut has_break, &mut has_continue);
        for (hn, slot) in names {
            let hn = *hn;
            if self.captured_locals.contains(&hn)
                || stmt_return_mentions_local(stmt, hn)
                || !self.stmt_only_reads_holder_scalars(stmt, hn, slot)
            {
                return false;
            }
            if frames
                .iter()
                .any(|f| f.is_defer && self.scan_list(f.rest, hn, Probe::Mentions))
            {
                return false;
            }
            if has_return && hn < self.param_count {
                return false;
            }
            if has_break {
                let Some(loop_idx) = frames.iter().rposition(|f| f.loop_body.is_some()) else {
                    return false;
                };
                if self.after(hn, Probe::Mentions, frames[loop_idx].rest, &frames[..loop_idx]) {
                    return false;
                }
            }
            if has_continue {
                let Some(loop_idx) = frames.iter().rposition(|f| f.loop_body.is_some()) else {
                    return false;
                };
                let Some(loop_body) = frames[loop_idx].loop_body else {
                    return false;
                };
                if !stmt_list_declares_local(loop_body, hn) {
                    return false;
                }
            }
        }
        true
    }

    /// Strict whitelist: true only when every mention of holder `h` inside
    /// `stmt` is a non-escaping primitive-scalar read off a direct place of `h`
    /// (`h.field`, `h.arr[i]`, or 0-arg scalar method like `b.done()` /
    /// `nx.items.len()` whose receiver was already vetted by `Probe::Changes`).
    /// Rejects all `Let`/`Assign`/`For`/`While`/`Defer`/`Call`/`LetIn`/
    /// `StructInit`/`Array`/`Tuple`/`Dict`/`Lambda`/`Ref`/`PointerNew`/etc.
    /// mentioning `h`.
    fn stmt_only_reads_holder_scalars(&self, stmt: &HirStmt, h: usize, slot: &[Pat]) -> bool {
        if !stmt_mentions(stmt, h) {
            return true;
        }
        match stmt {
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                self.expr_only_reads_holder_scalars(condition, h, slot)
                    && then_block
                        .iter()
                        .all(|s| self.stmt_only_reads_holder_scalars(s, h, slot))
                    && else_block
                        .as_deref()
                        .map_or(true, |eb| eb.iter().all(|s| self.stmt_only_reads_holder_scalars(s, h, slot)))
            }
            HirStmt::Expr(e) => self.expr_only_reads_holder_scalars(e, h, slot),
            HirStmt::Return(None) | HirStmt::Break | HirStmt::Continue => true,
            _ => false,
        }
    }

    fn place_rooted_at_holder_only_reads_scalars(&self, e: &HirExpr, h: usize, slot: &[Pat]) -> bool {
        match &e.kind {
            HirExprKind::Local(r) => *r == h,
            HirExprKind::FieldAccess { receiver, .. } => {
                self.place_rooted_at_holder_only_reads_scalars(receiver, h, slot)
            }
            HirExprKind::Index { receiver, index } => {
                self.place_rooted_at_holder_only_reads_scalars(receiver, h, slot)
                    && self.expr_only_reads_holder_scalars(index, h, slot)
            }
            _ => false,
        }
    }

    fn expr_only_reads_holder_scalars(&self, e: &HirExpr, h: usize, slot: &[Pat]) -> bool {
        if !mentions(e, h) {
            return true;
        }
        let is_scalar = (self.no_buffer)(e.ty) && e.ty != TypeId::ANY;
        match &e.kind {
            HirExprKind::FieldAccess { receiver, .. } => {
                is_scalar && self.place_rooted_at_holder_only_reads_scalars(receiver, h, slot)
            }
            HirExprKind::Index { receiver, index } => {
                is_scalar
                    && self.place_rooted_at_holder_only_reads_scalars(receiver, h, slot)
                    && self.expr_only_reads_holder_scalars(index, h, slot)
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if !is_scalar
                    || !args.is_empty()
                    || !self.place_rooted_at_holder_only_reads_scalars(receiver, h, slot)
                {
                    return false;
                }
                if (self.builtin_receiver)(receiver.ty) {
                    (self.ufcs_receiver)(receiver.ty, method).is_none()
                        && matches!(method.as_str(), "len" | "is_empty")
                } else {
                    let watch_sub = place_pats(receiver)
                        .and_then(|(_, rp)| (slot.len() >= rp.len() && pats_prefix(&rp, slot)).then(|| &slot[rp.len()..]));
                    !(self.method_self_mut)(receiver.ty, method)
                        && !self.owner_method_may_write(receiver.ty, method, watch_sub, None)
                }
            }
            HirExprKind::Binary { left, right, .. } => {
                self.expr_only_reads_holder_scalars(left, h, slot)
                    && self.expr_only_reads_holder_scalars(right, h, slot)
            }
            HirExprKind::Unary { operand, .. } | HirExprKind::Cast { expr: operand, .. } => {
                self.expr_only_reads_holder_scalars(operand, h, slot)
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.expr_only_reads_holder_scalars(condition, h, slot)
                    && self.expr_only_reads_holder_scalars(then_branch, h, slot)
                    && else_branch
                        .as_deref()
                        .map_or(true, |eb| self.expr_only_reads_holder_scalars(eb, h, slot))
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().all(|s| self.stmt_only_reads_holder_scalars(s, h, slot))
            }
            _ => false,
        }
    }

    /// Record the exempted take `b = P` (`put_back`).
    fn take(&mut self, b: usize, place: &HirExpr) {
        let start = self.exempt.len();
        if self.counting {
            if let (Some((chain, pats)), Some(r)) = (place_chain(place), root_local(place)) {
                self.exempt.push((Some(r), chain[0].ty, pats.clone(), usize::MAX));
                for i in 1..chain.len() - 1 {
                    if (self.is_ref)(chain[i].ty) {
                        self.exempt.push((None, chain[i].ty, pats[i..].to_vec(), usize::MAX));
                    }
                }
            }
        }
        let end = self.exempt.len();
        self.takes.insert(b, (place.clone(), start, end));
    }

    /// The stored place `src` of `r` (alias key `alias`) overlaps a place an
    /// exempted take writes in place before its window closes (or anywhere in
    /// the enclosing loop containing the take).
    fn taken_place_overlaps(&self, r: usize, src: &[Pat], alias: Alias<'_>) -> bool {
        let overlap = |a: &[Pat], b: &[Pat]| pats_prefix(a, b) || pats_prefix(b, a);
        self.exempt.iter().any(|(er, ety, ep, end_step)| {
            self.cur_step < *end_step
                && ((*er == Some(r) && overlap(ep, src))
                    || alias.is_some_and(|(c, s)| c == *ety && overlap(ep, s)))
        })
    }

    /// The callee keeps its parameter without writing it in place. A callee
    /// that writes it shares the caller's array, as the tree-walk interpreter
    /// does (`fn set_at(data, i, v): data[i] = v` is seen by the caller).
    /// A callee that only reads scalar elements and the length of the
    /// parameter cannot keep it, so the argument is no store: copying it there
    /// leaked one whole buffer per call (`_tldrp_slice_bytes(bytes, ..)` in a
    /// loop, 0.7 -> 7.1 GB; release_stage2_parse_rss_jump_7gb_2026-12-14).
    /// `no_other_arg_writes`: every other non-scalar argument of this call is
    /// also provably scalar-read-only in `callee`, so nothing can mutate or
    /// retain the buffer through an alias while the callee reads it.
    fn callee_keeps_param(&self, callee: &str, pos: usize, no_other_arg_writes: bool) -> bool {
        (self.callee_param)(callee, pos).is_some_and(|(body, idx)| {
            !self.param_written(body, idx) && !(no_other_arg_writes && self.param_only_scalar_reads(body, idx))
        })
    }

    fn callee_other_args_scalar_read_only(&self, callee: &str, args: &[HirExpr], pos: usize) -> bool {
        if args.iter().filter(|a| !is_scalar(a.ty)).count() <= 1 {
            return true;
        }
        if (self.foreign_callee)(callee) {
            return args.iter().enumerate().all(|(j, other)| {
                j == pos || is_scalar(other.ty) || (self.foreign_param_readonly)(callee, j)
            });
        }
        args.iter().enumerate().all(|(j, other)| {
            j == pos
                || is_scalar(other.ty)
                || (!(self.mut_param)(callee, j)
                    && (self.callee_param)(callee, j).is_some_and(|(bj, idx_j)| {
                        !self.param_written(bj, idx_j) && self.param_only_scalar_reads(bj, idx_j)
                    }))
        })
    }

    /// The parameter may reach the callee's result: false only when its
    /// single in-module body uses it for scalar/no-buffer reads (`xs[i]`,
    /// `xs.len()`, `d.contains_key(k)`, `d.get(k)`), as the iterable of a
    /// `for` loop, or passes it to non-mutating non-retaining callees, none of
    /// which can hand its buffer to the result. No single body counts as
    /// reaching.
    fn param_may_reach_result(&self, callee: &str, pos: usize) -> bool {
        (self.callee_param)(callee, pos)
            .map_or(true, |(body, idx)| !self.body_param_not_retained(body, idx, 0, true))
    }

    fn param_only_scalar_reads(&self, body: &[HirStmt], r: usize) -> bool {
        self.body_param_not_retained(body, r, 0, false)
    }

    fn body_param_not_retained(&self, body: &[HirStmt], idx: usize, depth: usize, allow_for_callee: bool) -> bool {
        if depth >= 8 {
            return false;
        }
        let key = (body.as_ptr() as usize, idx, allow_for_callee);
        if let Some(hit) = self.non_retaining_cache.borrow().get(&key) {
            return *hit;
        }
        // Treat recursive cycles as potentially retaining while scanning.
        self.non_retaining_cache.borrow_mut().insert(key, false);
        let ok = body
            .iter()
            .all(|s| self.stmt_not_retained_depth(s, idx, depth, allow_for_callee));
        self.non_retaining_cache.borrow_mut().insert(key, ok);
        ok
    }

    fn stmt_not_retained_depth(&self, stmt: &HirStmt, r: usize, depth: usize, allow_for_callee: bool) -> bool {
        if let HirStmt::For { iterable, body, .. } = stmt {
            if is_local(iterable, r) && (allow_for_callee || (self.is_scalar_array)(iterable.ty)) {
                return stmt_direct_exprs(stmt)
                    .into_iter()
                    .filter(|e| !std::ptr::eq(*e, iterable))
                    .all(|e| self.expr_scalar_reads_depth(e, r, depth, allow_for_callee))
                    && body
                        .iter()
                        .all(|s| self.stmt_not_retained_depth(s, r, depth, allow_for_callee));
            }
        }
        if let HirStmt::Assign { target, value } = stmt {
            return !mentions(target, r) && self.expr_scalar_reads_depth(value, r, depth, allow_for_callee);
        }
        !matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == r)
            && stmt_direct_exprs(stmt)
                .into_iter()
                .all(|e| self.expr_scalar_reads_depth(e, r, depth, allow_for_callee))
            && child_stmt_lists(stmt)
                .into_iter()
                .all(|l| l.iter().all(|s| self.stmt_not_retained_depth(s, r, depth, allow_for_callee)))
    }

    fn place_indices_scalar_reads_depth(&self, e: &HirExpr, r: usize, depth: usize, allow_for_callee: bool) -> bool {
        let mut cur = e;
        loop {
            match &cur.kind {
                HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                HirExprKind::Index { receiver, index } => {
                    if !self.expr_scalar_reads_depth(index, r, depth, allow_for_callee) {
                        return false;
                    }
                    cur = receiver;
                }
                HirExprKind::Local(x) => return *x == r,
                _ => return false,
            }
        }
    }

    fn expr_scalar_reads_depth(&self, e: &HirExpr, r: usize, depth: usize, allow_for_callee: bool) -> bool {
        if allow_for_callee && self.preplanned_callee_copies.contains(&(e as *const HirExpr as usize)) {
            return true;
        }
        match &e.kind {
            HirExprKind::Local(x) => *x != r,
            HirExprKind::Binary {
                op: BinOp::Eq | BinOp::NotEq,
                left,
                right,
            } if (self.is_scalar_array)(left.ty) && (self.is_scalar_array)(right.ty) => {
                let side_ok = |side: &HirExpr| {
                    if root_local(side) == Some(r) {
                        self.place_indices_scalar_reads_depth(side, r, depth, allow_for_callee)
                    } else {
                        self.expr_scalar_reads_depth(side, r, depth, allow_for_callee)
                    }
                };
                side_ok(left) && side_ok(right)
            }
            // A closure or a suspended body (generator, future, actor, yield,
            // await) can carry the parameter past the call.
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. }
            | HirExprKind::Yield(_)
            | HirExprKind::Await(_) => false,
            HirExprKind::FieldAccess { .. } if root_local(e) == Some(r) => {
                is_scalar(e.ty) && self.place_indices_scalar_reads_depth(e, r, depth, allow_for_callee)
            }
            HirExprKind::Index { receiver, index } if root_local(receiver) == Some(r) => {
                is_scalar(e.ty)
                    && self.expr_scalar_reads_depth(index, r, depth, allow_for_callee)
                    && self.place_indices_scalar_reads_depth(receiver, r, depth, allow_for_callee)
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if ((is_local(receiver, r)
                || (root_local(receiver) == Some(r)
                    && ((self.is_array)(receiver.ty) || (self.is_dict)(receiver.ty))))
                && (method == "len" || method == "is_empty"))
                || (root_local(receiver) == Some(r)
                    && ((self.is_array)(receiver.ty) || (self.is_dict)(receiver.ty))
                    && (self.ufcs_receiver)(receiver.ty, method).is_none()
                    && ((matches!(
                        method.as_str(),
                        "contains_key" | "has" | "has_key" | "contains" | "index_of" | "last_index_of"
                    ) && is_scalar(e.ty))
                        || (matches!(method.as_str(), "get" | "get_or")
                            && (self.no_buffer)(e.ty)
                            && e.ty != TypeId::ANY)
                        || (method == "slice" && (self.is_plain_array)(receiver.ty)))) =>
            {
                args.iter()
                    .all(|a| self.expr_scalar_reads_depth(a, r, depth, allow_for_callee))
                    && self.place_indices_scalar_reads_depth(receiver, r, depth, allow_for_callee)
            }
            HirExprKind::BuiltinCall { name, args }
                if name == "rt_slice"
                    && !args.is_empty()
                    && root_local(&args[0]) == Some(r)
                    && (self.is_plain_array)(args[0].ty) =>
            {
                self.place_indices_scalar_reads_depth(&args[0], r, depth, allow_for_callee)
                    && args[1..]
                        .iter()
                        .all(|a| self.expr_scalar_reads_depth(a, r, depth, allow_for_callee))
            }
            HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !(self.enum_ctor)(e.ty, func) => {
                if !self.expr_scalar_reads_depth(func, r, depth, allow_for_callee) {
                    return false;
                }
                if let HirExprKind::Global(callee) = &func.kind {
                    args.iter().enumerate().all(|(pos, a)| {
                        if is_local(a, r) {
                            if (self.foreign_callee)(callee) {
                                ((self.foreign_param_readonly)(callee, pos)
                                    || (self.foreign_release_callee)(callee, pos, args.len()))
                                    && self.callee_other_args_scalar_read_only(callee, args, pos)
                            } else {
                                depth < 8
                                    && !(self.mut_param)(callee, pos)
                                    && self.callee_other_args_scalar_read_only(callee, args, pos)
                                    && (self.callee_param)(callee, pos).is_some_and(|(cbody, cidx)| {
                                        !self.param_written(cbody, cidx)
                                            && self.body_param_not_retained(cbody, cidx, depth + 1, allow_for_callee)
                                    })
                            }
                        } else {
                            self.expr_scalar_reads_depth(a, r, depth, allow_for_callee)
                        }
                    })
                } else {
                    args.iter()
                        .all(|a| self.expr_scalar_reads_depth(a, r, depth, allow_for_callee))
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts
                .iter()
                .all(|s| self.stmt_not_retained_depth(s, r, depth, allow_for_callee)),
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .all(|c| self.expr_scalar_reads_depth(c, r, depth, allow_for_callee))
            }
        }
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

    /// An array- or dict-typed local, or a field/index place rooted at a local (`st.data`,
    /// `w[0]`): the root local is what later writes are checked against.
    fn array_local(&self, v: &HirExpr) -> Option<usize> {
        if !(self.is_array)(v.ty) && !(self.is_dict)(v.ty) {
            return None;
        }
        match v.kind {
            HirExprKind::Local(r) => Some(r),
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } => root_local(v),
            _ => None,
        }
    }

    /// An array- or dict-typed place rooted at a module global (`g`, `g.xs`, `g[0]`).
    fn array_global(&self, v: &HirExpr) -> bool {
        ((self.is_array)(v.ty) || (self.is_dict)(v.ty)) && Self::global_place_pats(v).is_some()
    }

    /// A value-struct place rooted at a module global (`g`, `g.rec`, `g[0]`)
    /// whose copy holds array/dict fields.
    fn struct_global(&self, v: &HirExpr) -> Option<Vec<Vec<usize>>> {
        if !matches!(
            v.kind,
            HirExprKind::Global(_) | HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. }
        ) || Self::global_place_pats(v).is_none()
        {
            return None;
        }
        let paths = (self.struct_arrays)(v.ty);
        (!paths.is_empty()).then_some(paths)
    }

    fn is_pure_field_getter(&self, recv_ty: TypeId, method: &str) -> bool {
        !(self.method_self_mut)(recv_ty, method)
            && (self.method_self)(recv_ty, method)
                .is_some_and(|(body, me)| single_returned_field_place(body, me).is_some())
    }

    fn place_or_getter_pats(&self, e: &HirExpr) -> Option<(usize, Vec<Pat>)> {
        if let Some(p) = place_pats(e) {
            return Some(p);
        }
        match &e.kind {
            HirExprKind::FieldAccess { receiver, field_index } => {
                self.place_or_getter_pats(receiver).map(|(r, mut p)| {
                    p.push(Pat::Field(*field_index));
                    (r, p)
                })
            }
            HirExprKind::Index { receiver, .. } => self.place_or_getter_pats(receiver).map(|(r, mut p)| {
                p.push(Pat::Index);
                (r, p)
            }),
            HirExprKind::MethodCall { .. } => self.getter_place(e).map(|(r, p, _, _)| (r, p)),
            _ => None,
        }
    }

    /// A value-struct getter call (`bx.get()`) rooted at a local whose return
    /// type holds array fields: returns `(root_local, place_pats_to_struct,
    /// alias_key, struct_array_paths)`. Fresh factory methods (every return
    /// leaf is a struct literal) return `None`.
    fn getter_place(&self, e: &HirExpr) -> Option<(usize, Vec<Pat>, Option<(TypeId, Vec<Pat>)>, Vec<Vec<usize>>)> {
        let HirExprKind::MethodCall { receiver, method, .. } = &e.kind else {
            return None;
        };
        let paths = (self.struct_arrays)(e.ty);
        if paths.is_empty() {
            return None;
        }
        let (r, mut base) = place_pats(receiver)?;
        let tail: Vec<Pat> = match (self.method_self)(receiver.ty, method) {
            Some((body, me)) => {
                if method_body_returns_fresh(body) {
                    return None;
                }
                single_returned_field_place(body, me).unwrap_or_else(|| vec![Pat::Any])
            }
            None => {
                if (self.builtin_receiver)(receiver.ty)
                    && !matches!(
                        method.as_str(),
                        "first" | "last" | "get" | "unwrap" | "unwrap_or" | "unwrap_or_else"
                    )
                {
                    return None;
                }
                vec![Pat::Any]
            }
        };
        let alias = place_chain(receiver).and_then(|(chain, pats)| {
            (0..chain.len()).rev().find(|i| (self.is_ref)(chain[*i].ty)).map(|i| {
                let mut a_pats = pats[i..].to_vec();
                a_pats.extend(tail.iter().copied());
                (chain[i].ty, a_pats)
            })
        });
        base.extend(tail);
        Some((r, base, alias, paths))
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
        if self.is_pure_field_getter(receiver.ty, method) {
            return false;
        }
        self.alias_rests(receiver, c).iter().any(|w| {
            if (self.is_array)(receiver.ty) || (self.is_dict)(receiver.ty) {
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
            && (self
                .place_or_getter_pats(a)
                .is_some_and(|(ar, w)| ar == r && (pats_prefix(watch, &w) || pats_prefix(&w, watch)))
                || alias.is_some_and(|(c, s)| {
                    // `poke(r2)` with `r2` holding a `C` object below it.
                    (self.reaches)(a.ty, c)
                        || self
                            .alias_rests(a, c)
                            .iter()
                            .any(|w| pats_prefix(s, w) || pats_prefix(w, s))
                }))
    }

    fn global_place_pats(e: &HirExpr) -> Option<(&str, Vec<Pat>)> {
        let (nodes, steps) = place_chain(e)?;
        match &nodes[0].kind {
            HirExprKind::Global(name) => Some((name.as_str(), steps)),
            _ => None,
        }
    }

    fn arg_watch_place<'a>(
        &self,
        a: &'a HirExpr,
    ) -> Option<(Option<usize>, Option<&'a str>, Vec<Pat>, Option<(TypeId, Vec<Pat>)>)> {
        let is_container_or_struct = (self.is_array)(a.ty)
            || (self.is_dict)(a.ty)
            || !(self.struct_arrays)(a.ty).is_empty();
        if !is_container_or_struct {
            return None;
        }
        if let Some((r, src)) = self.resolve_place_origin(a) {
            return Some((Some(r), None, src, self.alias_key(a)));
        }
        if let Some((gname, src)) = Self::global_place_pats(a) {
            return Some((None, Some(gname), src, self.alias_key(a)));
        }
        if let Some((r, base, alias, _)) = self.getter_place(a) {
            return Some((Some(r), None, base, alias));
        }
        None
    }

    fn expr_aliases_arg(
        &self,
        other: &HirExpr,
        r: Option<usize>,
        gname: Option<&str>,
        src: &[Pat],
        alias: Alias<'_>,
    ) -> bool {
        if is_scalar(other.ty) {
            return false;
        }
        if let Some(r) = r {
            if self.arg_reaches(other, r, Probe::Changes(src, false, alias)) {
                return true;
            }
            if self.place_or_getter_pats(other).is_none() && mentions(other, r) {
                return true;
            }
            return false;
        }
        if let Some(gname) = gname {
            if Self::global_place_pats(other)
                .is_some_and(|(og, w)| og == gname && (pats_prefix(src, &w) || pats_prefix(&w, src)))
            {
                return true;
            }
            if alias.is_some_and(|(c, s)| {
                (self.reaches)(other.ty, c)
                    || self.alias_rests(other, c).iter().any(|w| pats_prefix(s, w) || pats_prefix(w, s))
            }) {
                return true;
            }
            if place_chain(other).is_none() && expr_mentions_global(other, gname) {
                return true;
            }
        }
        false
    }

    fn call_arg_aliased_write(&self, callee: &str, args: &[HirExpr], pos: usize, a: &HirExpr) -> bool {
        if args.len() <= 1 {
            return false;
        }
        let Some((r, gname, src, alias)) = self.arg_watch_place(a) else {
            return false;
        };
        let Some((body_i, idx_i)) = (self.callee_param)(callee, pos) else {
            return false;
        };
        if !self.scan_list(body_i, idx_i, Probe::Mentions) {
            return false;
        }
        let self_written = self.param_written(body_i, idx_i);
        let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        args.iter().enumerate().any(|(j, other)| {
            if j == pos {
                return false;
            }
            let may_write = (self.mut_param)(callee, j)
                || ((self.foreign_callee)(callee)
                    && !(self.foreign_param_readonly)(callee, j)
                    && !(self.foreign_release_callee)(callee, j, args.len()))
                || (self.callee_param)(callee, j)
                    .is_some_and(|(bj, idx_j)| self.param_written(bj, idx_j) && (!self_written || pos < j));
            may_write && self.expr_aliases_arg(other, r, gname, &src, alias_ref)
        })
    }

    fn method_arg_aliased_write(
        &self,
        receiver: &HirExpr,
        method: &str,
        args: &[HirExpr],
        pos: usize,
        a: &HirExpr,
    ) -> bool {
        if (self.builtin_receiver)(receiver.ty) && is_builtin_early_method(method) {
            return false;
        }
        let Some((r, gname, src, alias)) = self.arg_watch_place(a) else {
            return false;
        };
        let Some(Some((body_i, idx_i))) = (self.method_param)(receiver.ty, method, pos) else {
            return false;
        };
        if !self.scan_list(body_i, idx_i, Probe::Mentions) {
            return false;
        }
        let self_written = self.param_written(body_i, idx_i);
        let alias_ref = alias.as_ref().map(|(c, s)| (*c, s.as_slice()));
        if self.receiver_aliases_and_writes(receiver, method, r, gname, &src, alias_ref) {
            return true;
        }
        args.iter().enumerate().any(|(j, other)| {
            if j == pos {
                return false;
            }
            let may_write = match (self.method_param)(receiver.ty, method, j) {
                None => false,
                Some(None) => true,
                Some(Some((bj, idx_j))) => self.param_written(bj, idx_j) && (!self_written || pos < j),
            };
            may_write && self.expr_aliases_arg(other, r, gname, &src, alias_ref)
        })
    }

    fn receiver_aliases_and_writes(
        &self,
        receiver: &HirExpr,
        method: &str,
        r: Option<usize>,
        gname: Option<&str>,
        src: &[Pat],
        alias: Alias<'_>,
    ) -> bool {
        if is_scalar(receiver.ty) {
            return false;
        }
        if (self.builtin_receiver)(receiver.ty) {
            let writes = (self.ufcs_receiver)(receiver.ty, method)
                .is_some_and(|p| p.map_or(true, |(ubody, uidx)| self.param_written(ubody, uidx)));
            return writes && self.expr_aliases_arg(receiver, r, gname, src, alias);
        }
        let direct_match = match (r, gname) {
            (Some(rl), _) => self
                .place_or_getter_pats(receiver)
                .filter(|(rr, _)| *rr == rl)
                .map(|(_, w)| w),
            (None, Some(gn)) => Self::global_place_pats(receiver)
                .filter(|(og, _)| *og == gn)
                .map(|(_, w)| w),
            (None, None) => None,
        };
        if let Some(w) = direct_match {
            if pats_prefix(src, &w) || pats_prefix(&w, src) {
                let watch = if pats_prefix(&w, src) { &src[w.len()..] } else { &[][..] };
                return self.owner_method_may_write(receiver.ty, method, Some(watch), alias);
            }
        }
        if let Some((c, s)) = alias {
            for w in self.alias_rests(receiver, c) {
                if pats_prefix(&w, s)
                    && self.owner_method_may_write(receiver.ty, method, Some(&s[w.len()..]), alias)
                {
                    return true;
                }
                if pats_prefix(s, &w)
                    && self.owner_method_may_write(receiver.ty, method, Some(&[]), alias)
                {
                    return true;
                }
            }
            if (self.reaches)(receiver.ty, c) && self.owner_method_may_write(receiver.ty, method, None, alias) {
                return true;
            }
        }
        if place_chain(receiver).is_none() && self.place_or_getter_pats(receiver).is_none() {
            let reaches_root = match (r, gname) {
                (Some(rl), _) => mentions(receiver, rl),
                (None, Some(gn)) => expr_mentions_global(receiver, gn),
                (None, None) => false,
            };
            if reaches_root {
                return true;
            }
        }
        false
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
                    matches!(target.kind, HirExprKind::Local(t) if t == r)
                        && (!mentions(value, r)
                            // The statement being planned as `val t = f(x); x = t`
                            // (an enclosing loop re-runs it): its value is checked
                            // by `stmt_hits` below, then `x` is rebound.
                            || self.rebind == Some((stmt as *const HirStmt as usize, r)))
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

    /// A holder of a value-struct copy (one of `names`: it, or a name bound to it) leaves the
    /// function after this point: returned, the final value of a list, stored
    /// anywhere but a bare local alias (`holder_names` follows those), or
    /// passed as a call argument. Whoever gets it may write its array fields,
    /// so they need private buffers even when this function only reads them
    /// (fable review of the read-only elision: `var n = l; n.step(); n` handed
    /// the caller `l`'s buffer and `m.grow()` grew `l`).
    ///
    /// Counted only for a holder that is also the receiver of a user method
    /// after this point, the case the read-only elision changed. An escape
    /// alone (`var n = l; n`, `var n = l; keep(n)`) never copied before that
    /// elision either; copying every such store added 321 static copy sites
    /// to the compiler's own lowering (2818 -> 3139, base 2567), so it keeps
    /// the pre-planner sharing.
    /// Open: doc/08_tracking/bug/db/value_struct_copy_paths_outside_planner_share_array_fields_2026-12-16.sdn
    fn holder_escapes_after(&self, names: &[(usize, Vec<Pat>)], rest: &[HirStmt], frames: &[Frame<'_>]) -> bool {
        let lists = || {
            std::iter::once(rest)
                .chain(frames.iter().flat_map(|f| f.loop_body.into_iter().chain(std::iter::once(f.rest))))
        };
        names.iter().any(|(h, _)| lists().any(|l| self.list_escapes(l, *h)))
            && names.iter().any(|(h, _)| lists().any(|l| self.list_calls_method_on(l, *h)))
    }

    /// A user (non-builtin) method is called on a place of local `h`.
    fn list_calls_method_on(&self, list: &[HirStmt], h: usize) -> bool {
        list.iter().any(|stmt| {
            stmt_direct_exprs(stmt).into_iter().any(|e| self.expr_calls_method_on(e, h))
                || child_stmt_lists(stmt).into_iter().any(|l| self.list_calls_method_on(l, h))
        })
    }

    fn expr_calls_method_on(&self, e: &HirExpr, h: usize) -> bool {
        match &e.kind {
            HirExprKind::MethodCall { receiver, .. }
                if root_local(receiver) == Some(h) && !(self.builtin_receiver)(receiver.ty) =>
            {
                true
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.list_calls_method_on(stmts, h)
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(|c| self.expr_calls_method_on(c, h))
            }
        }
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
                if let Probe::Changes(watch, is_holder, alias) = probe {
                    // A write strictly below the watched place writes its buffer,
                    // through `r` or through any place holding its class object.
                    if self
                        .place_or_getter_pats(target)
                        .is_some_and(|(t, w)| t == r && w.len() > watch.len() && pats_prefix(watch, &w))
                        || alias.is_some_and(|(c, s)| {
                            self.alias_rests(target, c)
                                .iter()
                                .any(|w| w.len() > s.len() && pats_prefix(s, w))
                        })
                    {
                        return true;
                    }
                    // Storing a holder into a module global lets the global mutate
                    // it anywhere after this function.
                    if is_holder && Self::global_place_pats(target).is_some() && self.arg_reaches(value, r, probe) {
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
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if matches!(probe, Probe::Changes(_, true, _))
                && (self.is_array)(receiver.ty)
                && Self::global_place_pats(receiver).is_some()
                && matches!(method.as_str(), "push" | "append" | "insert" | "unshift")
                && args.iter().any(|a| self.arg_reaches(a, r, probe)) =>
            {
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
            } if self
                .place_or_getter_pats(receiver)
                .is_some_and(|(rr, _)| rr == r) =>
            {
                if self.is_pure_field_getter(receiver.ty, method) {
                    return args.iter().any(|a| self.expr_hits(a, r, probe));
                }
                let recv_pats = self.place_or_getter_pats(receiver).map(|(_, w)| w);
                let deep = matches!(probe, Probe::Changes(watch, _, _)
                    if recv_pats.as_ref().is_some_and(|w| pats_prefix(watch, w)));
                // A user method on an enclosing object can write its array
                // field -- unless its body (and every method it calls on
                // `self`) never touches the watched path below `self`: a
                // scalar-field setter after `S(buf: self.live.pixels)` copied
                // the whole buffer per call
                // (fresh_seed_prepare_text_copies_atlas_2026-12-15).
                let owner = !(self.is_array)(receiver.ty)
                    && !(self.is_dict)(receiver.ty)
                    && match probe {
                        Probe::Changes(watch, _, alias) => recv_pats.as_ref().is_some_and(|w| {
                            pats_prefix(w, watch)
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
                                || ((self.foreign_callee)(callee)
                                    && !(self.foreign_param_readonly)(callee, pos)
                                    && !(self.foreign_release_callee)(callee, pos, args.len()))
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

    /// True when `Call { func, .. }` returning `ty` is an enum variant
    /// constructor (`Enum::Variant(..)`, `Enum.Variant(..)`, `Enum_dot_Variant(..)`,
    /// or a bare declared variant name of `ty`), rather than a regular function
    /// call whose return type happens to be an enum (such as an imported
    /// function returning `Result<T, E>` or `Option<T>`).
    fn is_enum_variant_ctor_call(&self, ty: TypeId, func: &HirExpr) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        let Some(HirType::Enum {
            name: enum_ty_name,
            variants,
            ..
        }) = registry.get(ty)
        else {
            return false;
        };
        let HirExprKind::Global(callee) = &func.kind else {
            return false;
        };
        if self.private_dup_overloads.contains_key(callee.as_str())
            || self.hir_functions_by_name.contains_key(callee.as_str())
            || self.extern_fn_name_set.contains(callee.as_str())
            || self.imported_function_names.contains(callee.as_str())
            || self.function_value_globals.contains(callee.as_str())
        {
            return false;
        }
        let matches_enum_head = |head: &str| {
            let base = enum_ty_name.split('<').next().unwrap_or(enum_ty_name);
            base == head
                || base.rsplit_once("::").is_some_and(|(_, tail)| tail == head)
                || base.rsplit_once('.').is_some_and(|(_, tail)| tail == head)
        };
        if let Some((head, variant_name)) = Self::split_enum_qualified_name(callee) {
            if !matches_enum_head(head) && !self.is_known_enum_type_for_variant(head, func.ty) {
                return false;
            }
            if !variants.is_empty() {
                return variants.iter().any(|(v, _)| v == variant_name);
            }
            return !self.imported_function_names.contains(callee.as_str())
                && !self.available_functions.contains(callee.as_str());
        }
        !self.imported_function_names.contains(callee.as_str())
            && !self.available_functions.contains(callee.as_str())
            && variants.iter().any(|(v, _)| v == callee)
    }

    /// Transitive per-callee escape summary for by-value parameters across all
    /// single-definition functions and methods in this module.
    ///
    /// A parameter escapes if its value (or an array field/alias inside it)
    /// reaches a return value/tail expression, is stored to a non-local place
    /// (global, `self`, field/index, `mut` param), pushed into an array,
    /// captured by a closure/async form, or passed to an escaping/unknown callee.
    pub(super) fn compute_param_struct_escapes(&self) -> HashMap<String, Vec<bool>> {
        let Some(registry) = self.type_registry else {
            return HashMap::new();
        };
        let is_array = |ty: TypeId| registry.get_array_element(ty).is_some();
        let no_buffer = |ty: TypeId| holds_no_buffer(registry, ty, 0);
        let array_elem_no_buffer = |ty: TypeId| {
            registry
                .get_array_element(ty)
                .is_some_and(|elem| holds_no_buffer(registry, elem, 0))
        };
        let has_fn_body = |name: &str| -> bool {
            !self.private_dup_overloads.contains_key(name) && self.hir_functions_by_name.contains_key(name)
        };
        let enum_ctor = |ty: TypeId, func: &HirExpr| -> bool { self.is_enum_variant_ctor_call(ty, func) };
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
        let escaping_unknown = |callee: &str| -> bool {
            !callee.starts_with("rt_")
                && !self.extern_fn_name_set.contains(callee)
                && !is_pointer_identity_callee(callee)
                && (self.private_dup_overloads.contains_key(callee)
                    || !self.hir_functions_by_name.contains_key(callee)
                        && (self.imported_function_names.contains(callee)
                            || self.function_value_globals.contains(callee)))
        };

        fn expr_carries(
            e: &HirExpr,
            tainted: &HashSet<usize>,
            no_buffer: &dyn Fn(TypeId) -> bool,
            array_elem_no_buffer: &dyn Fn(TypeId) -> bool,
            has_fn_body: &dyn Fn(&str) -> bool,
            enum_ctor: &dyn Fn(TypeId, &HirExpr) -> bool,
        ) -> bool {
            if no_buffer(e.ty) && e.ty != TypeId::ANY {
                return false;
            }
            match &e.kind {
                HirExprKind::Local(x) => tainted.contains(x),
                HirExprKind::Lambda { .. }
                | HirExprKind::GeneratorCreate { .. }
                | HirExprKind::FutureCreate { .. }
                | HirExprKind::ActorSpawn { .. } => tainted.iter().any(|x| mentions(e, *x)),
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                    stmts.iter().any(|s| stmt_carries(s, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                }
                HirExprKind::LetIn {
                    local_idx,
                    value,
                    body,
                } => {
                    if expr_carries(value, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                        let mut ext = tainted.clone();
                        ext.insert(*local_idx);
                        expr_carries(body, &ext, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor)
                    } else {
                        expr_carries(body, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor)
                    }
                }
                HirExprKind::FieldAccess { receiver, .. } | HirExprKind::Index { receiver, .. } => {
                    expr_carries(receiver, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor)
                }
                HirExprKind::BuiltinCall { name, .. } if name == "rt_slice" && array_elem_no_buffer(e.ty) => false,
                HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !enum_ctor(e.ty, func) => {
                    // Only unknown callees can forward an alias without being tracked by a fixpoint edge.
                    if let HirExprKind::Global(name) = &func.kind {
                        if has_fn_body(name) {
                            return false;
                        }
                    }
                    args.iter()
                        .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                }
                HirExprKind::MethodCall { .. } => false,
                _ => {
                    let mut children = Vec::new();
                    expr_children(e, &mut children);
                    children
                        .into_iter()
                        .any(|c| expr_carries(c, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                }
            }
        }

        fn stmt_carries(
            stmt: &HirStmt,
            tainted: &HashSet<usize>,
            no_buffer: &dyn Fn(TypeId) -> bool,
            array_elem_no_buffer: &dyn Fn(TypeId) -> bool,
            has_fn_body: &dyn Fn(&str) -> bool,
            enum_ctor: &dyn Fn(TypeId, &HirExpr) -> bool,
        ) -> bool {
            stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| expr_carries(e, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                || child_stmt_lists(stmt)
                    .into_iter()
                    .any(|l| l.iter().any(|s| stmt_carries(s, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor)))
        }

        #[allow(clippy::too_many_arguments)]
        fn propagate_taint_list(
            list: &[HirStmt],
            param_count: usize,
            tainted: &mut HashSet<usize>,
            changed: &mut bool,
            is_array: &dyn Fn(TypeId) -> bool,
            no_buffer: &dyn Fn(TypeId) -> bool,
            array_elem_no_buffer: &dyn Fn(TypeId) -> bool,
            has_fn_body: &dyn Fn(&str) -> bool,
            enum_ctor: &dyn Fn(TypeId, &HirExpr) -> bool,
        ) {
            #[allow(clippy::too_many_arguments)]
            fn scan_expr_pushes(
                e: &HirExpr,
                param_count: usize,
                tainted: &mut HashSet<usize>,
                changed: &mut bool,
                is_array: &dyn Fn(TypeId) -> bool,
                no_buffer: &dyn Fn(TypeId) -> bool,
                array_elem_no_buffer: &dyn Fn(TypeId) -> bool,
                has_fn_body: &dyn Fn(&str) -> bool,
                enum_ctor: &dyn Fn(TypeId, &HirExpr) -> bool,
            ) {
                if let HirExprKind::MethodCall {
                    receiver, method, args, ..
                } = &e.kind
                {
                    if is_array(receiver.ty)
                        && matches!(method.as_str(), "push" | "append" | "insert" | "unshift")
                        && args
                            .iter()
                            .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                    {
                        if let Some(rl) = root_local(receiver) {
                            if rl >= param_count && tainted.insert(rl) {
                                *changed = true;
                            }
                        }
                    }
                }
                if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
                    propagate_taint_list(
                        stmts, param_count, tainted, changed, is_array, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor,
                    );
                }
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    scan_expr_pushes(
                        c, param_count, tainted, changed, is_array, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor,
                    );
                }
            }
            for stmt in list {
                match stmt {
                    HirStmt::Let {
                        local_index,
                        value: Some(v),
                        ..
                    } if *local_index >= param_count
                        && expr_carries(v, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) =>
                    {
                        if tainted.insert(*local_index) {
                            *changed = true;
                        }
                    }
                    HirStmt::Assign { target, value } => {
                        if let HirExprKind::Local(local_index) = target.kind {
                            if local_index >= param_count
                                && expr_carries(value, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor)
                                && tainted.insert(local_index)
                            {
                                *changed = true;
                            }
                        }
                    }
                    _ => {}
                }
                for e in stmt_direct_exprs(stmt) {
                    scan_expr_pushes(
                        e, param_count, tainted, changed, is_array, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor,
                    );
                }
                for child in child_stmt_lists(stmt) {
                    propagate_taint_list(
                        child, param_count, tainted, changed, is_array, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor,
                    );
                }
            }
        }

        let mut summary: HashMap<String, Vec<bool>> = HashMap::new();
        let mut edges: Vec<((String, usize), (String, usize))> = Vec::new();

        for (name, func) in &self.hir_functions_by_name {
            if self.private_dup_overloads.contains_key(name.as_str()) {
                continue;
            }
            let param_count = func.params.len();
            let mut flags = vec![false; param_count];
            for p in 0..param_count {
                let mut tainted = HashSet::new();
                tainted.insert(p);
                loop {
                    let mut changed = false;
                    propagate_taint_list(
                        &func.body,
                        param_count,
                        &mut tainted,
                        &mut changed,
                        &is_array,
                        &no_buffer,
                        &array_elem_no_buffer,
                        &has_fn_body,
                        &enum_ctor,
                    );
                    if !changed {
                        break;
                    }
                }
                let mut base_escape = false;
                #[allow(clippy::too_many_arguments)]
                fn check_expr(
                    this: &MirLowerer<'_>,
                    registry: &crate::hir::TypeRegistry,
                    caller_name: &str,
                    caller_param: usize,
                    e: &HirExpr,
                    tainted: &HashSet<usize>,
                    base_escape: &mut bool,
                    edges: &mut Vec<((String, usize), (String, usize))>,
                    is_array: &dyn Fn(TypeId) -> bool,
                    no_buffer: &dyn Fn(TypeId) -> bool,
                    array_elem_no_buffer: &dyn Fn(TypeId) -> bool,
                    is_builtin: &dyn Fn(TypeId) -> bool,
                    has_fn_body: &dyn Fn(&str) -> bool,
                    enum_ctor: &dyn Fn(TypeId, &HirExpr) -> bool,
                    escaping_unknown: &dyn Fn(&str) -> bool,
                ) {
                    if *base_escape {
                        return;
                    }
                    match &e.kind {
                        HirExprKind::Lambda { .. }
                        | HirExprKind::GeneratorCreate { .. }
                        | HirExprKind::FutureCreate { .. }
                        | HirExprKind::ActorSpawn { .. } => {
                            if tainted.iter().any(|x| mentions(e, *x)) {
                                *base_escape = true;
                                return;
                            }
                        }
                        HirExprKind::TypeParamStaticCall { args, .. } => {
                            if args
                                .iter()
                                .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                            {
                                *base_escape = true;
                                return;
                            }
                        }
                        HirExprKind::Call { func, args } if !is_wrap_ctor(func) && !enum_ctor(e.ty, func) => {
                            let scalar_proj = matches!(
                                (&func.kind, args.as_slice()),
                                (HirExprKind::Global(n), [lit]) if e.ty == TypeId::I64 && this.literal_scalar_projection(n, lit)
                            );
                            if !scalar_proj {
                                match &func.kind {
                                    HirExprKind::Global(callee) if !is_pointer_identity_callee(callee) => {
                                        if !this.private_dup_overloads.contains_key(callee.as_str()) {
                                            if let Some(cf) = this.hir_functions_by_name.get(callee.as_str()) {
                                                for (pos, a) in args.iter().enumerate() {
                                                    if expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                                        if let Some((idx, _)) =
                                                            cf.params.iter().enumerate().filter(|(_, cp)| cp.name != "self").nth(pos)
                                                        {
                                                            edges.push((
                                                                (caller_name.to_string(), caller_param),
                                                                (callee.clone(), idx),
                                                            ));
                                                        } else {
                                                            *base_escape = true;
                                                            return;
                                                        }
                                                    }
                                                }
                                            } else if escaping_unknown(callee)
                                                && (e.ty == TypeId::ANY
                                                    || e.ty == TypeId::VOID
                                                    || e.ty == TypeId::NIL
                                                    || !no_buffer(e.ty))
                                                && args
                                                    .iter()
                                                    .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                                            {
                                                *base_escape = true;
                                                return;
                                            }
                                        } else if args
                                            .iter()
                                            .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                                        {
                                            *base_escape = true;
                                            return;
                                        }
                                    }
                                    _ => {
                                        if args
                                            .iter()
                                            .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor))
                                        {
                                            *base_escape = true;
                                            return;
                                        }
                                    }
                                }
                            }
                        }
                        HirExprKind::MethodCall {
                            receiver,
                            method,
                            args,
                            ..
                        } => {
                            if is_array(receiver.ty) && matches!(method.as_str(), "push" | "append" | "insert" | "unshift") {
                                // Pushing into non-local (global/self/field) array escapes immediately;
                                // local array root was added to tainted in propagate_taint_list.
                                let push_args_carry = args
                                    .iter()
                                    .any(|a| expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor));
                                if push_args_carry {
                                    let local_ok = matches!(root_local(receiver), Some(rl) if tainted.contains(&rl))
                                        && matches!(receiver.kind, HirExprKind::Local(_));
                                    if !local_ok {
                                        *base_escape = true;
                                        return;
                                    }
                                }
                            } else if is_builtin(receiver.ty) {
                                if !this.private_dup_overloads.contains_key(method.as_str()) {
                                    if let Some(uf) = this.hir_functions_by_name.get(method.as_str()) {
                                        for (pos, a) in args.iter().enumerate() {
                                            if expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                                if let Some((idx, _)) =
                                                    uf.params.iter().enumerate().filter(|(_, cp)| cp.name != "self").nth(pos + 1)
                                                {
                                                    edges.push((
                                                        (caller_name.to_string(), caller_param),
                                                        (method.clone(), idx),
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            } else if let Some(type_name) = registry.get_type_name(receiver.ty) {
                                let mname = format!("{type_name}.{method}");
                                if !this.trait_infos.is_some_and(|t| t.contains_key(type_name))
                                    && !this.private_dup_overloads.contains_key(&mname)
                                {
                                    if let Some(mf) = this.hir_functions_by_name.get(&mname) {
                                        if let Some((me_idx, mp)) = mf.params.iter().enumerate().find(|(_, p)| p.name == "self") {
                                            if !mp.is_mutable() && expr_carries(receiver, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                                edges.push((
                                                    (caller_name.to_string(), caller_param),
                                                    (mname.clone(), me_idx),
                                                ));
                                            }
                                        }
                                        for (pos, a) in args.iter().enumerate() {
                                            if expr_carries(a, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                                if let Some((idx, _)) =
                                                    mf.params.iter().enumerate().filter(|(_, cp)| cp.name != "self").nth(pos)
                                                {
                                                    edges.push((
                                                        (caller_name.to_string(), caller_param),
                                                        (mname.clone(), idx),
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                            check_list(
                                this, registry, caller_name, caller_param, stmts, false, tainted, base_escape, edges,
                                is_array, no_buffer, array_elem_no_buffer, is_builtin, has_fn_body, enum_ctor, escaping_unknown,
                            );
                        }
                        _ => {}
                    }
                    let mut children = Vec::new();
                    expr_children(e, &mut children);
                    for c in children {
                        check_expr(
                            this, registry, caller_name, caller_param, c, tainted, base_escape, edges, is_array,
                            no_buffer, array_elem_no_buffer, is_builtin, has_fn_body, enum_ctor, escaping_unknown,
                        );
                    }
                }

                #[allow(clippy::too_many_arguments)]
                fn check_list(
                    this: &MirLowerer<'_>,
                    registry: &crate::hir::TypeRegistry,
                    caller_name: &str,
                    caller_param: usize,
                    list: &[HirStmt],
                    is_tail: bool,
                    tainted: &HashSet<usize>,
                    base_escape: &mut bool,
                    edges: &mut Vec<((String, usize), (String, usize))>,
                    is_array: &dyn Fn(TypeId) -> bool,
                    no_buffer: &dyn Fn(TypeId) -> bool,
                    array_elem_no_buffer: &dyn Fn(TypeId) -> bool,
                    is_builtin: &dyn Fn(TypeId) -> bool,
                    has_fn_body: &dyn Fn(&str) -> bool,
                    enum_ctor: &dyn Fn(TypeId, &HirExpr) -> bool,
                    escaping_unknown: &dyn Fn(&str) -> bool,
                ) {
                    for (idx, stmt) in list.iter().enumerate() {
                        if *base_escape {
                            return;
                        }
                        let stmt_is_tail = is_tail && idx + 1 == list.len();
                        match stmt {
                            HirStmt::Return(Some(v)) => {
                                if expr_carries(v, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                    *base_escape = true;
                                    return;
                                }
                            }
                            HirStmt::Expr(v) if stmt_is_tail => {
                                if expr_carries(v, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                    *base_escape = true;
                                    return;
                                }
                            }
                            HirStmt::Assign { target, value } => {
                                let plain_local = matches!(target.kind, HirExprKind::Local(k) if k >= this.hir_functions_by_name[caller_name].params.len());
                                if !plain_local && expr_carries(value, tainted, no_buffer, array_elem_no_buffer, has_fn_body, enum_ctor) {
                                    *base_escape = true;
                                    return;
                                }
                            }
                            _ => {}
                        }
                        for e in stmt_direct_exprs(stmt) {
                            check_expr(
                                this, registry, caller_name, caller_param, e, tainted, base_escape, edges, is_array,
                                no_buffer, array_elem_no_buffer, is_builtin, has_fn_body, enum_ctor, escaping_unknown,
                            );
                        }
                        let child_tail = stmt_is_tail && matches!(stmt, HirStmt::If { .. });
                        for child in child_stmt_lists(stmt) {
                            check_list(
                                this, registry, caller_name, caller_param, child, child_tail, tainted, base_escape,
                                edges, is_array, no_buffer, array_elem_no_buffer, is_builtin, has_fn_body, enum_ctor, escaping_unknown,
                            );
                        }
                    }
                }

                check_list(
                    self,
                    registry,
                    name,
                    p,
                    &func.body,
                    true,
                    &tainted,
                    &mut base_escape,
                    &mut edges,
                    &is_array,
                    &no_buffer,
                    &array_elem_no_buffer,
                    &is_builtin,
                    &has_fn_body,
                    &enum_ctor,
                    &escaping_unknown,
                );
                flags[p] = base_escape;
            }
            summary.insert(name.clone(), flags);
        }

        // Least fixpoint along call edges.
        loop {
            let mut changed = false;
            for ((caller, cp), (callee, cal_p)) in &edges {
                let cal_esc = summary
                    .get(callee.as_str())
                    .and_then(|v| v.get(*cal_p))
                    .copied()
                    .unwrap_or(false);
                if cal_esc {
                    if let Some(flags) = summary.get_mut(caller.as_str()) {
                        if let Some(slot) = flags.get_mut(*cp) {
                            if !*slot {
                                *slot = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        summary
    }

    /// The stored array-local values in `body` that need a private copy.
    pub(super) fn plan_stored_array_copies(
        &self,
        body: &[HirStmt],
        mut_params: &[bool],
        param_tys: &[TypeId],
        local_tys: &[TypeId],
        has_contract_or_suspension: bool,
        hoisted_by_stmt: &std::collections::HashMap<usize, Vec<usize>>,
        entry_copied_params: &HashSet<usize>,
    ) -> (HashSet<usize>, std::collections::HashMap<usize, Vec<Vec<usize>>>, HashSet<usize>) {
        let Some(registry) = self.type_registry else {
            return Default::default();
        };
        let is_array = |ty: TypeId| registry.get_array_element(ty).is_some();
        let is_deep_array = |ty: TypeId| {
            registry
                .get_array_element(ty)
                .is_some_and(|elem| type_holds_copyable_aggregate(registry, &self.type_value_kinds, elem))
        };
        let is_plain_array = |ty: TypeId| {
            registry
                .get_array_element(ty)
                .is_some_and(|elem| holds_no_buffer(registry, elem, 0))
        };
        let is_scalar_array = |ty: TypeId| registry.get_array_element(ty).is_some_and(is_scalar);
        let is_dict = |ty: TypeId| matches!(registry.get(ty), Some(HirType::Dict { .. }));
        // A struct not known to be a value struct may be shared by reference.
        let is_ref = |ty: TypeId| match registry.get(ty) {
            Some(HirType::Struct { name, .. }) => self.type_value_kinds.get(name) != Some(&true),
            Some(HirType::ExternClass { .. }) => true,
            _ => false,
        };
        let reaches = |ty: TypeId, c: TypeId| self.type_reaches(ty, c);
        let summary = &self.borrow_summary;
        let ro = |callee: &str, pos: usize, nargs: usize| summary.reads_param_only(callee, pos, nargs);
        let callee_param = |callee: &str, pos: usize| -> Option<(&[HirStmt], usize)> {
            if self.private_dup_overloads.contains_key(callee) {
                return None;
            }
            let f = self.hir_functions_by_name.get(callee)?;
            let (idx, p) = f.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(pos)?;
            (!is_alias_param(registry, p)).then_some((f.body.as_slice(), idx))
        };
        let mut_param = |callee: &str, pos: usize| {
            !self.private_dup_overloads.contains_key(callee)
                && self.hir_functions_by_name.get(callee).is_some_and(|f| {
                    f.params
                        .iter()
                        .filter(|p| p.name != "self")
                        .nth(pos)
                        .is_some_and(|p| is_alias_param(registry, p))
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
                return Some((!is_alias_param(registry, p)).then_some((f.body.as_slice(), idx)));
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
            Some((!is_alias_param(registry, p)).then_some((f.body.as_slice(), idx)))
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
        let method_self_mut = |recv: TypeId, method: &str| -> bool {
            if is_builtin(recv) {
                return MUTATING_METHODS.contains(&method);
            }
            let Some(type_name) = registry.get_type_name(recv) else {
                return true;
            };
            if self.trait_infos.is_some_and(|t| t.contains_key(type_name)) {
                return true;
            }
            let name = format!("{type_name}.{method}");
            if self.private_dup_overloads.contains_key(&name) {
                return true;
            }
            let Some(f) = self.hir_functions_by_name.get(&name) else {
                return true;
            };
            f.params
                .iter()
                .find(|p| p.name == "self")
                .map_or(true, |p| p.is_mutable())
        };
        let fn_body = |callee: &str| -> Option<&[HirStmt]> {
            if self.private_dup_overloads.contains_key(callee) {
                return None;
            }
            self.hir_functions_by_name.get(callee).map(|f| f.body.as_slice())
        };
        let is_candidate_global = |name: &str, t: TypeId| -> bool {
            !self.hir_functions_by_name.contains_key(name)
                && !self.extern_fn_name_set.contains(name)
                && !self.imported_function_names.contains(name)
                && !self.function_param_types.contains_key(name)
                && registry.get_type_name(t) != Some(name)
                && registry.lookup(name).is_none()
                && !name.contains('.')
                && !self.const_primitive_globals.contains(name)
        };
        let global_reaches = |c: TypeId| -> bool {
            self.global_types
                .iter()
                .any(|(name, t)| is_candidate_global(name, *t) && (*t == TypeId::ANY || *t == c || reaches(*t, c)))
        };
        let may_alias_class = |ty: TypeId, c: TypeId| self.type_may_alias_class(ty, c);
        let global_may_alias_class = |c: TypeId| -> bool {
            self.global_types
                .iter()
                .any(|(name, t)| is_candidate_global(name, *t) && may_alias_class(*t, c))
        };
        let has_inject_ctor = |ty: TypeId| -> bool {
            registry
                .get_type_name(ty)
                .map_or(true, |name| self.inject_functions.contains_key(&format!("{name}.new")))
        };
        let reaching_global_name = |name: &str, guards: &[TypeId]| -> bool {
            self.global_types.get(name).is_some_and(|t| {
                is_candidate_global(name, *t)
                    && (*t == TypeId::ANY || guards.iter().any(|g| *t == *g || reaches(*t, *g)))
            })
        };
        let is_tuple_field = |target: &HirExpr| -> bool {
            let HirExprKind::FieldAccess { receiver, .. } = &target.kind else {
                return false;
            };
            let recv_ty = match &receiver.kind {
                HirExprKind::Local(i) if *i >= mut_params.len() => local_tys
                    .get(*i - mut_params.len())
                    .copied()
                    .filter(|t| *t != TypeId::ANY)
                    .unwrap_or(receiver.ty),
                _ => receiver.ty,
            };
            matches!(registry.get(recv_ty), Some(HirType::Tuple(_)))
        };
        let mut planner = StoredArrayCopyPlanner {
            is_array: &is_array,
            is_deep_array: &is_deep_array,
            is_plain_array: &is_plain_array,
            is_scalar_array: &is_scalar_array,
            is_dict: &is_dict,
            is_ref: &is_ref,
            reaches: &reaches,
            may_alias_class: &may_alias_class,
            global_may_alias_class: &global_may_alias_class,
            has_inject_ctor: &has_inject_ctor,
            has_contract_or_suspension,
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
            method_self_mut: &method_self_mut,
            fn_body: &fn_body,
            global_reaches: &global_reaches,
            reaching_global_name: &reaching_global_name,
            is_tuple_field: &is_tuple_field,
            foreign_callee: &|callee| {
                // Same-named overloads have no single body to scan either.
                self.private_dup_overloads.contains_key(callee)
                    || !self.hir_functions_by_name.contains_key(callee)
                        && (self.imported_function_names.contains(callee)
                            || self.extern_fn_name_set.contains(callee)
                            || self.function_value_globals.contains(callee)
                            || callee.starts_with("rt_"))
            },
            foreign_param_readonly: &|callee, pos| {
                !self.private_dup_overloads.contains_key(callee)
                    && !self.hir_functions_by_name.contains_key(callee)
                    && !self.extern_fn_name_set.contains(callee)
                    && !self.function_value_globals.contains(callee)
                    && !callee.starts_with("rt_")
                    && self.imported_function_names.contains(callee)
                    && self
                        .imported_readonly_params
                        .get(callee)
                        .and_then(|row| row.get(pos))
                        .copied()
                        .unwrap_or(false)
            },
            foreign_release_callee: &|callee, pos, nargs| {
                pos == 0
                    && nargs == 1
                    && !self.private_dup_overloads.contains_key(callee)
                    && !self.hir_functions_by_name.contains_key(callee)
                    && !self.function_value_globals.contains(callee)
                    && !self.extern_link_names.contains(callee)
                    && registry.lookup(callee).is_none()
                    && (self.extern_fn_name_set.contains(callee)
                        || (!self.imported_function_names.contains(callee)
                            && !self.global_types.contains_key(callee)))
                    && is_runtime_release_callee(callee)
            },
            struct_arrays: &|ty| self.value_struct_array_paths(ty),
            no_buffer: &|ty| holds_no_buffer(registry, ty, 0),
            struct_field_ty: &|ty, i| match registry.get(ty) {
                Some(HirType::Struct { fields, .. }) => fields.get(i).map(|(_, t)| *t),
                _ => None,
            },
            param_struct_escapes: &self.param_struct_escapes,
            callee_param_info: &callee_param,
            method_escape_info: &|recv: TypeId, method: &str, pos: usize| {
                if is_builtin(recv) {
                    if self.private_dup_overloads.contains_key(method) {
                        return None;
                    }
                    let f = self.hir_functions_by_name.get(method)?;
                    let (idx, p) = f.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(pos + 1)?;
                    if is_alias_param(registry, p) {
                        return None;
                    }
                    return Some(Some((method.to_string(), f.body.as_slice(), idx)));
                }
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
                let (idx, p) = f.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(pos)?;
                if is_alias_param(registry, p) {
                    return None;
                }
                Some(Some((name, f.body.as_slice(), idx)))
            },
            escaping_unknown_callee: &|callee| {
                !callee.starts_with("rt_")
                    && !self.extern_fn_name_set.contains(callee)
                    && !is_pointer_identity_callee(callee)
                    && (self.private_dup_overloads.contains_key(callee)
                        || !self.hir_functions_by_name.contains_key(callee)
                            && (self.imported_function_names.contains(callee)
                                || self.function_value_globals.contains(callee)))
            },
            disjoint_cache: Default::default(),
            non_retaining_cache: Default::default(),
            external_sink_cache: Default::default(),
            out: HashSet::new(),
            out_deep: HashSet::new(),
            out_struct: Default::default(),
            escaping_agg_seen: None,
            takes: Default::default(),
            exempt: Vec::new(),
            step: 0,
            cur_step: 0,
            param_tys,
            local_tys,
            alias_origins: Default::default(),
            enum_ctor: &|ty, func| self.is_enum_variant_ctor_call(ty, func),
            is_pointer_identity_enum: &|ty| {
                registry
                    .get_type_name(ty)
                    .is_some_and(is_pointer_identity_carrier_enum)
            },
            stores: Default::default(),
            site: 0,
            cur: 0,
            site_end: Vec::new(),
            counting: false,
            param_count: mut_params.len(),
            mut_params,
            writes: Default::default(),
            owner_writes: Default::default(),
            owner_stack: Default::default(),
            owner_low: std::cell::Cell::new(usize::MAX),
            owner_pending: Default::default(),
            depth: Default::default(),
            rebind: None,
            hoisted_by_stmt,
            cur_stmt_addr: 0,
            captured_locals: HashSet::new(),
            unaliased_class_roots: HashSet::new(),
            clean_direct_class_field_takes: HashSet::new(),
            entry_copied_params,
            preplanned_callee_copies: &self.preplanned_callee_copies,
        };
        planner.plan(body);
        (planner.out, planner.out_struct, planner.out_deep)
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
                if registry.get_array_element(*fty).is_some()
                    || matches!(registry.get(*fty), Some(HirType::Dict { .. }))
                {
                    out.push(at.clone());
                } else if let Some(n) = registry.get_type_name(*fty).map(str::to_owned) {
                    if kinds.get(&n) == Some(&true) {
                        if !names.contains(&n) {
                            if let Some(HirType::Struct { fields: inner, .. }) = registry.get(*fty) {
                                names.push(n);
                                walk(registry, kinds, inner, names, at, out);
                                names.pop();
                            }
                        }
                    } else if type_holds_mutable_container(registry, kinds, *fty) {
                        out.push(at.clone());
                    }
                } else if type_holds_mutable_container(registry, kinds, *fty) {
                    out.push(at.clone());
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
    pub(super) fn compute_container_copy_module_prefix(
        hir: &crate::hir::HirModule,
        current_file: Option<&str>,
    ) -> String {
        let mut hash: u64 = 0xcbf29ce484222325;
        let mut feed = |bytes: &[u8]| {
            for &b in bytes {
                hash ^= b as u64;
                hash = hash.wrapping_mul(0x100000001b3);
            }
            hash ^= 0xff;
            hash = hash.wrapping_mul(0x100000001b3);
        };
        if let Some(name) = hir.name.as_deref() {
            feed(name.as_bytes());
        }
        if let Some(file) = current_file {
            feed(file.as_bytes());
        }
        feed(&(hir.functions.len() as u64).to_le_bytes());
        for f in hir.functions.iter().take(8) {
            feed(f.name.as_bytes());
        }
        let raw_stem = hir.name.as_deref().or(current_file).unwrap_or("mod");
        let mut stem = String::new();
        for ch in raw_stem.chars() {
            let mapped = if ch.is_ascii_alphanumeric() { ch } else { '_' };
            if mapped == '_' && stem.ends_with('_') {
                continue;
            }
            stem.push(mapped);
            if stem.len() >= 24 {
                break;
            }
        }
        let stem = stem.trim_matches('_');
        if stem.is_empty() {
            format!("m_{hash:016x}")
        } else {
            format!("m_{stem}_{hash:016x}")
        }
    }

    fn is_flat_leaf_container(&self, ty: TypeId) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        if let Some(elem_ty) = registry.get_array_element(ty) {
            return !type_holds_copyable_aggregate(registry, &self.type_value_kinds, elem_ty);
        }
        matches!(registry.get(ty), Some(HirType::Dict { .. }))
    }

    fn is_composite_container_for_outlining(&self, ty: TypeId) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        if let Some(elem_ty) = registry.get_array_element(ty) {
            return type_holds_copyable_aggregate(registry, &self.type_value_kinds, elem_ty);
        }
        if matches!(registry.get(ty), Some(HirType::Dict { .. })) {
            return false;
        }
        if let Some(inner_ty) = optional_container_inner(registry, ty) {
            return type_holds_copyable_aggregate(registry, &self.type_value_kinds, inner_ty)
                && !self.is_flat_leaf_container(inner_ty);
        }
        match registry.get(ty) {
            Some(HirType::Tuple(elem_tys)) => elem_tys.iter().any(|&t| {
                type_holds_copyable_aggregate(registry, &self.type_value_kinds, t) && !self.is_flat_leaf_container(t)
            }),
            Some(HirType::LabeledTuple(fields)) => fields.iter().any(|&(_, t)| {
                type_holds_copyable_aggregate(registry, &self.type_value_kinds, t) && !self.is_flat_leaf_container(t)
            }),
            Some(HirType::Enum { name, variants, .. }) => {
                if name == "Result" || name.starts_with("Result<") {
                    variants.iter().any(|(v_name, payload)| {
                        matches!(v_name.as_str(), "Ok" | "Err")
                            && matches!(payload.as_deref(), Some([pty]) if type_holds_copyable_aggregate(registry, &self.type_value_kinds, *pty))
                    })
                } else {
                    variants.iter().any(|(_, payload)| {
                        payload.as_ref().is_some_and(|ptys| {
                            ptys.iter()
                                .any(|&t| type_holds_copyable_aggregate(registry, &self.type_value_kinds, t))
                        })
                    })
                }
            }
            Some(HirType::Struct { .. }) => {
                self.copies_as_value_struct(ty) && !self.value_struct_array_paths(ty).is_empty()
            }
            _ => false,
        }
    }

    fn ensure_container_copy_helper(&mut self, ty: TypeId) -> String {
        if let Some(existing) = self.container_copy_helpers.get(&ty) {
            return existing.clone();
        }
        let prefix = if self.container_copy_module_prefix.is_empty() {
            "m_default"
        } else {
            self.container_copy_module_prefix.as_str()
        };
        let helper_name = format!("{prefix}__spl_copy_container_ty_{}", ty.0);
        self.container_copy_helpers.insert(ty, helper_name.clone());
        self.pending_container_copy_helpers.push((ty, helper_name.clone()));
        helper_name
    }

    pub(super) fn lower_container_copy_helper(
        &mut self,
        ty: TypeId,
        helper_name: String,
    ) -> MirLowerResult<MirFunction> {
        self.pending_struct_array_copies.clear();
        self.fresh_value_struct_regs.clear();
        self.object_token_addresses.clear();
        let mut mir_func = MirFunction::new(helper_name.clone(), TypeId::ANY, Visibility::Private);
        mir_func.module_path = self.current_module_path();
        mir_func.params.push(MirLocal {
            name: "value".to_string(),
            ty: TypeId::ANY,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        mir_func.params.push(MirLocal {
            name: "remaining_depth".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        self.begin_function(mir_func, &helper_name, false)?;

        let (value, next_depth, work_id, done_id) = self.with_func(|func, current_block| {
            let val_addr = func.new_vreg();
            let value = func.new_vreg();
            let depth_addr = func.new_vreg();
            let remaining_depth = func.new_vreg();
            let zero = func.new_vreg();
            let has_depth = func.new_vreg();
            let one = func.new_vreg();
            let next_depth = func.new_vreg();
            let work_id = func.new_block();
            let done_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: val_addr,
                local_index: 0,
            });
            block.instructions.push(MirInst::Load {
                dest: value,
                addr: val_addr,
                ty: TypeId::ANY,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: depth_addr,
                local_index: 1,
            });
            block.instructions.push(MirInst::Load {
                dest: remaining_depth,
                addr: depth_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: has_depth,
                op: BinOp::Gt,
                left: remaining_depth,
                right: zero,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: next_depth,
                op: BinOp::Sub,
                left: remaining_depth,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: has_depth,
                then_block: work_id,
                else_block: done_id,
            };
            (value, next_depth, work_id, done_id)
        })?;

        self.set_current_block(done_id)?;
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().terminator = Terminator::Return(Some(value));
        })?;

        self.set_current_block(work_id)?;
        let result = self.lower_container_copy_one_level(value, ty, next_depth)?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            if matches!(block.terminator, Terminator::Unreachable) {
                block.terminator = Terminator::Return(Some(result));
            }
        })?;

        self.end_function()
    }

    fn lower_container_copy_one_level(
        &mut self,
        value: VReg,
        ty: TypeId,
        next_depth: VReg,
    ) -> MirLowerResult<VReg> {
        let Some(registry) = self.type_registry else {
            return Ok(value);
        };
        if let Some(elem_ty) = registry.get_array_element(ty) {
            if type_holds_copyable_aggregate(registry, &self.type_value_kinds, elem_ty) {
                return self.copy_array_container_with_depth(value, ty, elem_ty, Some(next_depth));
            }
            return self.copy_stored_array(value, ty);
        }
        if matches!(registry.get(ty), Some(HirType::Dict { .. })) {
            return self.copy_stored_array(value, ty);
        }
        if let Some(inner_ty) = optional_container_inner(registry, ty) {
            if !type_holds_copyable_aggregate(registry, &self.type_value_kinds, inner_ty) {
                return Ok(value);
            }
            return self.copy_optional_container_with_depth(value, inner_ty, Some(next_depth));
        }
        match registry.get(ty).cloned() {
            Some(HirType::Tuple(elem_tys)) => {
                self.copy_tuple_container_with_depth(value, &elem_tys, Some(next_depth))
            }
            Some(HirType::LabeledTuple(fields)) => {
                let elem_tys: Vec<TypeId> = fields.into_iter().map(|(_, t)| t).collect();
                self.copy_tuple_container_with_depth(value, &elem_tys, Some(next_depth))
            }
            Some(HirType::Enum { name, variants, .. }) => {
                if name == "Result" || name.starts_with("Result<") {
                    self.copy_result_container_with_depth(value, &variants, Some(next_depth))
                } else {
                    self.copy_user_enum_container_with_depth(value, ty, &name, &variants, Some(next_depth))
                }
            }
            Some(HirType::Struct { .. }) if self.copies_as_value_struct(ty) => {
                let copied = self.copy_if_value_type(value, ty)?;
                let paths = self.value_struct_array_paths(ty);
                if !paths.is_empty() {
                    self.copy_struct_array_fields_with_depth(value, copied, ty, &paths, Some(next_depth))?;
                }
                Ok(copied)
            }
            _ => Ok(value),
        }
    }

    pub(super) fn copy_struct_array_fields(
        &mut self,
        src: VReg,
        dest: VReg,
        ty: TypeId,
        paths: &[Vec<usize>],
    ) -> MirLowerResult<()> {
        self.copy_struct_array_fields_with_depth(src, dest, ty, paths, None)
    }

    fn copy_struct_array_fields_with_depth(
        &mut self,
        src: VReg,
        dest: VReg,
        ty: TypeId,
        paths: &[Vec<usize>],
        remaining_depth_arg: Option<VReg>,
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
            let mut path_types = vec![ty];
            let mut cur = ty;
            let mut cycle_in_path = false;
            for (step_idx, idx) in path.iter().enumerate() {
                if step_idx > 0 && path_types.contains(&cur) {
                    cycle_in_path = true;
                    break;
                }
                let (Some(owner), Some(HirType::Struct { fields, .. })) =
                    (registry.get_type_name(cur), registry.get(cur))
                else {
                    break;
                };
                let Some((_, fty)) = fields.get(*idx) else {
                    break;
                };
                if step_idx > 0 {
                    path_types.push(cur);
                }
                steps.push((owner.to_owned(), (*idx as u32) * 8, *fty));
                cur = *fty;
            }
            if cycle_in_path || steps.len() != path.len() {
                continue;
            }
            let (object, field, last_owner, last_offset, last_field_ty) = self.with_func(|func, current_block| {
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
                    return (object, field, owner, byte_offset, field_type);
                }
                unreachable!("steps is non-empty")
            })?;
            let copy = self.copy_container_value_with_depth(field, last_field_ty, remaining_depth_arg)?;
            self.with_func(|func, current_block| {
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::FieldSet {
                    object,
                    owner_name: Some(last_owner),
                    owner_has_vtable: None,
                    byte_offset: last_offset,
                    field_type: last_field_ty,
                    value: copy,
                });
            })?;
        }
        self.finalize_block_jump(merge_id)?;
        self.set_current_block(merge_id)
    }

    /// Deep-copy a value container (`[T]`, `Dict`, `T?`, `Result`, container-bearing
    /// `Enum`, `Tuple`, or nested value struct) to preserve value-struct isolation.
    pub(super) fn copy_container_value_with_depth(
        &mut self,
        value: VReg,
        ty: TypeId,
        remaining_depth_arg: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let Some(registry) = self.type_registry else {
            return Ok(value);
        };
        if self.is_composite_container_for_outlining(ty) {
            let helper_name = self.ensure_container_copy_helper(ty);
            return self.with_func(|func, current_block| {
                let depth_arg = match remaining_depth_arg {
                    Some(d) => d,
                    None => {
                        let d = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::ConstInt {
                            dest: d,
                            value: 8,
                        });
                        d
                    }
                };
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(&helper_name),
                    args: vec![value, depth_arg],
                });
                dest
            });
        }
        if registry.get_array_element(ty).is_some()
            || matches!(registry.get(ty), Some(HirType::Dict { .. }))
        {
            return self.copy_stored_array(value, ty);
        }
        if let Some(inner_ty) = optional_container_inner(registry, ty) {
            if !type_holds_copyable_aggregate(registry, &self.type_value_kinds, inner_ty) {
                return Ok(value);
            }
            return self.copy_optional_container_with_depth(value, inner_ty, remaining_depth_arg);
        }
        match registry.get(ty).cloned() {
            Some(HirType::Tuple(elem_tys)) => {
                self.copy_tuple_container_with_depth(value, &elem_tys, remaining_depth_arg)
            }
            Some(HirType::LabeledTuple(fields)) => {
                let elem_tys: Vec<TypeId> = fields.into_iter().map(|(_, t)| t).collect();
                self.copy_tuple_container_with_depth(value, &elem_tys, remaining_depth_arg)
            }
            Some(HirType::Struct { .. }) if self.copies_as_value_struct(ty) => {
                self.copy_if_value_type(value, ty)
            }
            _ => Ok(value),
        }
    }

    pub(super) fn copy_array_container_with_depth(
        &mut self,
        value: VReg,
        ty: TypeId,
        elem_ty: TypeId,
        remaining_depth_arg: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let addr = self.alloc_merge_slot(value, "$arr_container_copy")?;
        let (present_id, head_id, body_id, merge_id, idx_local) = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let present_id = func.new_block();
            let head_id = func.new_block();
            let body_id = func.new_block();
            let merge_id = func.new_block();
            let idx_local = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$arr_copy_idx_{idx_local}"),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![value],
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: present_id,
                else_block: merge_id,
            };
            (present_id, head_id, body_id, merge_id, idx_local)
        })?;

        self.set_current_block(present_id)?;
        let arr_copy = self.copy_stored_array(value, ty)?;
        let len = self.with_func(|func, current_block| {
            let len = func.new_vreg();
            let idx_addr = func.new_vreg();
            let zero = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr,
                value: arr_copy,
                ty: TypeId::ANY,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(len),
                target: CallTarget::from_name("rt_array_len"),
                args: vec![arr_copy],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: idx_local,
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::Store {
                addr: idx_addr,
                value: zero,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(head_id);
            len
        })?;

        self.set_current_block(head_id)?;
        let idx = self.with_func(|func, current_block| {
            let idx_addr = func.new_vreg();
            let idx = func.new_vreg();
            let cond = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: idx_local,
            });
            block.instructions.push(MirInst::Load {
                dest: idx,
                addr: idx_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::BinOp {
                dest: cond,
                op: BinOp::Lt,
                left: idx,
                right: len,
            });
            block.terminator = Terminator::Branch {
                cond,
                then_block: body_id,
                else_block: merge_id,
            };
            idx
        })?;

        self.set_current_block(body_id)?;
        let el = self.with_func(|func, current_block| {
            let el = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(el),
                target: CallTarget::from_name("rt_array_get"),
                args: vec![arr_copy, idx],
            });
            el
        })?;
        let copied_el = self.copy_container_value_with_depth(el, elem_ty, remaining_depth_arg)?;
        self.with_func(|func, current_block| {
            let idx_addr = func.new_vreg();
            let one = func.new_vreg();
            let next_idx = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_set"),
                args: vec![arr_copy, idx, copied_el],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: idx_local,
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: next_idx,
                op: BinOp::Add,
                left: idx,
                right: one,
            });
            block.instructions.push(MirInst::Store {
                addr: idx_addr,
                value: next_idx,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Jump(head_id);
        })?;

        self.set_current_block(merge_id)?;
        self.load_merge_slot(addr)
    }

    fn alloc_merge_slot(&mut self, initial: VReg, prefix: &str) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let local_index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("{prefix}_{local_index}"),
                ty: TypeId::ANY,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: initial,
                ty: TypeId::ANY,
            });
            addr
        })
    }

    fn store_merge_slot_and_jump(&mut self, addr: VReg, value: VReg, target_block: crate::mir::BlockId) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Store {
                addr,
                value,
                ty: TypeId::ANY,
            });
        })?;
        self.finalize_block_jump(target_block)
    }

    fn load_merge_slot(&mut self, addr: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                dest,
                addr,
                ty: TypeId::ANY,
            });
            dest
        })
    }

    pub(super) fn copy_optional_container_with_depth(
        &mut self,
        value: VReg,
        inner_ty: TypeId,
        remaining_depth_arg: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let addr = self.alloc_merge_slot(value, "$opt_container_copy")?;
        let (present_id, boxed_id, flat_id, some_id, merge_id) = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let present_id = func.new_block();
            let boxed_id = func.new_block();
            let flat_id = func.new_block();
            let some_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![value],
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: present_id,
                else_block: merge_id,
            };
            (present_id, boxed_id, flat_id, some_id, merge_id)
        })?;

        self.set_current_block(present_id)?;
        self.with_func(|func, current_block| {
            let eid = func.new_vreg();
            let one = func.new_vreg();
            let is_opt_enum = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(eid),
                target: CallTarget::from_name("rt_enum_id"),
                args: vec![value],
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: is_opt_enum,
                op: BinOp::Eq,
                left: eid,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: is_opt_enum,
                then_block: boxed_id,
                else_block: flat_id,
            };
        })?;

        self.set_current_block(flat_id)?;
        let flat_copy = self.copy_container_value_with_depth(value, inner_ty, remaining_depth_arg)?;
        self.store_merge_slot_and_jump(addr, flat_copy, merge_id)?;

        self.set_current_block(boxed_id)?;
        let some_disc = simple_runtime::value::hash_variant_discriminant("Some") as i64;
        self.with_func(|func, current_block| {
            let disc = func.new_vreg();
            let expected = func.new_vreg();
            let is_some_var = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::EnumDiscriminant { dest: disc, value });
            block.instructions.push(MirInst::ConstInt {
                dest: expected,
                value: some_disc,
            });
            block.instructions.push(MirInst::BinOp {
                dest: is_some_var,
                op: BinOp::Eq,
                left: disc,
                right: expected,
            });
            block.terminator = Terminator::Branch {
                cond: is_some_var,
                then_block: some_id,
                else_block: merge_id,
            };
        })?;

        self.set_current_block(some_id)?;
        let payload = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::EnumPayload { dest, value });
            dest
        })?;
        let copied_payload = self.copy_container_value_with_depth(payload, inner_ty, remaining_depth_arg)?;
        let wrapped = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::OptionSome {
                dest,
                value: copied_payload,
            });
            dest
        })?;
        self.store_merge_slot_and_jump(addr, wrapped, merge_id)?;

        self.set_current_block(merge_id)?;
        self.load_merge_slot(addr)
    }

    fn copy_tuple_container_with_depth(
        &mut self,
        value: VReg,
        elem_tys: &[TypeId],
        remaining_depth_arg: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let Some(registry) = self.type_registry else {
            return Ok(value);
        };
        if elem_tys.is_empty()
            || !elem_tys
                .iter()
                .any(|t| type_holds_copyable_aggregate(registry, &self.type_value_kinds, *t))
        {
            return Ok(value);
        }
        let addr = self.alloc_merge_slot(value, "$tup_container_copy")?;
        let (present_id, merge_id) = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let present_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![value],
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: present_id,
                else_block: merge_id,
            };
            (present_id, merge_id)
        })?;

        self.set_current_block(present_id)?;
        let new_tup = self.with_func(|func, current_block| {
            let len_reg = func.new_vreg();
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: len_reg,
                value: elem_tys.len() as i64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_tuple_new"),
                args: vec![len_reg],
            });
            dest
        })?;

        for (i, &elem_ty) in elem_tys.iter().enumerate() {
            let (idx_reg, raw_elem) = self.with_func(|func, current_block| {
                let idx_reg = func.new_vreg();
                let elem = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: idx_reg,
                    value: i as i64,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(elem),
                    target: CallTarget::from_name("rt_tuple_get"),
                    args: vec![value, idx_reg],
                });
                (idx_reg, elem)
            })?;
            let needs_copy = self
                .type_registry
                .is_some_and(|r| type_holds_copyable_aggregate(r, &self.type_value_kinds, elem_ty));
            let stored = if needs_copy {
                self.copy_container_value_with_depth(raw_elem, elem_ty, remaining_depth_arg)?
            } else {
                raw_elem
            };
            self.with_func(|func, current_block| {
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_tuple_set"),
                    args: vec![new_tup, idx_reg, stored],
                });
            })?;
        }
        self.store_merge_slot_and_jump(addr, new_tup, merge_id)?;
        self.set_current_block(merge_id)?;
        self.load_merge_slot(addr)
    }

    pub(super) fn copy_result_container_with_depth(
        &mut self,
        value: VReg,
        variants: &[(String, Option<Vec<TypeId>>)],
        remaining_depth_arg: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let Some(registry) = self.type_registry else {
            return Ok(value);
        };
        let mut active: Vec<(&str, i64, TypeId, bool)> = Vec::new();
        for (v_name, payload) in variants {
            let Some([pty]) = payload.as_deref() else {
                continue;
            };
            if !type_holds_mutable_container(registry, &self.type_value_kinds, *pty)
                && !self.copies_as_value_struct(*pty)
            {
                continue;
            }
            if matches!(v_name.as_str(), "Ok" | "Err") {
                active.push((
                    v_name.as_str(),
                    simple_runtime::value::hash_variant_discriminant(v_name) as i64,
                    *pty,
                    v_name == "Ok",
                ));
            }
        }
        if active.is_empty() {
            return Ok(value);
        }
        let addr = self.alloc_merge_slot(value, "$res_container_copy")?;
        let (present_id, check_id, merge_id) = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let present_id = func.new_block();
            let check_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![value],
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: present_id,
                else_block: merge_id,
            };
            (present_id, check_id, merge_id)
        })?;
        self.set_current_block(present_id)?;
        let (eid, check2_id) = self.with_func(|func, current_block| {
            let eid = func.new_vreg();
            let zero = func.new_vreg();
            let is_res0 = func.new_vreg();
            let check2_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(eid),
                target: CallTarget::from_name("rt_enum_id"),
                args: vec![value],
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: is_res0,
                op: BinOp::Eq,
                left: eid,
                right: zero,
            });
            block.terminator = Terminator::Branch {
                cond: is_res0,
                then_block: check_id,
                else_block: check2_id,
            };
            (eid, check2_id)
        })?;
        self.set_current_block(check2_id)?;
        self.with_func(|func, current_block| {
            let two = func.new_vreg();
            let is_res2 = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: two, value: 2 });
            block.instructions.push(MirInst::BinOp {
                dest: is_res2,
                op: BinOp::Eq,
                left: eid,
                right: two,
            });
            block.terminator = Terminator::Branch {
                cond: is_res2,
                then_block: check_id,
                else_block: merge_id,
            };
        })?;

        self.set_current_block(check_id)?;
        let disc = self.with_func(|func, current_block| {
            let d = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::EnumDiscriminant { dest: d, value });
            d
        })?;
        for (idx, (_, v_disc, pty, is_ok)) in active.iter().enumerate() {
            let is_last = idx + 1 == active.len();
            let (match_id, next_id) = self.with_func(|func, current_block| {
                let expected = func.new_vreg();
                let cond = func.new_vreg();
                let match_id = func.new_block();
                let next_id = if is_last { merge_id } else { func.new_block() };
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: expected,
                    value: *v_disc,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: cond,
                    op: BinOp::Eq,
                    left: disc,
                    right: expected,
                });
                block.terminator = Terminator::Branch {
                    cond,
                    then_block: match_id,
                    else_block: next_id,
                };
                (match_id, next_id)
            })?;
            self.set_current_block(match_id)?;
            let payload = self.with_func(|func, current_block| {
                let p = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::EnumPayload { dest: p, value });
                p
            })?;
            let copied = self.copy_container_value_with_depth(payload, *pty, remaining_depth_arg)?;
            let wrapped = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let inst = if *is_ok {
                    MirInst::ResultOk { dest, value: copied }
                } else {
                    MirInst::ResultErr { dest, value: copied }
                };
                func.block_mut(current_block).unwrap().instructions.push(inst);
                dest
            })?;
            self.store_merge_slot_and_jump(addr, wrapped, merge_id)?;
            if !is_last {
                self.set_current_block(next_id)?;
            }
        }
        self.set_current_block(merge_id)?;
        self.load_merge_slot(addr)
    }

    fn copy_user_enum_container_with_depth(
        &mut self,
        value: VReg,
        ty: TypeId,
        enum_name: &str,
        variants: &[(String, Option<Vec<TypeId>>)],
        remaining_depth_arg: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let Some(registry) = self.type_registry else {
            return Ok(value);
        };
        let mut active: Vec<(String, u32, Vec<TypeId>)> = Vec::new();
        for (v_name, payload) in variants {
            let Some(ptys) = payload else {
                continue;
            };
            if ptys
                .iter()
                .any(|t| type_holds_copyable_aggregate(registry, &self.type_value_kinds, *t))
            {
                let v_disc = self.owned_variant_discriminant(enum_name, v_name, ty);
                active.push((v_name.clone(), v_disc, ptys.clone()));
            }
        }
        if active.is_empty() {
            return Ok(value);
        }
        let runtime_enum_name = self.canonical_enum_runtime_name(enum_name);
        let addr = self.alloc_merge_slot(value, "$enum_container_copy")?;
        let (present_id, check_id, merge_id) = self.with_func(|func, current_block| {
            let present = func.new_vreg();
            let present_id = func.new_block();
            let check_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(present),
                target: CallTarget::from_name("rt_is_some"),
                args: vec![value],
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: present_id,
                else_block: merge_id,
            };
            (present_id, check_id, merge_id)
        })?;
        self.set_current_block(present_id)?;
        self.with_func(|func, current_block| {
            let eid = func.new_vreg();
            let neg_one = func.new_vreg();
            let is_enum = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(eid),
                target: CallTarget::from_name("rt_enum_id"),
                args: vec![value],
            });
            block.instructions.push(MirInst::ConstInt {
                dest: neg_one,
                value: -1,
            });
            block.instructions.push(MirInst::BinOp {
                dest: is_enum,
                op: BinOp::NotEq,
                left: eid,
                right: neg_one,
            });
            block.terminator = Terminator::Branch {
                cond: is_enum,
                then_block: check_id,
                else_block: merge_id,
            };
        })?;

        self.set_current_block(check_id)?;
        let disc = self.with_func(|func, current_block| {
            let d = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::EnumDiscriminant { dest: d, value });
            d
        })?;
        for (idx, (v_name, v_disc, ptys)) in active.iter().enumerate() {
            let is_last = idx + 1 == active.len();
            let (match_id, next_id) = self.with_func(|func, current_block| {
                let expected = func.new_vreg();
                let cond = func.new_vreg();
                let match_id = func.new_block();
                let next_id = if is_last { merge_id } else { func.new_block() };
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: expected,
                    value: *v_disc as i64,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: cond,
                    op: BinOp::Eq,
                    left: disc,
                    right: expected,
                });
                block.terminator = Terminator::Branch {
                    cond,
                    then_block: match_id,
                    else_block: next_id,
                };
                (match_id, next_id)
            })?;
            self.set_current_block(match_id)?;
            let payload = self.with_func(|func, current_block| {
                let p = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::EnumPayload { dest: p, value });
                p
            })?;
            let new_payload = if ptys.len() == 1 {
                self.copy_container_value_with_depth(payload, ptys[0], remaining_depth_arg)?
            } else {
                let arr_copy = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_array_copy"),
                        args: vec![payload],
                    });
                    dest
                })?;
                for (i, &pty) in ptys.iter().enumerate() {
                    let needs = self
                        .type_registry
                        .is_some_and(|r| type_holds_copyable_aggregate(r, &self.type_value_kinds, pty));
                    if !needs {
                        continue;
                    }
                    let (idx_reg, el) = self.with_func(|func, current_block| {
                        let idx_reg = func.new_vreg();
                        let el = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::ConstInt {
                            dest: idx_reg,
                            value: i as i64,
                        });
                        block.instructions.push(MirInst::Call {
                            dest: Some(el),
                            target: CallTarget::from_name("rt_array_get"),
                            args: vec![arr_copy, idx_reg],
                        });
                        (idx_reg, el)
                    })?;
                    let cel = self.copy_container_value_with_depth(el, pty, remaining_depth_arg)?;
                    self.with_func(|func, current_block| {
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name("rt_array_set"),
                            args: vec![arr_copy, idx_reg, cel],
                        });
                    })?;
                }
                arr_copy
            };
            let wrapped = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::EnumWith {
                    dest,
                    enum_name: runtime_enum_name.clone(),
                    variant_name: v_name.clone(),
                    discriminant: *v_disc,
                    payload: new_payload,
                });
                dest
            })?;
            self.store_merge_slot_and_jump(addr, wrapped, merge_id)?;
            if !is_last {
                self.set_current_block(next_id)?;
            }
        }
        self.set_current_block(merge_id)?;
        self.load_merge_slot(addr)
    }

    /// `rt_array_copy` or `rt_dict_copy` of a stored container planned above.
    pub(super) fn copy_stored_array(&mut self, value: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        let is_dict = self
            .type_registry
            .is_some_and(|r| matches!(r.get(ty), Some(HirType::Dict { .. })));
        let target_name = if is_dict { "rt_dict_copy" } else { "rt_array_copy" };
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name(target_name),
                args: vec![value],
            });
            dest
        })
    }
}

pub(super) fn optional_container_inner(registry: &crate::hir::TypeRegistry, ty: TypeId) -> Option<TypeId> {
    if let Some(inner) = registry.optional_inner(ty) {
        return Some(inner);
    }
    if let Some(HirType::Enum { name, variants, .. }) = registry.get(ty) {
        if name == "Option" || name.starts_with("Option<") {
            return variants.iter().find_map(|(v, p)| match (v.as_str(), p) {
                ("Some", Some(ps)) if ps.len() == 1 => Some(ps[0]),
                _ => None,
            });
        }
    }
    None
}

/// `mut p` and `p: &mut T` are the caller's own value, so an argument for them is
/// never copied: the callee's writes would go to the copy.
fn is_alias_param(registry: &crate::hir::TypeRegistry, p: &crate::hir::LocalVar) -> bool {
    p.is_mutable()
        || matches!(
            registry.get(p.ty),
            Some(HirType::Pointer {
                kind: crate::hir::PointerKind::BorrowMut,
                ..
            })
        )
}

pub(super) fn type_holds_copyable_aggregate(
    registry: &crate::hir::TypeRegistry,
    kinds: &std::collections::HashMap<String, bool>,
    ty: TypeId,
) -> bool {
    fn walk(
        registry: &crate::hir::TypeRegistry,
        kinds: &std::collections::HashMap<String, bool>,
        ty: TypeId,
        visited: &mut HashSet<TypeId>,
    ) -> bool {
        if !visited.insert(ty) {
            return false;
        }
        if let Some(inner) = optional_container_inner(registry, ty) {
            return walk(registry, kinds, inner, visited);
        }
        match registry.get(ty) {
            Some(HirType::Array { .. } | HirType::Dict { .. }) => true,
            Some(HirType::Struct { name, fields, .. }) => {
                kinds.get(name) == Some(&true) && !fields.is_empty()
            }
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .flat_map(|(_, p)| p.iter().flatten())
                .any(|t| walk(registry, kinds, *t, visited)),
            Some(HirType::Tuple(ts) | HirType::Union { variants: ts }) => {
                ts.iter().any(|t| walk(registry, kinds, *t, visited))
            }
            Some(HirType::LabeledTuple(ts)) => ts.iter().any(|(_, t)| walk(registry, kinds, *t, visited)),
            _ => false,
        }
    }
    walk(registry, kinds, ty, &mut HashSet::new())
}

fn is_direct_place(e: &HirExpr) -> bool {
    match &e.kind {
        HirExprKind::Local(_)
        | HirExprKind::Global(_)
        | HirExprKind::FieldAccess { .. }
        | HirExprKind::Index { .. } => true,
        HirExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            is_direct_place(then_branch)
                || else_branch.as_deref().is_some_and(is_direct_place)
        }
        HirExprKind::LetIn { body, .. } => is_direct_place(body),
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts
            .last()
            .is_some_and(|stmt| matches!(stmt, HirStmt::Expr(expr) if is_direct_place(expr))),
        HirExprKind::ContractOld(inner) => is_direct_place(inner),
        _ => false,
    }
}

pub(super) fn type_holds_mutable_container(
    registry: &crate::hir::TypeRegistry,
    kinds: &std::collections::HashMap<String, bool>,
    ty: TypeId,
) -> bool {
    fn walk(
        registry: &crate::hir::TypeRegistry,
        kinds: &std::collections::HashMap<String, bool>,
        ty: TypeId,
        visited: &mut HashSet<TypeId>,
    ) -> bool {
        if !visited.insert(ty) {
            return false;
        }
        if let Some(inner) = optional_container_inner(registry, ty) {
            return walk(registry, kinds, inner, visited);
        }
        match registry.get(ty) {
            Some(HirType::Array { .. } | HirType::Dict { .. }) => true,
            Some(HirType::Struct { name, fields, .. }) => {
                kinds.get(name) == Some(&true) && fields.iter().any(|(_, t)| walk(registry, kinds, *t, visited))
            }
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .flat_map(|(_, p)| p.iter().flatten())
                .any(|t| walk(registry, kinds, *t, visited)),
            Some(HirType::Tuple(ts) | HirType::Union { variants: ts }) => {
                ts.iter().any(|t| walk(registry, kinds, *t, visited))
            }
            Some(HirType::LabeledTuple(ts)) => ts.iter().any(|(_, t)| walk(registry, kinds, *t, visited)),
            _ => false,
        }
    }
    walk(registry, kinds, ty, &mut HashSet::new())
}

/// Source place of an `if val` / `match` / `.unwrap()` container-extraction expression.
fn extracted_container_place(v: &HirExpr) -> Option<&HirExpr> {
    match &v.kind {
        HirExprKind::BuiltinCall { name, args }
            if matches!(name.as_str(), "rt_enum_payload" | "rt_unwrap_or_self" | "rt_unwrap_or_trap")
                && args.len() == 1 =>
        {
            if name == "rt_unwrap_or_trap" && place_pats(&args[0]).is_none() {
                None
            } else {
                Some(&args[0])
            }
        }
        HirExprKind::BuiltinCall { name, args } if name == "rt_tuple_get" && args.len() == 2 => Some(&args[0]),
        HirExprKind::If {
            then_branch,
            else_branch,
            ..
        } => extracted_container_place(then_branch)
            .or_else(|| else_branch.as_deref().and_then(extracted_container_place)),
        HirExprKind::LetIn {
            local_idx,
            value,
            body,
        } => {
            let inner = extracted_container_place(body)?;
            match &inner.kind {
                HirExprKind::Local(id) if id == local_idx => Some(value),
                _ => Some(inner),
            }
        }
        HirExprKind::MethodCall {
            receiver, method, ..
        } if matches!(method.as_str(), "unwrap" | "unwrap_or" | "unwrap_or_else") => Some(receiver),
        _ => None,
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
pub(super) fn holds_no_buffer(registry: &crate::hir::TypeRegistry, ty: TypeId, depth: usize) -> bool {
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
        Some(HirType::LabeledTuple(ts)) => all(ts.iter().map(|(_, t)| *t).collect()),
        Some(HirType::Union { variants }) => all(variants.clone()),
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

/// `SIMPLE_SEED_COPY_MOVE=1` turns on the two move rules below (`x = f(.., x, ..)`
/// planned as `val t = f(.., x, ..); x = t`, and an exact array-`push` holder);
/// unset or any other value keeps the previous planner. Read once per process.
fn copy_move_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("SIMPLE_SEED_COPY_MOVE").as_deref() == Ok("1"))
}

/// The fresh `t` of `x = f(.., x, ..)` planned as `val t = f(.., x, ..); x = t`.
/// No real local has this index.
const REBIND_TEMP: usize = usize::MAX - 1;

/// Synthetic holder representing an external mutable survivor sink (module global,
/// caller-visible collection/class field, or `mut` parameter).
const EXTERNAL_SINK_HOLDER: usize = usize::MAX - 2;

/// `x = f(.., x, ..)` / `x = recv.m(.., x, ..)`: the local `x` is passed whole
/// as an argument of the call it is reassigned from.
fn self_reassign_call(target: &HirExpr, value: &HirExpr) -> Option<usize> {
    let HirExprKind::Local(x) = target.kind else {
        return None;
    };
    let args = match &value.kind {
        HirExprKind::Call { args, .. } | HirExprKind::MethodCall { args, .. } => args,
        _ => return None,
    };
    args.iter().any(|a| is_local(a, x)).then_some(x)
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
fn holder_names(
    h: usize,
    slot: &[Pat],
    rest: &[HirStmt],
    frames: &[Frame<'_>],
    ia: &dyn Fn(TypeId) -> bool,
) -> Option<Vec<(usize, Vec<Pat>)>> {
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
    fn held(v: &HirExpr, set: &Set, ia: &dyn Fn(TypeId) -> bool) -> Vec<Vec<Pat>> {
        let mut out = held_raw(v, set, ia);
        let mut uniq = HashSet::new();
        out.retain(|p| uniq.insert(p.clone()));
        out
    }
    fn held_raw(v: &HirExpr, set: &Set, ia: &dyn Fn(TypeId) -> bool) -> Vec<Vec<Pat>> {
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
                .flat_map(|(i, f)| held(f, set, ia).into_iter().map(move |p| prepend(Pat::Field(i), &p)))
                .collect(),
            HirExprKind::Array(items) => items
                .iter()
                .flat_map(|f| held(f, set, ia).into_iter().map(|p| prepend(Pat::Index, &p)))
                .collect(),
            HirExprKind::Dict(pairs) => pairs
                .iter()
                .flat_map(|(_, f)| held(f, set, ia).into_iter().map(|p| prepend(Pat::Any, &p)))
                .collect(),
            HirExprKind::Call { func, args } if is_wrap_ctor(func) => args
                .iter()
                .flat_map(|f| held(f, set, ia).into_iter().map(|p| prepend(Pat::Any, &p)))
                .collect(),
            HirExprKind::Tuple(items) => items
                .iter()
                .flat_map(|f| held(f, set, ia).into_iter().map(|p| prepend(Pat::Any, &p)))
                .collect(),
            HirExprKind::BuiltinCall { name, args }
                if matches!(
                    name.as_str(),
                    "rt_enum_payload" | "rt_unwrap_or_self" | "rt_unwrap_or_trap" | "rt_tuple_get"
                ) && !args.is_empty() =>
            {
                held(&args[0], set, ia)
                    .into_iter()
                    .map(|p| if p.is_empty() { p } else { p[1..].to_vec() })
                    .collect()
            }
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut out = held_raw(then_branch, set, ia);
                if let Some(eb) = else_branch {
                    out.extend(held_raw(eb, set, ia));
                }
                out
            }
            HirExprKind::LetIn {
                local_idx,
                value,
                body,
            } => {
                let extra = held(value, set, ia);
                if extra.is_empty() {
                    held_raw(body, set, ia)
                } else {
                    let mut extended = set.clone();
                    for p in extra {
                        if !extended.iter().any(|(x, s)| x == local_idx && s == &p) {
                            extended.push((*local_idx, p));
                        }
                    }
                    held_raw(body, &extended, ia)
                }
            }
            HirExprKind::MethodCall {
                receiver, method, ..
            } if matches!(method.as_str(), "unwrap" | "unwrap_or" | "unwrap_or_else") => held(receiver, set, ia)
                .into_iter()
                .map(|p| if p.is_empty() { p } else { p[1..].to_vec() })
                .collect(),
            // `xs.push(v)` on an array is `xs` with `v` as an element: what `xs`
            // holds stays at its own path, `v` goes one element down. The
            // generic call rule (`[Any] ++ p` as well) grew `xs = xs.push(v)`
            // in a loop by one step per round until the set was dropped, and
            // every such store was copied (`funcs = funcs.push(f)` in
            // mir_module_functions_sorted: one whole MirFunction per function).
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if method == "push" && args.len() == 1 && copy_move_enabled() && ia(receiver.ty) => {
                let mut out = held(receiver, set, ia);
                out.extend(held(&args[0], set, ia).into_iter().map(|p| prepend(Pat::Index, &p)));
                out
            }
            HirExprKind::Call { args, .. } => args
                .iter()
                .flat_map(|a| held(a, set, ia))
                .flat_map(|p| [prepend(Pat::Any, &p), p])
                .collect(),
            HirExprKind::MethodCall { receiver, args, .. } => std::iter::once(&**receiver)
                .chain(args.iter())
                .flat_map(|a| held(a, set, ia))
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
    fn walk_expr_pushes(
        e: &HirExpr,
        set: &mut Set,
        seen: &mut HashSet<(usize, Vec<Pat>)>,
        ia: &dyn Fn(TypeId) -> bool,
    ) {
        if set.len() > MAX_HOLDER_NAMES {
            return;
        }
        if let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        {
            if ia(receiver.ty) && matches!(method.as_str(), "push" | "append" | "insert" | "unshift") {
                if let HirExprKind::Local(n) = receiver.kind {
                    let mut pushed = Vec::new();
                    for a in args {
                        for p in held(a, set, ia) {
                            pushed.push(prepend(Pat::Index, &p));
                        }
                    }
                    add(set, seen, n, pushed);
                }
            }
        }
        if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
            walk(stmts, set, seen, ia);
            return;
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            walk_expr_pushes(c, set, seen, ia);
        }
    }
    fn walk(list: &[HirStmt], set: &mut Set, seen: &mut HashSet<(usize, Vec<Pat>)>, ia: &dyn Fn(TypeId) -> bool) {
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
                    let slots = held(v, set, ia);
                    add(set, seen, *local_index, slots);
                }
                HirStmt::Assign { target, value } => {
                    if let HirExprKind::Local(n) = target.kind {
                        let slots = held(value, set, ia);
                        add(set, seen, n, slots);
                    }
                }
                _ => {}
            }
            for e in stmt_direct_exprs(s) {
                walk_expr_pushes(e, set, seen, ia);
            }
            for l in child_stmt_lists(s) {
                walk(l, set, seen, ia);
            }
        }
    }
    if h == EXTERNAL_SINK_HOLDER {
        return None;
    }
    let mut set: Set = vec![(h, slot.to_vec())];
    let mut seen: HashSet<(usize, Vec<Pat>)> = set.iter().cloned().collect();
    loop {
        let before = set.len();
        walk(rest, &mut set, &mut seen, ia);
        for f in frames {
            walk(f.rest, &mut set, &mut seen, ia);
            if let Some(b) = f.loop_body {
                walk(b, &mut set, &mut seen, ia);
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
pub(super) fn is_wrap_ctor(func: &HirExpr) -> bool {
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
/// index-store target. Field stores already copy (`lowering_stmt.rs`, arrays and dicts).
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

fn stmt_mentions_global(stmt: &HirStmt, name: &str) -> bool {
    stmt_direct_exprs(stmt).into_iter().any(|e| expr_mentions_global(e, name))
        || child_stmt_lists(stmt)
            .into_iter()
            .any(|l| l.iter().any(|s| stmt_mentions_global(s, name)))
}

fn expr_mentions_global(e: &HirExpr, name: &str) -> bool {
    if matches!(&e.kind, HirExprKind::Global(g) if g == name) {
        return true;
    }
    if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
        return stmts.iter().any(|s| stmt_mentions_global(s, name));
    }
    let mut children = Vec::new();
    expr_children(e, &mut children);
    children.into_iter().any(|c| expr_mentions_global(c, name))
}

fn is_builtin_early_method(method: &str) -> bool {
    matches!(
        method,
        "get"
            | "get_or"
            | "contains"
            | "has"
            | "has_key"
            | "contains_key"
            | "insert"
            | "push"
            | "append"
            | "unshift"
            | "index_of"
            | "last_index_of"
            | "reduce"
            | "fold"
            | "merge"
            | "concat"
            | "extend"
            | "take"
            | "skip"
            | "drop"
            | "count"
            | "appended"
            | "prepended"
            | "set"
            | "sum"
            | "max"
            | "min"
            | "entries"
            | "items"
            | "copy"
            | "clone"
            | "unique"
            | "sorted"
            | "reversed"
            | "unwrap"
            | "unwrap_or"
            | "unwrap_or_else"
            | "is_some"
            | "is_none"
            | "is_ok"
            | "is_err"
    )
}

/// `body` returns only freshly constructed `StructInit` values (so a getter
/// call cannot alias any receiver or argument).
fn method_body_returns_fresh(body: &[HirStmt]) -> bool {
    fn expr_fresh(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::StructInit { .. } => true,
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => expr_fresh(then_branch) && else_branch.as_deref().is_some_and(expr_fresh),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                method_body_returns_fresh(stmts)
            }
            _ => false,
        }
    }
    let Some(last) = body.last() else {
        return false;
    };
    body[..body.len() - 1].iter().all(|s| match s {
        HirStmt::Return(Some(v)) => expr_fresh(v),
        HirStmt::Return(None) => false,
        _ => child_stmt_lists(s).into_iter().all(|l| l.is_empty()),
    }) && match last {
        HirStmt::Expr(v) | HirStmt::Return(Some(v)) => expr_fresh(v),
        _ => false,
    }
}

/// If `body` directly returns a field chain rooted at `me` (`self.v`), returns
/// the `Pat` steps below `self`.
fn single_returned_field_place(body: &[HirStmt], me: usize) -> Option<Vec<Pat>> {
    let [HirStmt::Expr(result) | HirStmt::Return(Some(result))] = body else {
        return None;
    };
    let (r, pats) = place_pats(result)?;
    (r == me && !pats.is_empty()).then_some(pats)
}

/// `stmt` may leave the enclosing list early (`return`, a `break` /
/// `continue` not inside a loop of the list itself). `in_loop`: `stmt` is
/// inside such a loop.
fn stmt_may_exit(stmt: &HirStmt, in_loop: bool) -> bool {
    fn expr_may_exit(e: &HirExpr, in_loop: bool) -> bool {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(|s| stmt_may_exit(s, in_loop))
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children.into_iter().any(|c| expr_may_exit(c, in_loop))
            }
        }
    }
    let inner = in_loop || matches!(stmt, HirStmt::While { .. } | HirStmt::For { .. } | HirStmt::Loop { .. });
    matches!(stmt, HirStmt::Return(_))
        || (!in_loop && matches!(stmt, HirStmt::Break | HirStmt::Continue))
        || stmt_direct_exprs(stmt).into_iter().any(|e| expr_may_exit(e, in_loop))
        || child_stmt_lists(stmt)
            .into_iter()
            .any(|l| l.iter().any(|s| stmt_may_exit(s, inner)))
}

/// Collect every local index captured by a closure, generator, future, or
/// actor anywhere in `body`.
/// Class-typed locals (`is_ref`) proven to be the sole, uncaptured, never-rebound
/// handle to their class type throughout `body`, appearing only as direct
/// `FieldAccess` receivers (never passed to calls, never method receivers, and
/// no global, other local/param, closure, trait, mixin, pointer, generic
/// template, or non-empty expression can alias that class).
fn collect_unaliased_class_roots(
    body: &[HirStmt],
    param_tys: &[TypeId],
    local_tys: &[TypeId],
    captured_locals: &HashSet<usize>,
    is_ref: &dyn Fn(TypeId) -> bool,
    may_alias_class: &dyn Fn(TypeId, TypeId) -> bool,
    global_may_alias_class: &dyn Fn(TypeId) -> bool,
) -> HashSet<usize> {
    let all_tys: Vec<TypeId> = param_tys.iter().copied().chain(local_tys.iter().copied()).collect();
    let mut candidates: Vec<(usize, TypeId)> = Vec::new();
    for (r, &c) in all_tys.iter().enumerate() {
        if c == TypeId::ANY || !c.is_known() || !is_ref(c) || global_may_alias_class(c) || captured_locals.contains(&r) {
            continue;
        }
        let other_may_alias = all_tys
            .iter()
            .enumerate()
            .any(|(j, &ty)| j != r && may_alias_class(ty, c));
        if !other_may_alias {
            candidates.push((r, c));
        }
    }
    if candidates.is_empty() {
        return HashSet::new();
    }

    fn scan_expr(
        e: &HirExpr,
        is_field_receiver: bool,
        candidates: &mut Vec<(usize, TypeId)>,
        may_alias_class: &dyn Fn(TypeId, TypeId) -> bool,
    ) {
        if candidates.is_empty() {
            return;
        }
        match &e.kind {
            HirExprKind::Local(idx) => {
                if !is_field_receiver {
                    candidates.retain(|&(r, _)| r != *idx);
                }
                return;
            }
            HirExprKind::FieldAccess { receiver, .. } => {
                candidates.retain(|&(_, c)| !may_alias_class(e.ty, c));
                scan_expr(receiver, true, candidates, may_alias_class);
                return;
            }
            HirExprKind::Array(items) if items.is_empty() => return,
            HirExprKind::Dict(pairs) if pairs.is_empty() => return,
            HirExprKind::Call { func, args } if matches!(func.kind, HirExprKind::Global(_)) => {
                // Static callee `Global(fn_name)` carries `HirType::Function`;
                // check the call's return type and every argument, not `func.ty`.
                candidates.retain(|&(_, c)| !may_alias_class(e.ty, c));
                for a in args {
                    scan_expr(a, false, candidates, may_alias_class);
                }
                return;
            }
            _ => {}
        }
        candidates.retain(|&(_, c)| !may_alias_class(e.ty, c));
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                for s in stmts {
                    scan_stmt(s, candidates, may_alias_class);
                }
            }
            HirExprKind::Lambda { body, .. }
            | HirExprKind::GeneratorCreate { body }
            | HirExprKind::FutureCreate { body }
            | HirExprKind::ActorSpawn { body } => {
                scan_expr(body, false, candidates, may_alias_class);
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for child in children {
                    scan_expr(child, false, candidates, may_alias_class);
                }
            }
        }
    }

    fn scan_stmt(
        s: &HirStmt,
        candidates: &mut Vec<(usize, TypeId)>,
        may_alias_class: &dyn Fn(TypeId, TypeId) -> bool,
    ) {
        if candidates.is_empty() {
            return;
        }
        match s {
            HirStmt::Let { local_index, .. } => {
                candidates.retain(|&(r, _)| r != *local_index);
            }
            HirStmt::Assign { target, .. } => {
                if let HirExprKind::Local(t) = target.kind {
                    candidates.retain(|&(r, _)| r != t);
                }
            }
            _ => {}
        }
        for e in stmt_direct_exprs(s) {
            scan_expr(e, false, candidates, may_alias_class);
        }
        for list in child_stmt_lists(s) {
            for cs in list {
                scan_stmt(cs, candidates, may_alias_class);
            }
        }
    }

    for s in body {
        scan_stmt(s, &mut candidates, may_alias_class);
    }
    candidates.into_iter().map(|(r, _)| r).collect()
}

/// Collect addresses of direct local field-take statements (`b = r.f` immediately
/// followed by `r.f = []`, `b != r`, `r` in `unaliased_class_roots`) that are NOT
/// inside any loop and whose execution prefix before the take executes no non-pure
/// calls/closures/unsafe blocks/defers and never reads or escapes `r.f` non-scalarly.
fn collect_clean_direct_class_field_takes(
    body: &[HirStmt],
    unaliased_class_roots: &HashSet<usize>,
    param_count: usize,
    captured_locals: &HashSet<usize>,
    is_array: &dyn Fn(TypeId) -> bool,
    has_inject_ctor: &dyn Fn(TypeId) -> bool,
) -> HashSet<usize> {
    if unaliased_class_roots.is_empty() {
        return HashSet::new();
    }

    fn find_candidates(
        stmts: &[HirStmt],
        unaliased_class_roots: &HashSet<usize>,
        param_count: usize,
        captured_locals: &HashSet<usize>,
        out: &mut Vec<(usize, usize, usize)>,
    ) {
        for (i, stmt) in stmts.iter().enumerate() {
            if let (
                HirStmt::Assign { target, value },
                Some(HirStmt::Assign {
                    target: next_target,
                    value: next_val,
                }),
            ) = (stmt, stmts.get(i + 1))
            {
                if let (
                    HirExprKind::Local(b),
                    HirExprKind::FieldAccess {
                        receiver,
                        field_index,
                    },
                    HirExprKind::FieldAccess {
                        receiver: nr,
                        field_index: nf,
                    },
                    HirExprKind::Array(items),
                ) = (&target.kind, &value.kind, &next_target.kind, &next_val.kind)
                {
                    if let (HirExprKind::Local(r), HirExprKind::Local(nq)) = (&receiver.kind, &nr.kind) {
                        if *b != *r
                            && *b >= param_count
                            && !captured_locals.contains(b)
                            && *r == *nq
                            && *nf == *field_index
                            && items.is_empty()
                            && unaliased_class_roots.contains(r)
                        {
                            out.push((stmt as *const HirStmt as usize, *r, *field_index));
                        }
                    }
                }
            }
            // Only descend into `If` branches (never loops or defers).
            if let HirStmt::If {
                then_block,
                else_block,
                ..
            } = stmt
            {
                find_candidates(then_block, unaliased_class_roots, param_count, captured_locals, out);
                if let Some(eb) = else_block {
                    find_candidates(eb, unaliased_class_roots, param_count, captured_locals, out);
                }
            }
        }
    }

    fn stmt_list_contains(stmts: &[HirStmt], target_addr: usize) -> bool {
        for s in stmts {
            if (s as *const HirStmt as usize) == target_addr {
                return true;
            }
            for child in child_stmt_lists(s) {
                if stmt_list_contains(child, target_addr) {
                    return true;
                }
            }
        }
        false
    }

    fn is_target_field(e: &HirExpr, r: usize, field_index: usize) -> bool {
        matches!(
            &e.kind,
            HirExprKind::FieldAccess {
                receiver,
                field_index: f,
            } if *f == field_index && matches!(receiver.kind, HirExprKind::Local(q) if q == r)
        )
    }

    fn expr_prefix_clean(
        e: &HirExpr,
        r: usize,
        field_index: usize,
        is_array: &dyn Fn(TypeId) -> bool,
        has_inject_ctor: &dyn Fn(TypeId) -> bool,
    ) -> bool {
        match &e.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil
            | HirExprKind::ConstGeneric(_)
            | HirExprKind::ContractResult
            | HirExprKind::Global(_) => true,
            HirExprKind::Local(idx) => *idx != r,
            HirExprKind::FieldAccess {
                receiver,
                field_index: f,
            } => {
                if matches!(receiver.kind, HirExprKind::Local(q) if q == r) {
                    *f != field_index
                } else {
                    expr_prefix_clean(receiver, r, field_index, is_array, has_inject_ctor)
                }
            }
            HirExprKind::Index { receiver, index } => {
                if !expr_prefix_clean(index, r, field_index, is_array, has_inject_ctor) {
                    return false;
                }
                if is_target_field(receiver, r, field_index) {
                    is_scalar(e.ty)
                } else {
                    expr_prefix_clean(receiver, r, field_index, is_array, has_inject_ctor)
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                if args.is_empty()
                    && matches!(method.as_str(), "len" | "is_empty")
                    && is_scalar(e.ty)
                    && is_array(receiver.ty)
                {
                    if is_target_field(receiver, r, field_index) {
                        true
                    } else {
                        expr_prefix_clean(receiver, r, field_index, is_array, has_inject_ctor)
                    }
                } else {
                    false
                }
            }
            HirExprKind::Binary { left, right, .. } => {
                expr_prefix_clean(left, r, field_index, is_array, has_inject_ctor)
                    && expr_prefix_clean(right, r, field_index, is_array, has_inject_ctor)
            }
            HirExprKind::Unary { operand, .. }
            | HirExprKind::ContractOld(operand)
            | HirExprKind::NeighborAccess { array: operand, .. } => {
                expr_prefix_clean(operand, r, field_index, is_array, has_inject_ctor)
            }
            HirExprKind::Cast { expr: operand, .. } => {
                is_scalar(e.ty) && expr_prefix_clean(operand, r, field_index, is_array, has_inject_ctor)
            }
            HirExprKind::Tuple(items) | HirExprKind::Array(items) | HirExprKind::VecLiteral(items) => {
                items
                    .iter()
                    .all(|x| expr_prefix_clean(x, r, field_index, is_array, has_inject_ctor))
            }
            HirExprKind::ArrayRepeat { value, count } => {
                expr_prefix_clean(value, r, field_index, is_array, has_inject_ctor)
                    && expr_prefix_clean(count, r, field_index, is_array, has_inject_ctor)
            }
            HirExprKind::StructInit { ty, fields } => {
                !has_inject_ctor(*ty)
                    && fields
                        .iter()
                        .all(|x| expr_prefix_clean(x, r, field_index, is_array, has_inject_ctor))
            }
            HirExprKind::Dict(pairs) => pairs.iter().all(|(k, v)| {
                expr_prefix_clean(k, r, field_index, is_array, has_inject_ctor)
                    && expr_prefix_clean(v, r, field_index, is_array, has_inject_ctor)
            }),
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                expr_prefix_clean(condition, r, field_index, is_array, has_inject_ctor)
                    && expr_prefix_clean(then_branch, r, field_index, is_array, has_inject_ctor)
                    && else_branch
                        .as_deref()
                        .map_or(true, |eb| expr_prefix_clean(eb, r, field_index, is_array, has_inject_ctor))
            }
            HirExprKind::LetIn { value, body, .. } => {
                expr_prefix_clean(value, r, field_index, is_array, has_inject_ctor)
                    && expr_prefix_clean(body, r, field_index, is_array, has_inject_ctor)
            }
            // Any call, builtin, block/unsafe block, pointer op, closure, async/actor,
            // or GPU intrinsic in the prefix could read/stash `r.f` or alias `r` via
            // cross-module globals, caller closures, or user methods.
            HirExprKind::Call { .. }
            | HirExprKind::TypeParamStaticCall { .. }
            | HirExprKind::BuiltinCall { .. }
            | HirExprKind::Block(_)
            | HirExprKind::UnsafeBlock { .. }
            | HirExprKind::Ref(_)
            | HirExprKind::Deref(_)
            | HirExprKind::PointerNew { .. }
            | HirExprKind::Lambda { .. }
            | HirExprKind::Yield(_)
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::Await(_)
            | HirExprKind::ActorSpawn { .. }
            | HirExprKind::GpuIntrinsic { .. } => false,
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PrefixWalk {
        NotFoundClean,
        FoundClean,
        Unsafe,
    }

    fn walk_prefix(
        stmts: &[HirStmt],
        take_stmt_addr: usize,
        r: usize,
        field_index: usize,
        in_loop: bool,
        is_array: &dyn Fn(TypeId) -> bool,
        has_inject_ctor: &dyn Fn(TypeId) -> bool,
    ) -> PrefixWalk {
        for s in stmts {
            if (s as *const HirStmt as usize) == take_stmt_addr {
                return if in_loop {
                    PrefixWalk::Unsafe
                } else {
                    PrefixWalk::FoundClean
                };
            }
            match s {
                HirStmt::Let { value, .. } => {
                    if let Some(v) = value {
                        if !expr_prefix_clean(v, r, field_index, is_array, has_inject_ctor) {
                            return PrefixWalk::Unsafe;
                        }
                    }
                }
                HirStmt::Assign { target, value } => {
                    if !expr_prefix_clean(value, r, field_index, is_array, has_inject_ctor) {
                        return PrefixWalk::Unsafe;
                    }
                    let target_ok = match &target.kind {
                        // Never allow overwriting the target field `r.field_index`
                        // in the prefix (could store a non-copied alias like `c as [i64]`).
                        HirExprKind::FieldAccess {
                            receiver,
                            field_index: tf,
                        } if matches!(receiver.kind, HirExprKind::Local(q) if q == r) => *tf != field_index,
                        HirExprKind::Index { receiver, index } if is_target_field(receiver, r, field_index) => {
                            expr_prefix_clean(index, r, field_index, is_array, has_inject_ctor)
                        }
                        _ => expr_prefix_clean(target, r, field_index, is_array, has_inject_ctor),
                    };
                    if !target_ok {
                        return PrefixWalk::Unsafe;
                    }
                }
                HirStmt::Return(opt) => {
                    if let Some(v) = opt {
                        if !expr_prefix_clean(v, r, field_index, is_array, has_inject_ctor) {
                            return PrefixWalk::Unsafe;
                        }
                    }
                }
                HirStmt::Expr(e) => {
                    if !expr_prefix_clean(e, r, field_index, is_array, has_inject_ctor) {
                        return PrefixWalk::Unsafe;
                    }
                }
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    if !expr_prefix_clean(condition, r, field_index, is_array, has_inject_ctor) {
                        return PrefixWalk::Unsafe;
                    }
                    if stmt_list_contains(then_block, take_stmt_addr) {
                        return walk_prefix(
                            then_block,
                            take_stmt_addr,
                            r,
                            field_index,
                            in_loop,
                            is_array,
                            has_inject_ctor,
                        );
                    }
                    if let Some(eb) = else_block {
                        if stmt_list_contains(eb, take_stmt_addr) {
                            return walk_prefix(
                                eb,
                                take_stmt_addr,
                                r,
                                field_index,
                                in_loop,
                                is_array,
                                has_inject_ctor,
                            );
                        }
                    }
                    if walk_prefix(
                        then_block,
                        take_stmt_addr,
                        r,
                        field_index,
                        in_loop,
                        is_array,
                        has_inject_ctor,
                    ) == PrefixWalk::Unsafe
                    {
                        return PrefixWalk::Unsafe;
                    }
                    if let Some(eb) = else_block {
                        if walk_prefix(
                            eb,
                            take_stmt_addr,
                            r,
                            field_index,
                            in_loop,
                            is_array,
                            has_inject_ctor,
                        ) == PrefixWalk::Unsafe
                        {
                            return PrefixWalk::Unsafe;
                        }
                    }
                }
                HirStmt::While { condition, body, .. } => {
                    if !expr_prefix_clean(condition, r, field_index, is_array, has_inject_ctor)
                        || stmt_list_contains(body, take_stmt_addr)
                        || walk_prefix(body, take_stmt_addr, r, field_index, true, is_array, has_inject_ctor)
                            == PrefixWalk::Unsafe
                    {
                        return PrefixWalk::Unsafe;
                    }
                }
                HirStmt::For { iterable, body, .. } => {
                    if !expr_prefix_clean(iterable, r, field_index, is_array, has_inject_ctor)
                        || stmt_list_contains(body, take_stmt_addr)
                        || walk_prefix(body, take_stmt_addr, r, field_index, true, is_array, has_inject_ctor)
                            == PrefixWalk::Unsafe
                    {
                        return PrefixWalk::Unsafe;
                    }
                }
                HirStmt::Loop { body, .. } => {
                    if stmt_list_contains(body, take_stmt_addr)
                        || walk_prefix(body, take_stmt_addr, r, field_index, true, is_array, has_inject_ctor)
                            == PrefixWalk::Unsafe
                    {
                        return PrefixWalk::Unsafe;
                    }
                }
                HirStmt::Assert { condition, .. }
                | HirStmt::Assume { condition, .. }
                | HirStmt::Admit { condition, .. } => {
                    if !expr_prefix_clean(condition, r, field_index, is_array, has_inject_ctor) {
                        return PrefixWalk::Unsafe;
                    }
                }
                HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } | HirStmt::Calc { .. } => {}
                HirStmt::InlineAsm { .. } | HirStmt::Defer { .. } => return PrefixWalk::Unsafe,
            }
        }
        PrefixWalk::NotFoundClean
    }

    let mut candidates = Vec::new();
    find_candidates(body, unaliased_class_roots, param_count, captured_locals, &mut candidates);
    let mut clean = HashSet::new();
    for (addr, r, field_index) in candidates {
        if walk_prefix(body, addr, r, field_index, false, is_array, has_inject_ctor) == PrefixWalk::FoundClean {
            clean.insert(addr);
        }
    }
    clean
}

pub(super) fn collect_captured_locals(body: &[HirStmt]) -> HashSet<usize> {
    fn record_all_locals_in_expr(e: &HirExpr, out: &mut HashSet<usize>) {
        if let HirExprKind::Local(idx) = e.kind {
            out.insert(idx);
        }
        match &e.kind {
            HirExprKind::Lambda { captures, body, .. } => {
                for &c in captures {
                    out.insert(c);
                }
                record_all_locals_in_expr(body, out);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                for s in stmts {
                    record_all_locals_in_stmt(s, out);
                }
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    record_all_locals_in_expr(c, out);
                }
            }
        }
    }
    fn record_all_locals_in_stmt(s: &HirStmt, out: &mut HashSet<usize>) {
        for e in stmt_direct_exprs(s) {
            record_all_locals_in_expr(e, out);
        }
        for l in child_stmt_lists(s) {
            for cs in l {
                record_all_locals_in_stmt(cs, out);
            }
        }
    }
    fn walk_expr(e: &HirExpr, out: &mut HashSet<usize>) {
        match &e.kind {
            HirExprKind::Lambda { captures, body, .. } => {
                for &c in captures {
                    out.insert(c);
                }
                record_all_locals_in_expr(body, out);
            }
            HirExprKind::GeneratorCreate { body }
            | HirExprKind::FutureCreate { body }
            | HirExprKind::ActorSpawn { body } => {
                record_all_locals_in_expr(body, out);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                walk_stmts(stmts, out);
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    walk_expr(c, out);
                }
            }
        }
    }
    fn walk_stmts(stmts: &[HirStmt], out: &mut HashSet<usize>) {
        for s in stmts {
            for e in stmt_direct_exprs(s) {
                walk_expr(e, out);
            }
            for l in child_stmt_lists(s) {
                walk_stmts(l, out);
            }
        }
    }
    let mut out = HashSet::new();
    walk_stmts(body, &mut out);
    out
}

/// True when any `HirStmt::Return(Some(val))` inside `stmt` (not hidden inside
/// a nested closure) mentions `local`, meaning `local` escapes through the return.
fn stmt_return_mentions_local(stmt: &HirStmt, local: usize) -> bool {
    match stmt {
        HirStmt::Return(Some(val)) => mentions(val, local),
        HirStmt::If {
            then_block, else_block, ..
        } => {
            then_block.iter().any(|s| stmt_return_mentions_local(s, local))
                || else_block
                    .as_deref()
                    .is_some_and(|eb| eb.iter().any(|s| stmt_return_mentions_local(s, local)))
        }
        HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
            body.iter().any(|s| stmt_return_mentions_local(s, local))
        }
        HirStmt::Expr(e) => match &e.kind {
            HirExprKind::Block(inner) | HirExprKind::UnsafeBlock { statements: inner, .. } => {
                inner.iter().any(|s| stmt_return_mentions_local(s, local))
            }
            _ => false,
        },
        _ => false,
    }
}

/// True when `stmts` (recursing into nested blocks/branches) declares `local`
/// via `HirStmt::Let` — meaning `local` is lexically scoped inside that body
/// and cannot survive across a `continue` backedge to the loop header.
fn stmt_list_declares_local(stmts: &[HirStmt], local: usize) -> bool {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { local_index, .. } if *local_index == local => return true,
            HirStmt::If {
                then_block, else_block, ..
            } => {
                if stmt_list_declares_local(then_block, local)
                    || else_block
                        .as_deref()
                        .is_some_and(|eb| stmt_list_declares_local(eb, local))
                {
                    return true;
                }
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::For { body, .. } => {
                if stmt_list_declares_local(body, local) {
                    return true;
                }
            }
            HirStmt::Expr(e) => match &e.kind {
                HirExprKind::Block(inner) | HirExprKind::UnsafeBlock { statements: inner, .. } => {
                    if stmt_list_declares_local(inner, local) {
                        return true;
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    false
}

/// Record which early-exit forms (`return`, `break`, `continue`) `stmt` may
/// take out of its enclosing statement list (`in_loop`: inside an inner loop
/// owned by `stmt`).
fn stmt_exit_kinds(
    stmt: &HirStmt,
    in_loop: bool,
    has_return: &mut bool,
    has_break: &mut bool,
    has_continue: &mut bool,
) {
    fn expr_exit_kinds(
        e: &HirExpr,
        in_loop: bool,
        has_return: &mut bool,
        has_break: &mut bool,
        has_continue: &mut bool,
    ) {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                for s in stmts {
                    stmt_exit_kinds(s, in_loop, has_return, has_break, has_continue);
                }
            }
            HirExprKind::Lambda { .. } => {}
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    expr_exit_kinds(c, in_loop, has_return, has_break, has_continue);
                }
            }
        }
    }
    match stmt {
        HirStmt::Return(_) => *has_return = true,
        HirStmt::Break if !in_loop => *has_break = true,
        HirStmt::Continue if !in_loop => *has_continue = true,
        _ => {}
    }
    let inner = in_loop || matches!(stmt, HirStmt::While { .. } | HirStmt::For { .. } | HirStmt::Loop { .. });
    for e in stmt_direct_exprs(stmt) {
        expr_exit_kinds(e, in_loop, has_return, has_break, has_continue);
    }
    for l in child_stmt_lists(stmt) {
        for s in l {
            stmt_exit_kinds(s, inner, has_return, has_break, has_continue);
        }
    }
}

/// `stmt` hands control to code that runs later (closures, generators,
/// futures, actors, `await`, `defer`).
fn stmt_defers(stmt: &HirStmt) -> bool {
    fn expr_defers(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(stmt_defers)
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
                children.into_iter().any(expr_defers)
            }
        }
    }
    matches!(stmt, HirStmt::Defer { .. })
        || stmt_direct_exprs(stmt).into_iter().any(expr_defers)
        || child_stmt_lists(stmt).into_iter().any(|l| l.iter().any(stmt_defers))
}

fn stmt_mentions(stmt: &HirStmt, r: usize) -> bool {
    matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == r)
        || stmt_direct_exprs(stmt).into_iter().any(|e| mentions(e, r))
        || child_stmt_lists(stmt)
            .into_iter()
            .any(|l| l.iter().any(|s| stmt_mentions(s, r)))
}

/// `e` may read the place `src` of local `r`: it uses `r` as a whole, or a
/// place of `r` at, above or below `src`. A place of `r` beside it
/// (`acc.n` for `acc.items`) holds other storage; only its index
/// expressions are looked into.
fn reads_place(e: &HirExpr, r: usize, src: &[Pat]) -> bool {
    match &e.kind {
        HirExprKind::Local(x) => *x == r,
        HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } if root_local(e) == Some(r) => {
            let path = place_pats(e).map(|(_, p)| p).unwrap_or_default();
            if pats_prefix(&path, src) || pats_prefix(src, &path) {
                return true;
            }
            let mut cur = e;
            loop {
                match &cur.kind {
                    HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                    HirExprKind::Index { receiver, index } => {
                        if reads_place(index, r, src) {
                            return true;
                        }
                        cur = receiver;
                    }
                    _ => return false,
                }
            }
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts.iter().any(|s| stmt_reads_place(s, r, src))
        }
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| reads_place(c, r, src))
        }
    }
}

fn stmt_reads_place(stmt: &HirStmt, r: usize, src: &[Pat]) -> bool {
    matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == r)
        || stmt_direct_exprs(stmt).into_iter().any(|e| reads_place(e, r, src))
        || child_stmt_lists(stmt)
            .into_iter()
            .any(|l| l.iter().any(|s| stmt_reads_place(s, r, src)))
}

/// The take-and-put-back idiom `var b = P` (or `b = P`); ..b mutated..; `P = b`
/// (`var b = self.builder` .. `self.builder = b`, `var blk = self.blocks[i]`
/// .. `self.blocks[i] = blk`): `P` is overwritten with `b` before anything
/// reads it, so mutating `b` in place equals mutating `P` in place without
/// copying every array on every call. Returns the index in `rest` of the
/// matching `P = b` put-back when the window is sound.
fn put_back(
    value: &HirExpr,
    b: usize,
    rest: &[HirStmt],
    frames: &[Frame<'_>],
    p: &StoredArrayCopyPlanner<'_>,
) -> Option<usize> {
    let (chain, pats) = place_chain(value)?;
    let HirExprKind::Local(r) = chain[0].kind else {
        return None;
    };
    let Some(Pat::Field(f0)) = pats.first().copied() else {
        return None;
    };
    if r == b || chain.len() < 2 {
        return None;
    }
    let mut guards = vec![chain[0].ty];
    guards.extend(
        chain
            .iter()
            .skip(1)
            .take(pats.len().saturating_sub(1))
            .map(|n| n.ty)
            .filter(|t| (p.is_ref)(*t) || (p.is_array)(*t) || (p.is_dict)(*t)),
    );
    let shared = (p.is_ref)(chain[0].ty) || guards.len() > 1;
    let calls_ok = !shared || !guards.iter().any(|g| (p.global_reaches)(*g));
    let mut fixed = vec![r, b];
    for node in &chain {
        if let HirExprKind::Index { index, .. } = &node.kind {
            match index.kind {
                HirExprKind::Local(i) if i != b && i != r => fixed.push(i),
                HirExprKind::Integer(_) => {}
                _ => return None,
            }
        }
    }
    let put_idx = rest.iter().position(|stmt| {
        matches!(stmt, HirStmt::Assign { target, value: stored }
            if is_local(stored, b) && target == value)
    })?;
    if p.after(b, Probe::Mentions, &rest[put_idx + 1..], frames) {
        return None;
    }
    let w = Window {
        orig_r: r,
        orig_f0: f0,
        taken_ancestors: Vec::new(),
        b,
        guards,
        calls_ok,
        fixed,
        p,
    };
    let mut mutated = false;
    let tail = [TailItem::Slice(&rest[put_idx + 1..])];
    w.stmts_ok(&rest[..put_idx], &mut mutated, false, &tail, frames)
        .then_some(put_idx)
}

#[derive(Clone, Copy)]
enum TailItem<'h> {
    Slice(&'h [HirStmt]),
    Loop {
        body: &'h [HirStmt],
        cond: Option<&'h HirExpr>,
    },
}

/// The statements between a take `b = P` and its store back `P = b`.
struct Window<'a, 'p> {
    orig_r: usize,
    orig_f0: usize,
    taken_ancestors: Vec<(usize, usize)>,
    b: usize,
    guards: Vec<TypeId>,
    calls_ok: bool,
    fixed: Vec<usize>,
    p: &'a StoredArrayCopyPlanner<'p>,
}

impl Window<'_, '_> {
    fn is_fixed(&self, x: usize) -> bool {
        self.fixed.contains(&x)
    }

    fn mentions_root_or_taken(&self, x: usize) -> bool {
        x == self.orig_r || x == self.b || self.taken_ancestors.iter().any(|(t, _)| *t == x)
    }

    fn guarded(&self, ty: TypeId) -> bool {
        self.guards.iter().any(|g| ty == *g || (self.p.reaches)(ty, *g))
    }

    fn active_taken_root(&self, x: usize) -> Option<Option<usize>> {
        if x == self.b {
            Some(None)
        } else {
            self.taken_ancestors
                .iter()
                .find_map(|(t, tf0)| (*t == x).then_some(Some(*tf0)))
        }
    }

    fn first_field_step(e: &HirExpr, root: usize) -> Option<usize> {
        let (chain, pats) = place_chain(e)?;
        if !is_local(chain[0], root) {
            return None;
        }
        match pats.first().copied() {
            Some(Pat::Field(f)) => Some(f),
            _ => None,
        }
    }

    fn taken_place_ok(&self, place: &HirExpr) -> Option<Option<usize>> {
        let HirExprKind::Local(x) = place_root(place)?.kind else {
            return None;
        };
        let anc_f0 = self.active_taken_root(x)?;
        if let Some(tf0) = anc_f0 {
            if !is_local(place, x) && !matches!(Self::first_field_step(place, x), Some(f) if f != tf0) {
                return None;
            }
        }
        Some(anc_f0)
    }

    fn ancestor_direct_f0(&self, e: &HirExpr) -> Option<usize> {
        let HirExprKind::Local(x) = e.kind else {
            return None;
        };
        self.taken_ancestors
            .iter()
            .find_map(|(t, tf0)| (*t == x).then_some(*tf0))
    }

    fn stmts_ok(
        &self,
        list: &[HirStmt],
        mutated: &mut bool,
        in_loop: bool,
        tails: &[TailItem<'_>],
        loop_frames: &[Frame<'_>],
    ) -> bool {
        let mut i = 0;
        while i < list.len() {
            let rest_in_list = &list[i + 1..];
            let mut next_tails = Vec::with_capacity(1 + tails.len());
            if !rest_in_list.is_empty() {
                next_tails.push(TailItem::Slice(rest_in_list));
            }
            next_tails.extend_from_slice(tails);
            if let Some(next_i) = self.try_nested_take(list, i, mutated, tails, loop_frames) {
                i = next_i;
                continue;
            }
            if !self.stmt_ok(&list[i], mutated, in_loop, &next_tails, loop_frames) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Recognize a nested take-and-put-back strictly inside this window
    /// (`var m = b.module; ...; b.module = m` before `self.builder = b`).
    fn try_nested_take(
        &self,
        list: &[HirStmt],
        i: usize,
        mutated: &mut bool,
        tails: &[TailItem<'_>],
        loop_frames: &[Frame<'_>],
    ) -> Option<usize> {
        let (local_index, taken) = match &list[i] {
            HirStmt::Let {
                local_index,
                value: Some(taken),
                ..
            } => (*local_index, taken),
            HirStmt::Assign {
                target: HirExpr {
                    kind: HirExprKind::Local(local_index),
                    ..
                },
                value: taken,
            } => (*local_index, taken),
            _ => return None,
        };
        if self.is_fixed(local_index) {
            return None;
        }
        let (chain, pats) = place_chain(taken)?;
        if !is_local(chain[0], self.b) || chain.len() < 2 {
            return None;
        }
        let Some(Pat::Field(inner_f0)) = pats.first().copied() else {
            return None;
        };
        if (self.p.struct_arrays)(taken.ty).is_empty() {
            return None;
        }
        let mut inner_fixed = self.fixed.clone();
        inner_fixed.push(local_index);
        for node in &chain {
            if let HirExprKind::Index { index, .. } = &node.kind {
                match index.kind {
                    HirExprKind::Local(idx) if !self.is_fixed(idx) && idx != local_index => inner_fixed.push(idx),
                    HirExprKind::Integer(_) => {}
                    _ => return None,
                }
            }
        }
        let sub = &list[i + 1..];
        let rel_put = sub.iter().position(|s| {
            matches!(s, HirStmt::Assign { target, value: stored }
                if is_local(stored, local_index) && target == taken)
        })?;
        let put_abs = i + 1 + rel_put;
        let post_put = &list[put_abs + 1..];
        let mut inner_tails = Vec::with_capacity(1 + tails.len());
        if !post_put.is_empty() {
            inner_tails.push(TailItem::Slice(post_put));
        }
        inner_tails.extend_from_slice(tails);
        if self.mentions_after(&inner_tails, loop_frames, local_index) {
            return None;
        }
        let mut inner_guards = self.guards.clone();
        inner_guards.push(chain[0].ty);
        inner_guards.extend(
            chain
                .iter()
                .skip(1)
                .take(pats.len().saturating_sub(1))
                .map(|n| n.ty)
                .filter(|t| (self.p.is_ref)(*t) || (self.p.is_array)(*t) || (self.p.is_dict)(*t)),
        );
        let calls_ok = !inner_guards.iter().any(|g| (self.p.global_reaches)(*g))
            || (!inner_guards.iter().any(|g| (self.p.is_ref)(*g) || (self.p.is_array)(*g) || (self.p.is_dict)(*g))
                && self.calls_ok);
        let mut taken_ancestors = self.taken_ancestors.clone();
        taken_ancestors.push((self.b, inner_f0));
        let inner = Window {
            orig_r: self.orig_r,
            orig_f0: self.orig_f0,
            taken_ancestors,
            b: local_index,
            guards: inner_guards,
            calls_ok: self.calls_ok && calls_ok,
            fixed: inner_fixed,
            p: self.p,
        };
        let mut inner_mut = *mutated;
        // Nested window begins its own sequence (`in_loop = false`): a `break` or
        // `continue` inside `&sub[..rel_put]` exits the enclosing loop and skips
        // the put-back unless `!inner_mut`.
        if inner.stmts_ok(&sub[..rel_put], &mut inner_mut, false, &inner_tails, loop_frames) {
            *mutated = inner_mut;
            Some(put_abs + 1)
        } else {
            None
        }
    }

    fn mentions_after(&self, tails: &[TailItem<'_>], frames: &[Frame<'_>], m: usize) -> bool {
        fn scan_rebinds_or_mentions(list: &[HirStmt], m: usize) -> Option<bool> {
            for stmt in list {
                let rebinds = match stmt {
                    HirStmt::Let { local_index, .. } => *local_index == m,
                    HirStmt::Assign { target, value } => {
                        matches!(target.kind, HirExprKind::Local(t) if t == m) && !mentions(value, m)
                    }
                    _ => false,
                };
                let hits = match stmt {
                    HirStmt::Assign { target, value } => {
                        (!matches!(target.kind, HirExprKind::Local(_)) && mentions(target, m)) || mentions(value, m)
                    }
                    _ => stmt_mentions(stmt, m),
                };
                if hits {
                    return Some(true);
                }
                if rebinds {
                    return Some(false);
                }
            }
            None
        }
        for item in tails {
            match item {
                TailItem::Slice(s) => match scan_rebinds_or_mentions(s, m) {
                    Some(true) => return true,
                    Some(false) => return false,
                    None => {}
                },
                TailItem::Loop { body, cond } => {
                    if cond.is_some_and(|c| mentions(c, m)) {
                        return true;
                    }
                    if scan_rebinds_or_mentions(body, m) == Some(true) {
                        return true;
                    }
                }
            }
        }
        self.p.after(m, Probe::Mentions, &[], frames)
    }

    fn stmt_ok(
        &self,
        stmt: &HirStmt,
        mutated: &mut bool,
        in_loop: bool,
        tails: &[TailItem<'_>],
        loop_frames: &[Frame<'_>],
    ) -> bool {
        match stmt {
            HirStmt::Let { local_index, .. } if self.is_fixed(*local_index) => false,
            HirStmt::Assign { target, .. }
                if matches!(target.kind, HirExprKind::Local(x) if self.is_fixed(x)) =>
            {
                false
            }
            HirStmt::Return(val) => {
                !*mutated && val.as_ref().is_none_or(|e| self.expr_ok(e, mutated, tails, loop_frames) && !*mutated)
            }
            HirStmt::Break | HirStmt::Continue => {
                if in_loop {
                    true
                } else {
                    !*mutated
                }
            }
            // `b.emit(x)` / `b.data.push(x)` (or ancestor `b.other.push(x)`) as a statement:
            // its result is dropped.
            HirStmt::Expr(
                e @ HirExpr {
                    kind:
                        HirExprKind::MethodCall {
                            receiver,
                            method,
                            args,
                            ..
                        },
                    ..
                },
            ) if self.taken_place_ok(receiver).is_some() => {
                if let Some(Some(tf0)) = self.taken_place_ok(receiver) {
                    if self.ancestor_direct_f0(receiver) == Some(tf0)
                        && self.self_method_touches_f0_or_guards(receiver.ty, method, tf0)
                    {
                        return false;
                    }
                }
                if !self.calls_ok && !self.call_safe_under_globals(e) {
                    return false;
                }
                let recv_ok = self.target_indices_ok(receiver, mutated, tails, loop_frames);
                let args_ok = args.iter().all(|a| self.expr_ok(a, mutated, tails, loop_frames));
                if !self.b_method_is_pure_read(receiver.ty, method) {
                    *mutated = true;
                }
                recv_ok && args_ok
            }
            // A write below `b` (or a non-`tf0` slot of an ancestor taken local).
            HirStmt::Assign { target, value } if self.taken_place_ok(target).is_some() => {
                if self.taken_place_ok(target).is_some_and(|a| a.is_some())
                    && matches!(target.kind, HirExprKind::Local(_))
                {
                    return false;
                }
                *mutated = true;
                self.target_indices_ok(target, mutated, tails, loop_frames)
                    && match &value.kind {
                        // `b.insts = b.insts.push(x)`: the result returns to its own slot.
                        HirExprKind::MethodCall { receiver, args, .. } if **receiver == *target => {
                            (self.calls_ok || self.call_safe_under_globals(value))
                                && args.iter().all(|a| self.expr_ok(a, mutated, tails, loop_frames))
                        }
                        _ => self.expr_ok(value, mutated, tails, loop_frames),
                    }
            }
            HirStmt::For {
                pattern_local,
                iterable,
                body,
                ..
            } => {
                if pattern_local.is_some_and(|x| self.is_fixed(x)) {
                    return false;
                }
                let iter_ok =
                    self.expr_ok(iterable, mutated, tails, loop_frames) || self.b_plain_array_fields(iterable);
                if !iter_ok {
                    return false;
                }
                self.loop_body_ok(body, None, mutated, tails, loop_frames)
            }
            HirStmt::While { condition, body, .. } => {
                if !self.expr_ok(condition, mutated, tails, loop_frames) {
                    return false;
                }
                self.loop_body_ok(body, Some(condition), mutated, tails, loop_frames)
            }
            HirStmt::Loop { body, .. } => self.loop_body_ok(body, None, mutated, tails, loop_frames),
            _ => {
                if !stmt_direct_exprs(stmt)
                    .into_iter()
                    .all(|e| self.expr_ok(e, mutated, tails, loop_frames))
                {
                    return false;
                }
                let base_mut = *mutated;
                let mut any_branch_mut = base_mut;
                for child in child_stmt_lists(stmt) {
                    let mut branch_mut = base_mut;
                    if !self.stmts_ok(child, &mut branch_mut, in_loop, tails, loop_frames) {
                        return false;
                    }
                    any_branch_mut |= branch_mut;
                }
                *mutated = any_branch_mut;
                true
            }
        }
    }

    fn loop_body_ok(
        &self,
        body: &[HirStmt],
        cond: Option<&HirExpr>,
        mutated: &mut bool,
        tails: &[TailItem<'_>],
        loop_frames: &[Frame<'_>],
    ) -> bool {
        let mut next_tails = Vec::with_capacity(1 + tails.len());
        next_tails.push(TailItem::Loop { body, cond });
        next_tails.extend_from_slice(tails);
        let mut first_pass_mut = *mutated;
        if !self.stmts_ok(body, &mut first_pass_mut, true, &next_tails, loop_frames) {
            return false;
        }
        // If iteration 0 can mutate `b`, iteration 1+ begins with `b` mutated:
        // re-check so a `return` placed before the mutation is still rejected.
        if first_pass_mut && !*mutated {
            let mut second_pass_mut = true;
            if !self.stmts_ok(body, &mut second_pass_mut, true, &next_tails, loop_frames) {
                return false;
            }
        }
        *mutated = first_pass_mut;
        true
    }

    fn target_indices_ok(
        &self,
        target: &HirExpr,
        mutated: &mut bool,
        tails: &[TailItem<'_>],
        loop_frames: &[Frame<'_>],
    ) -> bool {
        match &target.kind {
            HirExprKind::FieldAccess { receiver, .. } => self.target_indices_ok(receiver, mutated, tails, loop_frames),
            HirExprKind::Index { receiver, index } => {
                self.expr_ok(index, mutated, tails, loop_frames)
                    && self.target_indices_ok(receiver, mutated, tails, loop_frames)
            }
            _ => true,
        }
    }

    /// `e` is `b` or a field chain from `b` (or from an ancestor taken local on a
    /// field other than its held `tf0`).
    fn b_fields(&self, e: &HirExpr) -> bool {
        let mut cur = e;
        loop {
            match &cur.kind {
                HirExprKind::Local(x) if self.active_taken_root(*x).is_some() => {
                    if let Some(Some(tf0)) = self.active_taken_root(*x) {
                        return is_local(e, *x) || matches!(Self::first_field_step(e, *x), Some(f) if f != tf0);
                    }
                    return true;
                }
                HirExprKind::FieldAccess { receiver, .. } => cur = receiver,
                _ => return false,
            }
        }
    }

    /// `e` is a field chain of `b` holding an array of buffer-free elements
    /// (`for nm in b.module.names:`), so iterating it cannot retain a handle.
    fn b_plain_array_fields(&self, e: &HirExpr) -> bool {
        self.b_fields(e) && (self.p.is_plain_array)(e.ty) && !self.guarded(e.ty)
    }

    fn b_method_is_pure_read(&self, recv_ty: TypeId, method: &str) -> bool {
        if (self.p.builtin_receiver)(recv_ty) {
            return !MUTATING_METHODS.contains(&method) && (self.p.ufcs_receiver)(recv_ty, method).is_none();
        }
        !(self.p.method_self_mut)(recv_ty, method)
            && !self.p.owner_method_may_write(recv_ty, method, Some(&[]), None)
    }

    fn expr_ok(&self, e: &HirExpr, mutated: &mut bool, tails: &[TailItem<'_>], loop_frames: &[Frame<'_>]) -> bool {
        match &e.kind {
            // `self.other` read: a field other than `P`'s that cannot reach a guard.
            HirExprKind::FieldAccess { receiver, field_index } if is_local(receiver, self.orig_r) => {
                *field_index != self.orig_f0 && !self.guarded(e.ty)
            }
            HirExprKind::FieldAccess { .. } if self.b_fields(e) => {
                !self.guarded(e.ty) && (is_scalar(e.ty) || (self.p.no_buffer)(e.ty))
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if self.b_fields(receiver) => {
                if !self.calls_ok && !self.call_safe_under_globals(e) {
                    return false;
                }
                if let Some(tf0) = self.ancestor_direct_f0(receiver) {
                    if self.self_method_touches_f0_or_guards(receiver.ty, method, tf0) {
                        return false;
                    }
                }
                let args_ok = args.iter().all(|a| self.expr_ok(a, mutated, tails, loop_frames));
                if !self.b_method_is_pure_read(receiver.ty, method) {
                    *mutated = true;
                }
                args_ok
                    && (is_scalar(e.ty) || e.ty == TypeId::VOID || e.ty == TypeId::NIL || (self.p.no_buffer)(e.ty))
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if is_local(receiver, self.orig_r) => {
                let args_ok = args.iter().all(|a| self.expr_ok(a, mutated, tails, loop_frames));
                args_ok
                    && !self.guarded(e.ty)
                    && !self.self_method_touches_f0_or_guards(receiver.ty, method, self.orig_f0)
            }
            HirExprKind::Local(x) if self.mentions_root_or_taken(*x) => false,
            HirExprKind::Global(name) if !self.calls_ok && (self.p.reaching_global_name)(name, &self.guards) => {
                false
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.stmts_ok(stmts, mutated, false, tails, loop_frames)
            }
            _ => {
                if self.guarded(e.ty) {
                    return false;
                }
                if !self.calls_ok && !self.call_safe_under_globals(e) {
                    return false;
                }
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .all(|c| self.expr_ok(c, mutated, tails, loop_frames))
            }
        }
    }

    fn call_safe_under_globals(&self, e: &HirExpr) -> bool {
        let guards = &self.guards;
        match &e.kind {
            HirExprKind::Call { func, .. } => {
                if is_wrap_ctor(func) {
                    return true;
                }
                let HirExprKind::Global(name) = &func.kind else {
                    return false;
                };
                let Some(body) = (self.p.fn_body)(name) else {
                    return false;
                };
                let mut seen = HashSet::new();
                !self.fn_touches_global_or_guard(body, guards, &mut seen, 0)
            }
            HirExprKind::MethodCall { receiver, method, .. } => {
                if (self.p.builtin_receiver)(receiver.ty) {
                    return match (self.p.ufcs_receiver)(receiver.ty, method) {
                        None => true,
                        Some(None) => false,
                        Some(Some((body, _))) => {
                            let mut seen = HashSet::new();
                            !self.fn_touches_global_or_guard(body, guards, &mut seen, 0)
                        }
                    };
                }
                let Some((body, _)) = (self.p.method_self)(receiver.ty, method) else {
                    return false;
                };
                let mut seen = HashSet::new();
                !self.fn_touches_global_or_guard(body, guards, &mut seen, 0)
            }
            _ => true,
        }
    }

    fn fn_touches_global_or_guard(
        &self,
        body: &[HirStmt],
        guards: &[TypeId],
        seen: &mut HashSet<usize>,
        depth: usize,
    ) -> bool {
        if depth >= 16 {
            return true;
        }
        let key = body.as_ptr() as usize;
        if !seen.insert(key) {
            return false;
        }
        body.iter()
            .any(|s| self.stmt_touches_global_or_guard(s, guards, seen, depth))
    }

    fn stmt_touches_global_or_guard(
        &self,
        stmt: &HirStmt,
        guards: &[TypeId],
        seen: &mut HashSet<usize>,
        depth: usize,
    ) -> bool {
        stmt_direct_exprs(stmt)
            .into_iter()
            .any(|e| self.expr_touches_global_or_guard(e, guards, seen, depth))
            || child_stmt_lists(stmt)
                .into_iter()
                .any(|l| l.iter().any(|s| self.stmt_touches_global_or_guard(s, guards, seen, depth)))
    }

    fn expr_touches_global_or_guard(
        &self,
        e: &HirExpr,
        guards: &[TypeId],
        seen: &mut HashSet<usize>,
        depth: usize,
    ) -> bool {
        if self.guarded(e.ty) {
            return true;
        }
        match &e.kind {
            HirExprKind::Global(name) => (self.p.reaching_global_name)(name, guards),
            HirExprKind::Call { func, args } => {
                if !is_wrap_ctor(func) {
                    let HirExprKind::Global(name) = &func.kind else {
                        return true;
                    };
                    let Some(body) = (self.p.fn_body)(name) else {
                        return true;
                    };
                    if self.fn_touches_global_or_guard(body, guards, seen, depth + 1) {
                        return true;
                    }
                }
                args.iter()
                    .any(|a| self.expr_touches_global_or_guard(a, guards, seen, depth))
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                if (self.p.builtin_receiver)(receiver.ty) {
                    if let Some(ufcs) = (self.p.ufcs_receiver)(receiver.ty, method) {
                        match ufcs {
                            None => return true,
                            Some((body, _)) => {
                                if self.fn_touches_global_or_guard(body, guards, seen, depth + 1) {
                                    return true;
                                }
                            }
                        }
                    }
                } else {
                    let Some((body, _)) = (self.p.method_self)(receiver.ty, method) else {
                        return true;
                    };
                    if self.fn_touches_global_or_guard(body, guards, seen, depth + 1) {
                        return true;
                    }
                }
                self.expr_touches_global_or_guard(receiver, guards, seen, depth)
                    || args
                        .iter()
                        .any(|a| self.expr_touches_global_or_guard(a, guards, seen, depth))
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                stmts.iter().any(|s| self.stmt_touches_global_or_guard(s, guards, seen, depth))
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .any(|c| self.expr_touches_global_or_guard(c, guards, seen, depth))
            }
        }
    }

    fn self_method_touches_f0_or_guards(&self, recv_ty: TypeId, method: &str, f0: usize) -> bool {
        let mut seen = HashSet::new();
        self.check_self_method(recv_ty, method, f0, &self.guards, &mut seen, 0)
    }

    fn check_self_method(
        &self,
        recv_ty: TypeId,
        method: &str,
        f0: usize,
        guards: &[TypeId],
        seen: &mut HashSet<usize>,
        depth: usize,
    ) -> bool {
        if depth >= 16 {
            return true;
        }
        let Some((body, me)) = (self.p.method_self)(recv_ty, method) else {
            return true;
        };
        let key = body.as_ptr() as usize;
        if !seen.insert(key) {
            return false;
        }
        body.iter()
            .any(|s| self.self_stmt_reads_or_writes(s, me, f0, guards, seen, depth))
    }

    fn self_stmt_reads_or_writes(
        &self,
        stmt: &HirStmt,
        me: usize,
        f0: usize,
        guards: &[TypeId],
        seen: &mut HashSet<usize>,
        depth: usize,
    ) -> bool {
        matches!(stmt, HirStmt::Let { local_index, .. } if *local_index == me)
            || stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| self.self_expr_reads_or_writes(e, me, f0, guards, seen, depth))
            || child_stmt_lists(stmt)
                .into_iter()
                .any(|l| l.iter().any(|s| self.self_stmt_reads_or_writes(s, me, f0, guards, seen, depth)))
    }

    fn self_expr_reads_or_writes(
        &self,
        e: &HirExpr,
        me: usize,
        f0: usize,
        guards: &[TypeId],
        seen: &mut HashSet<usize>,
        depth: usize,
    ) -> bool {
        match &e.kind {
            HirExprKind::FieldAccess { receiver, field_index } if is_local(receiver, me) => {
                *field_index == f0 || self.guarded(e.ty)
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if is_local(receiver, me) => {
                self.guarded(e.ty)
                    || args
                        .iter()
                        .any(|a| self.self_expr_reads_or_writes(a, me, f0, guards, seen, depth))
                    || self.check_self_method(receiver.ty, method, f0, guards, seen, depth + 1)
            }
            HirExprKind::Local(x) if *x == me => true,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts
                .iter()
                .any(|s| self.self_stmt_reads_or_writes(s, me, f0, guards, seen, depth)),
            _ => {
                if self.guarded(e.ty) {
                    return true;
                }
                if !self.calls_ok {
                    let mut gseen = HashSet::new();
                    if matches!(
                        e.kind,
                        HirExprKind::Global(_) | HirExprKind::Call { .. } | HirExprKind::MethodCall { .. }
                    ) && self.expr_touches_global_or_guard(e, guards, &mut gseen, depth)
                    {
                        return true;
                    }
                }
                let mut children = Vec::new();
                expr_children(e, &mut children);
                children
                    .into_iter()
                    .any(|c| self.self_expr_reads_or_writes(c, me, f0, guards, seen, depth))
            }
        }
    }
}

#[cfg(test)]
mod exit_read_after_tests {
    use super::*;

    fn local(idx: usize) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Local(idx),
            ty: TypeId::ANY,
        }
    }

    fn field(receiver: HirExpr, field_index: usize) -> HirExpr {
        HirExpr {
            kind: HirExprKind::FieldAccess {
                receiver: Box::new(receiver),
                field_index,
            },
            ty: TypeId::ANY,
        }
    }

    fn bool_lit(v: bool) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Bool(v),
            ty: TypeId::BOOL,
        }
    }

    fn if_stmt(then_block: Vec<HirStmt>, else_block: Option<Vec<HirStmt>>) -> HirStmt {
        HirStmt::If {
            condition: bool_lit(false),
            then_block,
            else_block,
            span: None,
        }
    }

    fn read_acc_items() -> HirStmt {
        HirStmt::Assign {
            target: local(9),
            value: field(local(0), 0),
        }
    }

    #[test]
    fn exit_kinds_and_dead_source_checks_classify_exits() {
        let src = [Pat::Field(0)];
        let break_only = if_stmt(vec![HirStmt::Break], None);
        let (mut r, mut b, mut c) = (false, false, false);
        stmt_exit_kinds(&break_only, false, &mut r, &mut b, &mut c);
        assert!((r, b, c) == (false, true, false));
        assert!(!stmt_reads_place(&break_only, 0, &src));

        let ret_with_read = if_stmt(vec![read_acc_items(), HirStmt::Return(Some(local(9)))], None);
        let (mut r, mut b, mut c) = (false, false, false);
        stmt_exit_kinds(&ret_with_read, false, &mut r, &mut b, &mut c);
        assert!((r, b, c) == (true, false, false));
        assert!(stmt_reads_place(&ret_with_read, 0, &src));

        let else_read = if_stmt(vec![HirStmt::Break], Some(vec![read_acc_items()]));
        assert!(stmt_reads_place(&else_read, 0, &src));

        let cont_only = if_stmt(vec![HirStmt::Continue], None);
        let (mut r, mut b, mut c) = (false, false, false);
        stmt_exit_kinds(&cont_only, false, &mut r, &mut b, &mut c);
        assert!((r, b, c) == (false, false, true));

        let defer_and_break = if_stmt(
            vec![HirStmt::Defer { body: vec![read_acc_items()] }, HirStmt::Break],
            None,
        );
        assert!(stmt_defers(&defer_and_break));

        // Sibling field read `acc.n` does NOT match `acc.items`.
        let else_sibling_read = if_stmt(
            vec![HirStmt::Break],
            Some(vec![HirStmt::Assign {
                target: local(9),
                value: field(local(0), 1),
            }]),
        );
        assert!(!stmt_reads_place(&else_sibling_read, 0, &src));
    }

    const TEST_ARRAY_TY: TypeId = TypeId(100);

    fn call_global(callee: &str, args: Vec<HirExpr>, ty: TypeId) -> HirExpr {
        HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr {
                    kind: HirExprKind::Global(callee.to_string()),
                    ty: TypeId::ANY,
                }),
                args,
            },
            ty,
        }
    }

    fn make_test_planner<'p>(
        foreign_readonly: &'p dyn Fn(&str, usize) -> bool,
        callee_param: &'p dyn Fn(&str, usize) -> Option<(&'p [HirStmt], usize)>,
        out: HashSet<usize>,
        out_struct: HashMap<usize, Vec<Vec<usize>>>,
    ) -> StoredArrayCopyPlanner<'p> {
        StoredArrayCopyPlanner {
            is_array: &|ty| ty == TEST_ARRAY_TY,
            is_deep_array: &|_| false,
            is_plain_array: &|ty| ty == TEST_ARRAY_TY,
            is_scalar_array: &|_| false,
            is_dict: &|_| false,
            is_ref: &|_| false,
            reaches: &|_, _| false,
            may_alias_class: &|_, _| true,
            global_may_alias_class: &|_| true,
            has_inject_ctor: &|_| true,
            has_contract_or_suspension: false,
            builtin_receiver: &|ty| ty == TEST_ARRAY_TY || ty == TypeId::I64,
            scalar_projection: &|_, _| false,
            ro: &|_, _, _| false,
            callee_param,
            mut_param: &|_, _| false,
            method_param: &|_, _, _| None,
            ufcs_receiver: &|_, _| None,
            method_self: &|_, _| None,
            method_self_mut: &|_, _| true,
            fn_body: &|_| None,
            global_reaches: &|_| false,
            reaching_global_name: &|_, _| false,
            is_tuple_field: &|_| false,
            foreign_callee: &|callee| callee.starts_with("imp_") || callee.starts_with("rt_") || callee.contains('.'),
            foreign_param_readonly: foreign_readonly,
            foreign_release_callee: &|callee, pos, nargs| {
                pos == 0 && nargs == 1 && is_runtime_release_callee(callee)
            },
            struct_arrays: &|_| vec![vec![0]],
            no_buffer: &|ty| ty == TypeId::I64 || ty == TypeId::BOOL || ty == TypeId::VOID || ty == TypeId::NIL,
            struct_field_ty: &|_, _| None,
            param_struct_escapes: &empty_escapes(),
            callee_param_info: callee_param,
            method_escape_info: &|_, _, _| None,
            escaping_unknown_callee: &|callee| callee.starts_with("imp_"),
            disjoint_cache: Default::default(),
            non_retaining_cache: Default::default(),
            external_sink_cache: Default::default(),
            out,
            out_deep: HashSet::new(),
            out_struct,
            escaping_agg_seen: None,
            takes: Default::default(),
            exempt: Vec::new(),
            step: 0,
            cur_step: 0,
            param_tys: &[],
            local_tys: &[],
            alias_origins: Default::default(),
            enum_ctor: &|_, _| false,
            is_pointer_identity_enum: &|_| false,
            stores: Default::default(),
            site: 0,
            cur: 0,
            site_end: Vec::new(),
            counting: false,
            param_count: 1,
            mut_params: &[],
            writes: Default::default(),
            owner_writes: Default::default(),
            owner_stack: Default::default(),
            owner_low: std::cell::Cell::new(usize::MAX),
            owner_pending: Default::default(),
            depth: Default::default(),
            rebind: None,
            hoisted_by_stmt: empty_hoisted(),
            cur_stmt_addr: 0,
            captured_locals: HashSet::new(),
            unaliased_class_roots: HashSet::new(),
            clean_direct_class_field_takes: HashSet::new(),
            entry_copied_params: empty_local_set(),
            preplanned_callee_copies: empty_local_set(),
        }
    }

    fn empty_local_set() -> &'static HashSet<usize> {
        static EMPTY: std::sync::OnceLock<HashSet<usize>> = std::sync::OnceLock::new();
        EMPTY.get_or_init(HashSet::new)
    }

    fn empty_hoisted() -> &'static HashMap<usize, Vec<usize>> {
        static EMPTY: std::sync::OnceLock<HashMap<usize, Vec<usize>>> = std::sync::OnceLock::new();
        EMPTY.get_or_init(HashMap::new)
    }

    fn empty_escapes() -> &'static HashMap<String, Vec<bool>> {
        static EMPTY: std::sync::OnceLock<HashMap<String, Vec<bool>>> = std::sync::OnceLock::new();
        EMPTY.get_or_init(HashMap::new)
    }

    #[test]
    fn foreign_param_readonly_controls_mutation_and_non_retaining_probes() {
        let arg_b = local(1);
        let call_ro = call_global("imp_reader", vec![arg_b.clone()], TypeId::I64);
        let call_unk = call_global("imp_unknown", vec![arg_b.clone()], TypeId::I64);
        let call_mixed_ro_first = call_global("imp_mixed", vec![arg_b.clone(), local(2)], TypeId::I64);
        let call_mixed_alias = call_global("imp_mixed", vec![arg_b.clone(), arg_b.clone()], TypeId::I64);

        let ro_fn = |callee: &str, pos: usize| {
            (callee == "imp_reader" && pos == 0) || (callee == "imp_mixed" && pos == 0)
        };
        let no_callees = |_: &str, _: usize| None;
        let planner = make_test_planner(&ro_fn, &no_callees, HashSet::new(), HashMap::new());
        let probe = Probe::Changes(&[], false, None);

        // Proven read-only imported reader is NOT treated as a write.
        assert!(!planner.expr_hits(&call_ro, 1, probe));
        // Unknown / uncertified imported callee STILL treated as a write.
        assert!(planner.expr_hits(&call_unk, 1, probe));
        // Mixed-param imported call: non-aliased read-only arg 0 is NOT a write,
        // while passing `b` at uncertified arg 1 STILL counts as a write!
        assert!(!planner.expr_hits(&call_mixed_ro_first, 1, probe));
        assert!(planner.expr_hits(&call_mixed_alias, 1, probe));
        // Other-arg read-only check fails closed when arg 1 is uncertified.
        assert!(!planner.callee_other_args_scalar_read_only("imp_mixed", &[arg_b.clone(), local(2)], 0));
        assert!(planner.callee_other_args_scalar_read_only("imp_reader", &[arg_b.clone()], 0));
        // Local wrapper passing `b` to proven read-only imported reader stays non-retaining,
        // while forwarding to an uncertified import stays retaining.
        let wrap_ro_body = vec![HirStmt::Expr(call_ro.clone())];
        let wrap_unk_body = vec![HirStmt::Expr(call_unk.clone())];
        assert!(planner.body_param_not_retained(&wrap_ro_body, 1, 0, true));
        assert!(!planner.body_param_not_retained(&wrap_unk_body, 1, 0, true));
    }

    #[test]
    fn foreign_param_readonly_respects_alias_write_and_indirect_calls() {
        let arg_b = local(1);
        let call_mixed_alias = call_global("imp_mixed", vec![arg_b.clone(), arg_b.clone()], TypeId::I64);
        let ro_fn = |callee: &str, pos: usize| callee == "imp_mixed" && pos == 0;
        let no_callees = |_: &str, _: usize| None;
        let planner = make_test_planner(&ro_fn, &no_callees, HashSet::new(), HashMap::new());
        let probe = Probe::Changes(&[], false, None);

        // Indirect function-value call MUST still be treated as a write.
        let indirect_call = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(local(5)),
                args: vec![arg_b.clone()],
            },
            ty: TypeId::I64,
        };
        assert!(planner.expr_hits(&indirect_call, 1, probe));

        // Trait/type-param static call MUST still be treated as a write.
        let trait_call = HirExpr {
            kind: HirExprKind::TypeParamStaticCall {
                type_param: "T".to_string(),
                trait_name: Some("Reader".to_string()),
                method: "read".to_string(),
                args: vec![arg_b.clone()],
            },
            ty: TypeId::I64,
        };
        assert!(planner.expr_hits(&trait_call, 1, probe));

        // Mixed imported call passing the same local at both positions writes.
        assert!(planner.expr_hits(&call_mixed_alias, 1, probe));
    }

    #[test]
    fn release_callees_are_neither_writes_nor_retaining_stores() {
        let arg_a = local(1);
        let call_rt_free = call_global("rt_array_free", vec![arg_a.clone()], TypeId::VOID);
        let call_rt_free_two_args = call_global("rt_array_free", vec![arg_a.clone(), local(2)], TypeId::VOID);
        let call_qualified_rt_free = call_global("Evil.rt_array_free", vec![arg_a.clone()], TypeId::VOID);
        let call_imp_unverified_release =
            call_global("imp_std__heap_release_sole_u32_array", vec![arg_a.clone()], TypeId::VOID);
        let call_imp_other = call_global("imp_unknown_sink", vec![arg_a.clone()], TypeId::VOID);
        let ro_fn = |_: &str, _: usize| false;

        // In-module wrapper calling unary `rt_array_free(a)` must scan as non-writing and non-retaining.
        let wrapper_body = vec![HirStmt::Expr(call_rt_free.clone())];
        let callee_param = |callee: &str, pos: usize| {
            if callee == "my_release_wrapper" && pos == 0 {
                Some((wrapper_body.as_slice(), 1usize))
            } else {
                None
            }
        };
        let planner = make_test_planner(&ro_fn, &callee_param, HashSet::new(), HashMap::new());
        let probe = Probe::Changes(&[], false, None);

        assert!(!planner.expr_hits(&call_rt_free, 1, probe));
        // Multi-arg, qualified static method, and unverified imported names MUST still count as writes.
        assert!(planner.expr_hits(&call_rt_free_two_args, 1, probe));
        assert!(planner.expr_hits(&call_qualified_rt_free, 1, probe));
        assert!(planner.expr_hits(&call_imp_unverified_release, 1, probe));
        assert!(planner.expr_hits(&call_imp_other, 1, probe));
        assert!(!planner.param_written(&wrapper_body, 1));
        assert!(planner.body_param_not_retained(&wrapper_body, 1, 0, false));
        assert!(planner.body_param_not_retained(&wrapper_body, 1, 0, true));
        let call_wrapper = call_global("my_release_wrapper", vec![arg_a.clone()], TypeId::VOID);
        assert!(!planner.expr_hits(&call_wrapper, 1, probe));
    }
}
