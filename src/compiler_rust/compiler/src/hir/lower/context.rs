use std::collections::{HashMap, HashSet};

use simple_parser::ast::{Mutability, ReferenceCapability};

use super::super::types::{LocalVar, TypeId};

/// What proves the type of one element of a lambda's array-literal result:
/// the lambda's own parameter at that position, or a concrete element type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayElemProof {
    Param(usize),
    Typed(TypeId),
}

/// Context for contract expression lowering
#[derive(Debug, Clone, Default)]
pub(super) struct ContractLoweringContext {
    /// Postcondition binding name (e.g., "ret" in out(ret):)
    pub postcondition_binding: Option<String>,
    /// Error postcondition binding name (e.g., "err" in out_err(err):)
    pub error_binding: Option<String>,
}

pub(super) struct FunctionContext {
    pub locals: Vec<LocalVar>,
    pub local_map: HashMap<String, usize>,
    /// Local slots introduced by named generic function declarations.
    pub generic_function_slots: std::collections::HashSet<usize>,
    /// Defaults of the lambda or nested `fn` an immutable local holds, by slot.
    /// `lower_call` fills the arguments a direct call leaves out.
    pub closure_param_defaults: HashMap<usize, Vec<Option<simple_parser::ast::Expr>>>,
    /// Slots of `closure_param_defaults` that need them, and whether the lambda
    /// lowered next is the value of a `val` or a nested `fn`. Native code cannot fill a
    /// default through a function value, so any other use of one is refused.
    pub default_lambda_slots: std::collections::HashSet<usize>,
    pub lowering_val_lambda: bool,
    /// The identifier lowered next is the callee of a direct call.
    pub lowering_direct_callee: bool,
    pub return_type: TypeId,
    /// Contract context for binding names (None when not in contract lowering)
    pub contract_ctx: Option<ContractLoweringContext>,
    /// Capability tracking for each local variable (local_id -> capability)
    pub local_capabilities: HashMap<usize, ReferenceCapability>,
    /// Whether this function has an implicit self parameter (is a method)
    pub has_self: bool,
    /// Whether this is a mutable method (uses `me` keyword instead of `fn`)
    /// Mutable methods can modify self and the changes persist
    pub is_me_method: bool,
    /// local name -> DECLARED return type name of the static call that
    /// initialized it (`var c = CompilerConfig.from_env()` -> "CompilerConfig").
    ///
    /// Deliberately NOT stored in `LocalVar::type_name_hint`: that field is also
    /// read by DI resolution (`mir/lower/lowering_di.rs`) and `security.rs`, and
    /// widening it with a call-derived name would change those unrelated
    /// decisions. This map is consulted in exactly one place — the ANY-receiver
    /// fallback in `expr/access.rs` — and is scoped to one function.
    pub static_call_type_hints: HashMap<String, String>,
    /// Unit identity of locals for SPL-UNIT-002: `Some(unit)` = a record unit,
    /// `None` = a known raw scalar; absent = unknown (never checked).
    pub local_unit_kinds: HashMap<String, Option<String>>,
    /// Declared (or statically inferred) simple type name of locals that are
    /// not units, so SPL-UNIT-002 can follow `p.field` / `p.method()`.
    pub local_type_names: HashMap<String, String>,
    /// Unit signature of locals bound to a lambda: typed params and the unit
    /// identity of the body, for SPL-UNIT-002 at `f(x)`.
    pub local_lambda_unit_sigs: HashMap<String, (Vec<(String, Option<String>)>, super::type_registration::UnitKind)>,
    /// Declared payload types for Result locals, keyed by local slot.
    ///
    /// The ordinary local type stores the runtime carrier (i64), so property
    /// lowering needs this metadata to preserve Result<T, E>.ok / .err.
    /// Slots keep shadowed bindings distinct.
    pub result_projection_types: HashMap<usize, (TypeId, TypeId)>,
    /// `val`s that hold a top-level function, or a lambda whose captures no two
    /// threads can share a part of. Any other function value is refused by `spawn`.
    pub thread_safe_functions: std::collections::HashSet<usize>,
    /// Declared trait identity of the PAYLOAD of an `Option<Trait>` local
    /// (`reducer: Ident?`), keyed by local slot. Never stored on the optional
    /// local itself (`reducer.is_some()` must not qualify as `Ident.is_some`);
    /// only an if-let / match payload binding inherits it as its
    /// `trait_dispatch_owner`, so the payload call lowers to vtable dispatch.
    pub optional_trait_payloads: HashMap<usize, crate::hir::HirTraitDispatch>,
    /// Presence-guard narrowing (`if x.?:`): the payload shadow local of `x`,
    /// keyed to its two Option-typed views `(view, subject)`. `subject` is the
    /// original Option local; `view` is a `T?` local holding the unwrapped
    /// payload, used where the name escapes as a value to an untyped slot.
    /// See `Lowerer::narrowed_value_use`.
    pub narrowed_option_views: HashMap<usize, (usize, usize)>,
    /// Reverse of `narrowed_option_views`: view slot -> payload shadow slot.
    pub narrowed_view_payloads: HashMap<usize, usize>,
    /// Live value uses per view slot; the view's `let` is emitted only when
    /// this is non-zero.
    pub narrowed_view_uses: HashMap<usize, usize>,
    /// Option locals proven present at the point under lowering: subjects of
    /// an enclosing `if x.?:` / `is_some()` / `!= nil` then-block (or an
    /// absence test's else-block), of an `elif`/`while` presence test, of an
    /// earlier absence test in an `elif`/`else` body, and of a diverging
    /// absence guard for the rest of its block. Recorded whether or not the
    /// subject narrows (an erased generic `T?` payload does not). An
    /// assignment to the local overwrites its entries with `usize::MAX`.
    pub presence_guarded: Vec<usize>,
    /// Field-place keys (`self.v`, `x.field`) proven present by the same
    /// guards as `presence_guarded`, for the generic E1003 path only. A
    /// dotted key names the place, not a local slot. An assignment to the
    /// place, or any method call on its root receiver (a method can reset
    /// the field), overwrites its entries with an empty string. TODO 1222.
    pub presence_guarded_places: Vec<String>,
    /// Nesting depth of `unsafe:` blocks currently being lowered. Non-zero
    /// means the expression under lowering sits inside an unsafe region, which
    /// is the only place `T? as <numeric>` is admitted
    /// (nil-only-in-unsafe, bug optional_as_cast_yields_zero_2026_11_09).
    pub unsafe_depth: usize,
    /// Locals (by index) whose type could not be inferred because they hold an
    /// unannotated parameter or the result of an uninstantiated unannotated
    /// function; the value names the origin and the callee still to be judged
    /// (see `implicit_generic.rs`).
    pub uninferred_locals: HashMap<usize, (String, Option<String>)>,
    /// Signature an open lambda local (`val t = \x: x`, typed `fn(_) -> _`)
    /// was bound to when it was written into a concretely typed function
    /// local, keyed by local slot (todo 1110: an unannotated position binds
    /// ONCE). Only the write and arm checks read it; the local keeps its own
    /// type, so call boundaries are unchanged.
    pub fn_local_resolved_sigs: HashMap<usize, TypeId>,
    /// Canonical origin local slot for immutable aliases of closure locals
    /// (`val g = e`): every alias shares one slot in `fn_local_resolved_sigs`
    /// and `fn_locals_literal_tail_only`.
    pub fn_local_origins: HashMap<usize, usize>,
    /// Immutable lambda-closure locals whose result holds an array literal
    /// and whose body has no explicit `return`: the only closures whose
    /// result may match a declared unsized array by its tail type alone
    /// (`closure_literal_result_fits`).
    pub fn_locals_literal_tail_only: std::collections::HashSet<usize>,
    /// Explicit early-`return` expression types collected from a lambda closure's
    /// body, keyed by local slot (propagated across local aliases and
    /// reassignments). Every fn-typed slot (call argument, annotated binding,
    /// assignment, struct field, function return, `if`/`match` join) judges all
    /// recorded early returns against the slot's declared result type.
    pub fn_local_early_returns: HashMap<usize, Vec<TypeId>>,
    /// Immutable locals whose initializer is the named function itself or
    /// another immutable alias. A mutable local can change its callable.
    pub unproven_value_locals: std::collections::HashSet<usize>,
    pub stable_named_fn_locals: std::collections::HashSet<usize>,
    /// Parameter names of each known lambda local for named argument binding.
    pub fn_local_param_names: HashMap<usize, Vec<String>>,
    /// Parameter names of locals declared directly by a nested `fn` statement
    /// (not propagated to aliases). Per Decision 35, a nested `fn` called by
    /// its own name stays bound by name, while lambdas and aliases refuse named
    /// arguments with `[E-NAMED-ARG-FUNCTION-VALUE]`.
    pub nested_fn_param_names: HashMap<usize, Vec<String>>,
    /// Immutable locals bound directly to a lambda whose body is an array
    /// literal: what proves each element's type (todo 1146,
    /// `closure_open_array_result_fits`), keyed by local slot (aliases look
    /// it up through `canonical_fn_local`).
    pub fn_local_array_proofs: HashMap<usize, Vec<ArrayElemProof>>,
    /// Active lambda-body return expectation when lowering inside a lambda:
    /// - `None`: directly inside the enclosing function (`return` uses `return_type`).
    /// - `Some(None)`: inside a lambda with no contextual `fn(...) -> R` slot.
    /// - `Some(Some(ret))`: inside a lambda whose contextual slot expects `ret`.
    pub lambda_return_expected: Option<Option<TypeId>>,
    /// The active lambda declares its own result type (`fn(..) -> T: ..`):
    /// `lambda_return_expected` is that type and its values are converted to it.
    pub lambda_return_declared: bool,
    /// Immutable locals bound directly to an `x.?` exists-check (`val e = f().?`).
    /// They keep the 2026-11-09 nil-safe `.? == true/false` comparison, which
    /// the Optional-vs-bare E1003 rule exempts.
    pub exists_check_locals: std::collections::HashSet<usize>,
    /// Function-wide concrete signature inferred for an unannotated lambda
    /// local (`var f = \x: x; f = h.cb`), keyed by `&ast::LetStmt` address
    /// (todo 1121). Address-keyed so repeated names (including inlined BDD
    /// `it` bodies) never collide. Only fully resolved, non-conflicting,
    /// non-escaping candidates appear.
    pub inferred_lambda_sigs: HashMap<usize, TypeId>,
    /// `val x = a.pop()` (also `first`, `last`) whose scope tests `x` for
    /// presence: such a binding is `T?`. Keyed like `inferred_lambda_sigs`.
    pub tested_accessor_lets: HashSet<usize>,
    /// Locals of those bindings. A read is a checked `T`, except the reads of
    /// `tested_accessor_reads` and a value written into a `T?` place.
    pub tested_accessor_locals: HashSet<usize>,
    /// The identifiers in the presence tests of those bindings, by address.
    pub tested_accessor_reads: HashSet<usize>,
    /// The `val` slots whose declaration has a value: a later assignment is an
    /// error. `val x: T` without a value may be assigned.
    pub initialized_val_locals: std::collections::HashSet<usize>,
    /// True while lowering the function body's own tail block (or a trailing
    /// `if`/`match` arm of it), where a final bare expression is the implicit
    /// return value of the function.
    pub in_tail_block: bool,
    /// True when the enclosing function declares an explicit non-void return
    /// type (`-> T` where `T` is neither `()` nor `nil`), so a trailing
    /// `if`/`elif`/`else` chain in `in_tail_block` yields a value.
    pub has_declared_value_return: bool,
    /// True when the enclosing function carries a GPU device-kernel attribute
    /// (`@gpu`, `@gpu_kernel`, `@kernel`, `@cuda_kernel`, `@opencl_kernel`).
    pub is_gpu_kernel: bool,
    /// Unannotated local slots initialized from an erased-RuntimeValue extern
    /// or thin wrapper (`rt_enum_payload`, `rt_tuple_get`, etc.). Their `i64`
    /// type is a tagged runtime word, not a guaranteed scalar.
    pub erased_runtime_value_locals: std::collections::HashSet<usize>,
}

impl FunctionContext {
    pub fn new(return_type: TypeId) -> Self {
        Self {
            locals: Vec::new(),
            local_map: HashMap::new(),
            generic_function_slots: Default::default(),
            closure_param_defaults: Default::default(),
            default_lambda_slots: Default::default(),
            lowering_val_lambda: false,
            lowering_direct_callee: false,
            return_type,
            contract_ctx: None,
            local_capabilities: HashMap::new(),
            has_self: false,
            is_me_method: false,
            static_call_type_hints: HashMap::new(),
            local_unit_kinds: HashMap::new(),
            local_type_names: HashMap::new(),
            local_lambda_unit_sigs: HashMap::new(),
            result_projection_types: HashMap::new(),
            thread_safe_functions: std::collections::HashSet::new(),
            optional_trait_payloads: HashMap::new(),
            narrowed_option_views: HashMap::new(),
            narrowed_view_payloads: HashMap::new(),
            narrowed_view_uses: HashMap::new(),
            presence_guarded: Vec::new(),
            presence_guarded_places: Vec::new(),
            unsafe_depth: 0,
            uninferred_locals: HashMap::new(),
            fn_local_resolved_sigs: HashMap::new(),
            fn_local_origins: HashMap::new(),
            fn_locals_literal_tail_only: std::collections::HashSet::new(),
            fn_local_early_returns: HashMap::new(),
            unproven_value_locals: std::collections::HashSet::new(),
            stable_named_fn_locals: std::collections::HashSet::new(),
            fn_local_param_names: HashMap::new(),
            nested_fn_param_names: HashMap::new(),
            fn_local_array_proofs: HashMap::new(),
            lambda_return_expected: None,
            lambda_return_declared: false,
            exists_check_locals: std::collections::HashSet::new(),
            inferred_lambda_sigs: HashMap::new(),
            tested_accessor_lets: HashSet::new(),
            tested_accessor_locals: HashSet::new(),
            tested_accessor_reads: HashSet::new(),
            initialized_val_locals: std::collections::HashSet::new(),
            in_tail_block: false,
            has_declared_value_return: false,
            is_gpu_kernel: false,
            erased_runtime_value_locals: std::collections::HashSet::new(),
        }
    }

    /// Create a new function context for a method
    pub fn new_method(return_type: TypeId, is_me_method: bool) -> Self {
        Self {
            locals: Vec::new(),
            local_map: HashMap::new(),
            generic_function_slots: Default::default(),
            closure_param_defaults: Default::default(),
            default_lambda_slots: Default::default(),
            lowering_val_lambda: false,
            lowering_direct_callee: false,
            return_type,
            contract_ctx: None,
            local_capabilities: HashMap::new(),
            has_self: true,
            is_me_method,
            static_call_type_hints: HashMap::new(),
            local_unit_kinds: HashMap::new(),
            local_type_names: HashMap::new(),
            local_lambda_unit_sigs: HashMap::new(),
            result_projection_types: HashMap::new(),
            thread_safe_functions: std::collections::HashSet::new(),
            optional_trait_payloads: HashMap::new(),
            narrowed_option_views: HashMap::new(),
            narrowed_view_payloads: HashMap::new(),
            narrowed_view_uses: HashMap::new(),
            presence_guarded: Vec::new(),
            presence_guarded_places: Vec::new(),
            unsafe_depth: 0,
            uninferred_locals: HashMap::new(),
            fn_local_resolved_sigs: HashMap::new(),
            fn_local_origins: HashMap::new(),
            fn_locals_literal_tail_only: std::collections::HashSet::new(),
            fn_local_early_returns: HashMap::new(),
            unproven_value_locals: std::collections::HashSet::new(),
            stable_named_fn_locals: std::collections::HashSet::new(),
            fn_local_param_names: HashMap::new(),
            nested_fn_param_names: HashMap::new(),
            fn_local_array_proofs: HashMap::new(),
            lambda_return_expected: None,
            lambda_return_declared: false,
            exists_check_locals: std::collections::HashSet::new(),
            inferred_lambda_sigs: HashMap::new(),
            tested_accessor_lets: HashSet::new(),
            tested_accessor_locals: HashSet::new(),
            tested_accessor_reads: HashSet::new(),
            initialized_val_locals: std::collections::HashSet::new(),
            in_tail_block: false,
            has_declared_value_return: false,
            is_gpu_kernel: false,
            erased_runtime_value_locals: std::collections::HashSet::new(),
        }
    }

    pub fn canonical_fn_local(&self, mut idx: usize) -> usize {
        let mut steps = 0usize;
        while let Some(&parent) = self.fn_local_origins.get(&idx) {
            if parent == idx || steps >= self.locals.len() {
                break;
            }
            idx = parent;
            steps += 1;
        }
        idx
    }

    /// (Re)bind the SPL-UNIT-002 facts of a local; `None` clears a fact so a
    /// rebinding never inherits the previous binding's identity.
    pub fn bind_local_unit_facts(
        &mut self,
        name: &str,
        unit_kind: Option<Option<String>>,
        type_name: Option<String>,
        lambda_sig: Option<(Vec<(String, Option<String>)>, super::type_registration::UnitKind)>,
    ) {
        match unit_kind {
            Some(kind) => self.local_unit_kinds.insert(name.to_string(), kind),
            None => self.local_unit_kinds.remove(name),
        };
        match type_name {
            Some(n) => self.local_type_names.insert(name.to_string(), n),
            None => self.local_type_names.remove(name),
        };
        match lambda_sig {
            Some(sig) => self.local_lambda_unit_sigs.insert(name.to_string(), sig),
            None => self.local_lambda_unit_sigs.remove(name),
        };
    }

    pub fn add_local(&mut self, name: String, ty: TypeId, mutability: Mutability) -> usize {
        self.add_local_with_inject(name, ty, mutability, false)
    }

    /// Add a local variable with optional inject flag (for parameters) (#1013)
    pub fn add_local_with_inject(&mut self, name: String, ty: TypeId, mutability: Mutability, inject: bool) -> usize {
        self.add_local_full(name, ty, None, mutability, inject, false)
    }

    pub fn add_local_with_inject_and_type_hint(
        &mut self,
        name: String,
        ty: TypeId,
        type_name_hint: Option<String>,
        mutability: Mutability,
        inject: bool,
    ) -> usize {
        self.add_local_full(name, ty, type_name_hint, mutability, inject, false)
    }

    /// Add a local variable with all options (inject, ghost)
    pub fn add_local_full(
        &mut self,
        name: String,
        ty: TypeId,
        type_name_hint: Option<String>,
        mutability: Mutability,
        inject: bool,
        is_ghost: bool,
    ) -> usize {
        let index = self.locals.len();
        self.unproven_value_locals.remove(&self.locals.len());
        self.stable_named_fn_locals.remove(&self.locals.len());
        self.locals.push(LocalVar {
            name: name.clone(),
            ty,
            type_name_hint,
            trait_dispatch_owner: None,
            mutability,
            borrowed_mut: false,
            inject,
            is_ghost,
        });
        self.local_map.insert(name, index);
        index
    }

    pub fn lookup(&self, name: &str) -> Option<usize> {
        self.local_map.get(name).copied()
    }

    /// Restore a NAME->slot mapping to what it was before a scoped binding.
    ///
    /// `add_local_full` does `local_map.insert(name, index)`, which OVERWRITES
    /// any outer binding of that name permanently — there is no scope stack
    /// here. For a construct whose binding is supposed to be scoped (a `for`
    /// loop variable), the lowerer snapshots `lookup(name)` first and calls this
    /// afterwards to put the mapping back.
    ///
    /// Only the NAME MAPPING is restored. The `locals` slot itself is
    /// deliberately left in place: slot indices are already embedded in the
    /// lowered body, so removing or reusing the slot would invalidate them.
    /// Leaving a dead slot allocated is correct and costs one entry per loop.
    ///
    /// See doc/08_tracking/bug/for_loop_variable_leaks_into_enclosing_scope_2026-08-04.md
    pub fn restore_name_binding(&mut self, name: &str, previous: Option<usize>) {
        match previous {
            Some(index) => {
                self.local_map.insert(name.to_string(), index);
            }
            None => {
                self.local_map.remove(name);
            }
        }
    }

    /// Get a local variable by index
    pub fn get_local(&self, index: usize) -> Option<&LocalVar> {
        self.locals.get(index)
    }

    /// Check if the given name is the postcondition binding
    pub fn is_postcondition_binding(&self, name: &str) -> bool {
        if let Some(ref ctx) = self.contract_ctx {
            if let Some(ref binding) = ctx.postcondition_binding {
                return binding == name;
            }
        }
        false
    }

    /// Check if the given name is the error postcondition binding
    pub fn is_error_binding(&self, name: &str) -> bool {
        if let Some(ref ctx) = self.contract_ctx {
            if let Some(ref binding) = ctx.error_binding {
                return binding == name;
            }
        }
        false
    }

    /// Set the capability for a local variable
    pub fn set_local_capability(&mut self, local_index: usize, capability: ReferenceCapability) {
        self.local_capabilities.insert(local_index, capability);
    }

    /// Get the capability for a local variable (defaults to Shared if not set)
    pub fn get_local_capability(&self, local_index: usize) -> ReferenceCapability {
        self.local_capabilities
            .get(&local_index)
            .copied()
            .unwrap_or(ReferenceCapability::Shared)
    }

    /// Check if a local variable has mutation capability (Exclusive or Isolated)
    pub fn has_mut_capability(&self, local_index: usize) -> bool {
        self.get_local_capability(local_index).allows_mutation()
    }
}
