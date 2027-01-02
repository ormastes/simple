//! What a call may write: which structs and containers the body it runs, and
//! every body that one calls, stores into. A loop over `xs` or a `val m = xs[i]`
//! needs no copy across a call that provably leaves the elements and the list
//! alone (`for x in xs: self.one(x)` where `one` only counts).
//! Everything unknown counts as a write: a trait or `any` receiver, a function
//! value, an extern, an imported or generic function.
//! Bug: doc/08_tracking/bug/db/seed_loop_copies_list_across_harmless_call_2026-12-31.sdn

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::array_move::{expr_children, stmt_direct_exprs};
use super::lowering_core::MirLowerer;
use crate::hir::{HirExpr, HirExprKind, HirFunction, HirModule, HirStmt, HirType, TypeId};

/// One store: the block written into, and the type of the slot replaced.
type Write = (TypeId, TypeId);

/// What the text of one function does itself, and which functions it calls.
#[derive(Default)]
pub(super) struct DirectEffects {
    writes: HashSet<Write>,
    calls: HashSet<String>,
}

/// A type by spelling, and the spellings of all types a value of it can hold,
/// itself included. The registry gives one type several ids, so ids do not
/// decide whether two types are the same.
pub(super) struct TypeSpan {
    key: String,
    holds: HashSet<String>,
}

#[derive(Default)]
pub(super) struct CallWrites {
    /// Names whose call runs exactly the body in `hir_functions_by_name`.
    single_body: HashSet<String>,
    direct: HashMap<String, Option<Rc<DirectEffects>>>,
    total: HashMap<String, Option<Rc<HashSet<Write>>>>,
    spans: HashMap<TypeId, Option<Rc<TypeSpan>>>,
}

/// Functions one call may lead to before it counts as unknown.
const MAX_CALLEES: usize = 400;

impl<'a> MirLowerer<'a> {
    pub(super) fn reset_call_writes(&mut self, hir: &HirModule) {
        let single_body = self.single_body_names(hir);
        *self.call_writes.borrow_mut() = CallWrites {
            single_body,
            ..Default::default()
        };
    }

    /// Functions and `T.m` methods with one definition that a call of the name
    /// always runs, by the gates of `compute_borrow_summary`.
    fn single_body_names(&self, hir: &HirModule) -> HashSet<String> {
        let (Some(registry), true) = (self.type_registry, hir.aop_advices.is_empty()) else {
            return HashSet::new();
        };
        let tails = super::object_borrow::QualifiedTails::new(&hir.functions);
        let bound_to_name = |func: &HirFunction| match func.name.split_once('.') {
            None => super::array_move::borrow_summary_name_ok(&func.name),
            Some((owner, method)) => {
                !self.trait_infos.is_some_and(|infos| infos.contains_key(owner))
                    && func.params.first().is_some_and(|p| {
                        p.name == "self"
                            && super::object_borrow::receiver_method_key(registry, p.ty, method).as_deref()
                                == Some(func.name.as_str())
                    })
                    && self
                        .find_trait_for_method_on_receiver(method, Some(owner), func.params.len() - 1)
                        .is_none()
            }
        };
        hir.functions
            .iter()
            .filter(|func| {
                let name = func.name.as_str();
                !self.repeated_function_names.contains(name)
                    && !self.extern_fn_name_set.contains(name)
                    && !self.imported_function_names.contains(name)
                    && !self.function_value_globals.contains(name)
                    && !self.private_dup_overloads.contains_key(name)
                    && !name.starts_with("rt_")
                    && !name.starts_with("__")
                    && crate::method_registry::GLOBAL_REGISTRY.compatibility_alias(name).is_none()
                    && crate::codegen::instr::calls::sffi_alias_target(name).is_none()
                    && !crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name)
                    && !tails.conflicts(name)
                    && super::array_move::borrow_summary_def_ok(func)
                    // Assigning to a `&mut` parameter replaces the caller's value.
                    && !func.params.iter().any(|p| p.borrowed_mut)
                    && !super::returned_struct_free::has_transient_scope_control(&func.body)
                    && bound_to_name(func)
            })
            .map(|func| func.name.clone())
            .collect()
    }

    /// The one body the call `e` runs, or `None` when that is not known.
    /// `inside`: the function `e` stands in; `None` for the one being lowered.
    pub(super) fn known_call_body(&self, e: &HirExpr, inside: Option<&HirFunction>) -> Option<&HirFunction> {
        let (name, nargs) = match &e.kind {
            HirExprKind::Call { func, args } => match &func.kind {
                HirExprKind::Global(name) => (name.clone(), args.len()),
                _ => return None,
            },
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if matches!(receiver.kind, HirExprKind::Local(l) if self.local_is_trait_typed(l, inside)) {
                    return None;
                }
                let key = super::object_borrow::receiver_method_key(self.type_registry?, receiver.ty, method)?;
                (key, args.len() + 1)
            }
            _ => return None,
        };
        if !self.call_writes.borrow().single_body.contains(&name) {
            return None;
        }
        self.hir_functions_by_name
            .get(&name)
            .filter(|f| f.params.len() == nargs)
    }

    fn local_is_trait_typed(&self, local: usize, inside: Option<&HirFunction>) -> bool {
        let is_trait = |name: &String| self.trait_infos.is_some_and(|infos| infos.contains_key(name));
        match inside {
            None => {
                self.local_trait_dispatch.contains_key(&local)
                    || self.local_type_name_hints.get(&local).is_some_and(is_trait)
            }
            Some(func) => func
                .params
                .iter()
                .chain(&func.locals)
                .nth(local)
                .is_none_or(|l| l.trait_dispatch_owner.is_some() || l.type_name_hint.as_ref().is_some_and(is_trait)),
        }
    }

    /// True when the call `e` can neither change nor hand out anything in
    /// `watched`: it writes no block of these types and fills no slot that can
    /// hold one. With `true` a type also stands for all types inside it.
    pub(super) fn call_leaves_alone(&self, e: &HirExpr, watched: &[(TypeId, bool)]) -> bool {
        let spans = watched.iter().map(|(ty, inside)| Some((self.type_span(*ty)?, *inside)));
        let Some(watched) = spans.collect::<Option<Vec<_>>>() else {
            return false;
        };
        let holds_none = |ty: TypeId| {
            self.type_span(ty)
                .is_some_and(|span| watched.iter().all(|(w, _)| !span.holds.contains(&w.key)))
        };
        // `ns.map(inc)`, with nothing watched in `ns` or in the result.
        if let HirExprKind::MethodCall { receiver, method, args, .. } = &e.kind {
            if self.is_builtin_container(receiver.ty) {
                let mutates_watched_inner = !super::array_move::READ_ONLY_CONTAINER_METHODS.contains(&method.as_str())
                    && !matches!(
                        method.as_str(),
                        "map"
                            | "filter"
                            | "flat_map"
                            | "fold"
                            | "reduce"
                            | "any"
                            | "all"
                            | "find"
                            | "zip"
                            | "enumerate"
                    )
                    && self.type_span(receiver.ty).is_none_or(|span| {
                        watched
                            .iter()
                            .any(|(w, inside)| *inside && w.holds.contains(&span.key))
                    });
                return !mutates_watched_inner
                    && holds_none(receiver.ty)
                    && holds_none(e.ty)
                    && args
                        .iter()
                        .all(|a| Self::is_scalar_or_text(a.ty) || self.function_value_writes_nothing(a));
            }
        }
        let Some(func) = self.known_call_body(e, None) else {
            return false;
        };
        holds_none(func.return_type)
            && self.function_writes(&func.name).is_some_and(|writes| {
                writes.iter().all(|(owner, slot)| {
                    // The owner may hold a callback or an `any`: only the slot is replaced.
                    holds_none(*slot)
                        && self.type_key_and_parts(*owner).is_some_and(|(key, _)| {
                            watched
                                .iter()
                                .all(|(w, inside)| w.key != key && !(*inside && w.holds.contains(&key)))
                        })
                })
            })
    }

    /// True when `e` names a function that gets only numbers and text and
    /// stores into nothing at all: a builtin may call it (`ns.map(inc)`).
    pub(super) fn function_value_writes_nothing(&self, e: &HirExpr) -> bool {
        let HirExprKind::Global(name) = &e.kind else {
            return false;
        };
        if !self.call_writes.borrow().single_body.contains(name) {
            return false;
        }
        self.hir_functions_by_name
            .get(name)
            .is_some_and(|func| func.params.iter().all(|p| Self::is_scalar_or_text(p.ty)))
            && self.function_writes(name).is_some_and(|writes| writes.is_empty())
    }

    /// All stores a call of `name` can make, `None` when unknown.
    fn function_writes(&self, name: &str) -> Option<Rc<HashSet<Write>>> {
        if let Some(known) = self.call_writes.borrow().total.get(name) {
            return known.clone();
        }
        let mut seen = HashSet::from([name.to_string()]);
        let mut stack = vec![name.to_string()];
        let mut writes = HashSet::new();
        let mut known = true;
        while let Some(next) = stack.pop() {
            let Some(effects) = self.direct_effects(&next).filter(|_| seen.len() <= MAX_CALLEES) else {
                known = false;
                break;
            };
            writes.extend(effects.writes.iter().copied());
            for callee in &effects.calls {
                if seen.insert(callee.clone()) {
                    stack.push(callee.clone());
                }
            }
        }
        let result = known.then(|| Rc::new(writes));
        self.call_writes
            .borrow_mut()
            .total
            .insert(name.to_string(), result.clone());
        result
    }

    fn direct_effects(&self, name: &str) -> Option<Rc<DirectEffects>> {
        if let Some(known) = self.call_writes.borrow().direct.get(name) {
            return known.clone();
        }
        // A function that is met again while it is scanned (`ns.map(itself)`) is unknown.
        self.call_writes.borrow_mut().direct.insert(name.to_string(), None);
        let mut effects = DirectEffects::default();
        let result = self
            .hir_functions_by_name
            .get(name)
            .filter(|func| self.scan_effects(func, &mut effects))
            .map(|_| Rc::new(effects));
        self.call_writes
            .borrow_mut()
            .direct
            .insert(name.to_string(), result.clone());
        result
    }

    /// False when `func` may do something this scan does not follow.
    fn scan_effects(&self, func: &HirFunction, out: &mut DirectEffects) -> bool {
        // Operators, `print` of a struct and callbacks run code without a call.
        if self.stmts_run_hidden_code(&func.body) {
            return false;
        }
        let mut known = true;
        super::returned_struct_free::visit_lists(&func.body, &mut |list| {
            for stmt in list {
                known = known
                    && match stmt {
                        HirStmt::Assign { target, .. } => {
                            if matches!(target.kind, HirExprKind::Local(l) if l < func.params.len()) {
                                out.writes.insert((target.ty, target.ty));
                            }
                            Self::store_into(target, out)
                        }
                        HirStmt::Let { .. }
                        | HirStmt::Return(_)
                        | HirStmt::Expr(_)
                        | HirStmt::If { .. }
                        | HirStmt::Loop { .. }
                        | HirStmt::Break
                        | HirStmt::Continue
                        | HirStmt::Assert { .. } => true,
                        HirStmt::While { invariants, .. } | HirStmt::For { invariants, .. } => invariants.is_empty(),
                        _ => false,
                    }
                    && stmt_direct_exprs(stmt)
                        .into_iter()
                        .all(|e| self.scan_expr_effects(e, func, out));
            }
        });
        known
    }

    fn scan_expr_effects(&self, e: &HirExpr, func: &HirFunction, out: &mut DirectEffects) -> bool {
        let known = match &e.kind {
            // Its statements are visited as a list of their own.
            HirExprKind::Block(_) => return true,
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil
            | HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::Binary { .. }
            | HirExprKind::Unary { .. }
            | HirExprKind::FieldAccess { .. }
            | HirExprKind::Index { .. }
            | HirExprKind::Tuple(_)
            | HirExprKind::Array(_)
            | HirExprKind::ArrayRepeat { .. }
            | HirExprKind::Dict(_)
            | HirExprKind::StructInit { .. }
            | HirExprKind::If { .. }
            | HirExprKind::Cast { .. }
            | HirExprKind::LetIn { .. } => true,
            HirExprKind::BuiltinCall { name, args } => {
                matches!(
                    name.as_str(),
                    "rt_is_some"
                        | "rt_is_none"
                        | "rt_is_none_variant"
                        | "rt_is_present"
                        | "rt_enum_id"
                        | "rt_enum_discriminant"
                        | "rt_enum_check_variant"
                        | "rt_enum_payload"
                        | "rt_unwrap_or_self"
                        | "rt_unwrap_or_trap"
                        | "rt_value_is_nil"
                ) || args.iter().all(|a| Self::is_scalar_or_text(a.ty))
            }
            HirExprKind::Call { args, .. } if super::returned_struct_free::wrapper_ctor(e).is_some() => {
                return args.iter().all(|a| self.scan_expr_effects(a, func, out));
            }
            HirExprKind::Call { args, .. } => {
                let Some(callee) = self.known_call_body(e, Some(func)) else {
                    return false;
                };
                out.calls.insert(callee.name.clone());
                return args.iter().all(|a| self.scan_expr_effects(a, func, out));
            }
            HirExprKind::MethodCall { receiver, method, .. } => {
                if let Some(callee) = self.known_call_body(e, Some(func)) {
                    out.calls.insert(callee.name.clone());
                    true
                } else if Self::is_scalar_or_text(receiver.ty) {
                    true
                } else if self.is_builtin_container(receiver.ty) {
                    super::array_move::READ_ONLY_CONTAINER_METHODS.contains(&method.as_str()) || {
                        out.writes.insert((receiver.ty, receiver.ty));
                        !matches!(
                            receiver.kind,
                            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. }
                        ) || Self::store_into(receiver, out)
                    }
                } else {
                    false
                }
            }
            _ => false,
        };
        let mut children = Vec::new();
        expr_children(e, &mut children);
        known && children.into_iter().all(|c| self.scan_expr_effects(c, func, out))
    }

    /// Record the store into `target`, and into every place on the way to it:
    /// `a.b[i].c = v` may write `b` back into `a`. False for a target that is
    /// no place.
    fn store_into(target: &HirExpr, out: &mut DirectEffects) -> bool {
        let mut place = target;
        loop {
            match &place.kind {
                HirExprKind::FieldAccess { receiver, .. } | HirExprKind::Index { receiver, .. } => {
                    out.writes.insert((receiver.ty, place.ty));
                    place = receiver;
                }
                HirExprKind::Global(_) => {
                    out.writes.insert((place.ty, place.ty));
                    return true;
                }
                HirExprKind::Local(_) => return true,
                // `h.o!.n = 9`: the payload is a place inside `h.o`.
                HirExprKind::BuiltinCall { args, .. } if args.len() == 1 && !std::ptr::eq(place, target) => {
                    place = &args[0];
                }
                _ => return false,
            }
        }
    }

    pub(super) fn is_scalar_or_text(ty: TypeId) -> bool {
        Self::is_pure_primitive_scalar(ty) || ty == TypeId::STRING
    }

    /// `None` when a value of `ty` may hold something this module cannot name.
    fn type_span(&self, ty: TypeId) -> Option<Rc<TypeSpan>> {
        if let Some(known) = self.call_writes.borrow().spans.get(&ty) {
            return known.clone();
        }
        let mut holds = HashSet::new();
        let mut seen = HashSet::new();
        let mut stack = vec![ty];
        let mut known = true;
        while let Some(next) = stack.pop() {
            if seen.insert(next) {
                match self.type_key_and_parts(next) {
                    Some((key, parts)) => {
                        holds.insert(key);
                        stack.extend(parts);
                    }
                    None => {
                        known = false;
                        break;
                    }
                }
            }
        }
        let span = self
            .type_key_and_parts(ty)
            .filter(|_| known)
            .map(|(key, _)| Rc::new(TypeSpan { key, holds }));
        self.call_writes.borrow_mut().spans.insert(ty, span.clone());
        span
    }

    fn type_key_and_parts(&self, ty: TypeId) -> Option<(String, Vec<TypeId>)> {
        if ty == TypeId::ANY || !ty.is_known() {
            return None;
        }
        // All scalars share a spelling: a cast does not make another array.
        if Self::is_scalar_or_text(ty) || ty == TypeId::VOID || ty == TypeId::NIL {
            return Some(("#".to_string(), Vec::new()));
        }
        let key = |ty: &TypeId| self.type_key_and_parts(*ty).map(|(key, _)| key);
        let registry = self.type_registry?;
        Some(match registry.get(ty)? {
            HirType::Struct {
                name,
                fields,
                is_generic_template: false,
                type_bindings,
                ..
            } if !self.trait_infos.is_some_and(|infos| infos.contains_key(name)) => {
                let parts = fields.iter().map(|(_, f)| *f).chain(type_bindings.values().copied());
                (name.clone(), parts.collect())
            }
            HirType::Enum {
                name,
                variants,
                is_generic_template: false,
                type_bindings,
                ..
            } => {
                let payloads = variants.iter().flat_map(|(_, v)| v.iter().flatten().copied());
                (name.clone(), payloads.chain(type_bindings.values().copied()).collect())
            }
            HirType::Array { element, .. } => (format!("[{}]", key(element)?), vec![*element]),
            HirType::Dict { key: k, value } => (format!("{{{}:{}}}", key(k)?, key(value)?), vec![*k, *value]),
            HirType::Tuple(items) => {
                let keys = items.iter().map(key).collect::<Option<Vec<_>>>()?;
                (format!("({})", keys.join(",")), items.clone())
            }
            // `T?` holds the block of `T` itself.
            HirType::Pointer { inner, .. } => return self.type_key_and_parts(*inner),
            HirType::Void
            | HirType::Bool
            | HirType::Char
            | HirType::Int { .. }
            | HirType::Float { .. }
            | HirType::String
            | HirType::Nil
            | HirType::UnitType { .. } => ("#".to_string(), Vec::new()),
            _ => return None,
        })
    }
}
