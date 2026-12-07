//! Type guard for source compiled into the JIT sandbox.
//!
//! The seed's gradual typing admits a value of one representation into a slot
//! of another (`val p: P = n`, an integer passed for a struct parameter,
//! `any` bound to a struct name). Ordinary programs get away with it or crash;
//! in the sandbox it is a forged pointer, because compiled code dereferences
//! the slot by its declared type. This pass walks every value flow of a
//! lowered module and refuses the ones that change representation.
//!
//! It is called only by `rt_jit_sandbox_compile`
//! (interpreter_extern/jit_sandbox_native.rs). `simple run`, AOT and
//! bootstrap lowering never see it: the leniency it removes is load-bearing
//! there (hir/lower/module_lowering/function.rs, "seed aggregate typing not
//! authoritative").

use crate::hir::{BinOp, HirExpr, HirExprKind, HirFunction, HirModule, HirStmt, HirType, TypeId};

/// One place a value enters a typed slot.
#[derive(Debug, Clone)]
pub struct Flow {
    pub function: String,
    /// What kind of slot: `let`, `assign`, `return`, `argument`, ...
    pub site: String,
    pub slot: TypeId,
    pub value: TypeId,
    pub shape: ValueShape,
    /// Leading text of the value expression, for the flow dump.
    pub value_text: String,
}

/// What the walker needs to know about a value beyond its type.
#[derive(Debug, Clone, PartialEq)]
pub enum ValueShape {
    Other,
    /// `[]` or `{}`: lowering types it `any`, and it holds nothing.
    EmptyCollection,
    /// `Some(x)`: lowering types it `any`; the payload has this type.
    SomeOf(TypeId),
    /// A module function named as a value; true when one of its parameters
    /// is a heap type.
    FunctionValue(bool),
    /// A lambda literal expression (`expr.ty` is `body.ty`, not `HirType::Function`),
    /// carrying its declared/inferred `(params, ret)`.
    LambdaValue(Vec<TypeId>, TypeId),
}

/// One method call on a container, whose arguments enter its elements.
#[derive(Debug, Clone)]
pub struct ContainerCall {
    pub function: String,
    pub method: String,
    pub receiver: TypeId,
    pub args: Vec<TypeId>,
    pub arg_is_lambda: Vec<bool>,
}

/// One place compiled code reads through a value as a pointer.
#[derive(Debug, Clone)]
pub struct Deref {
    pub function: String,
    pub site: &'static str,
    pub receiver: TypeId,
}

#[derive(Default)]
struct Walk {
    flows: Vec<Flow>,
    derefs: Vec<Deref>,
    container_calls: Vec<ContainerCall>,
    /// Constructs the walker does not model; each is a refusal.
    unsupported: Vec<String>,
}

struct Ctx<'a> {
    module: &'a HirModule,
    func: &'a HirFunction,
}

impl Ctx<'_> {
    fn local_type(&self, index: usize) -> TypeId {
        let params = self.func.params.len();
        if index < params {
            self.func.params[index].ty
        } else {
            self.func
                .locals
                .get(index - params)
                .map(|local| local.ty)
                .unwrap_or(TypeId::UNKNOWN)
        }
    }

    fn local_is_mutable(&self, index: usize) -> bool {
        let params = self.func.params.len();
        if index < params {
            self.func.params[index].mutability.is_mutable()
        } else {
            self.func
                .locals
                .get(index - params)
                .is_some_and(|local| local.mutability.is_mutable())
        }
    }

    fn local_name(&self, index: usize) -> &str {
        let params = self.func.params.len();
        if index < params {
            self.func.params[index].name.as_str()
        } else {
            self.func
                .locals
                .get(index - params)
                .map(|local| local.name.as_str())
                .unwrap_or("<local>")
        }
    }

    fn flow(&self, walk: &mut Walk, site: impl Into<String>, slot: TypeId, value: &HirExpr) {
        let shape = match &value.kind {
            HirExprKind::Array(items) | HirExprKind::VecLiteral(items) if items.is_empty() => {
                ValueShape::EmptyCollection
            }
            HirExprKind::Dict(pairs) if pairs.is_empty() => ValueShape::EmptyCollection,
            HirExprKind::Call { func, args }
                if args.len() == 1 && matches!(&func.kind, HirExprKind::Global(name) if name == "Some") =>
            {
                ValueShape::SomeOf(args[0].ty)
            }
            HirExprKind::Global(name) => match self.module.functions.iter().find(|f| &f.name == name) {
                Some(callee) => ValueShape::FunctionValue(
                    callee
                        .params
                        .iter()
                        .any(|param| class_of(self.module, param.ty) == Class::Heap),
                ),
                None => ValueShape::Other,
            },
            HirExprKind::Lambda { params, body, .. } => ValueShape::LambdaValue(
                params.iter().map(|(_, ty)| *ty).collect(),
                body.ty,
            ),
            _ => ValueShape::Other,
        };
        walk.flows.push(Flow {
            function: self.func.name.clone(),
            site: site.into(),
            slot,
            value: value.ty,
            shape,
            value_text: format!("{:?}", value.kind).chars().take(70).collect(),
        });
    }

    fn deref(&self, walk: &mut Walk, site: &'static str, receiver: &HirExpr) {
        walk.derefs.push(Deref {
            function: self.func.name.clone(),
            site,
            receiver: receiver.ty,
        });
    }

    fn unsupported(&self, walk: &mut Walk, what: &str) {
        walk.unsupported
            .push(format!("{what} in function '{}'", self.func.name));
    }
}

fn walk_block(ctx: &Ctx<'_>, walk: &mut Walk, stmts: &[HirStmt]) {
    for stmt in stmts {
        walk_stmt(ctx, walk, stmt);
    }
}

fn walk_stmt(ctx: &Ctx<'_>, walk: &mut Walk, stmt: &HirStmt) {
    match stmt {
        HirStmt::Let { ty, value, .. } => {
            if let Some(value) = value {
                ctx.flow(walk, "let", *ty, value);
                walk_expr(ctx, walk, value);
            }
        }
        HirStmt::Assign { target, value } => {
            match &target.kind {
                HirExprKind::Local(index) if !ctx.local_is_mutable(*index) => {
                    let name = ctx.local_name(*index);
                    ctx.unsupported(walk, &format!("assignment to immutable local '{name}'"));
                }
                HirExprKind::Global(name)
                    if !ctx.func.name.starts_with("__module_init")
                        && ctx.module.immutable_globals.contains(name) =>
                {
                    ctx.unsupported(walk, &format!("assignment to immutable global '{name}'"));
                }
                _ => {}
            }
            ctx.flow(walk, "assign", target.ty, value);
            walk_expr(ctx, walk, target);
            walk_expr(ctx, walk, value);
        }
        HirStmt::Return(value) => {
            if let Some(value) = value {
                ctx.flow(walk, "return", ctx.func.return_type, value);
                walk_expr(ctx, walk, value);
            }
        }
        HirStmt::Expr(expr) => walk_expr(ctx, walk, expr),
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            if !is_bool_type(ctx.module, condition.ty) {
                ctx.unsupported(walk, &format!("non-boolean if condition ({})", describe_type(ctx.module, condition.ty)));
            }
            walk_expr(ctx, walk, condition);
            walk_block(ctx, walk, then_block);
            if let Some(else_block) = else_block {
                walk_block(ctx, walk, else_block);
            }
        }
        HirStmt::While { condition, body, .. } => {
            if !is_bool_type(ctx.module, condition.ty) {
                ctx.unsupported(walk, &format!("non-boolean while condition ({})", describe_type(ctx.module, condition.ty)));
            }
            walk_expr(ctx, walk, condition);
            walk_block(ctx, walk, body);
        }
        HirStmt::For { iterable, body, .. } => {
            walk_expr(ctx, walk, iterable);
            walk_block(ctx, walk, body);
        }
        HirStmt::Loop { body, .. } => walk_block(ctx, walk, body),
        HirStmt::Defer { body } => walk_block(ctx, walk, body),
        HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } => {}
        HirStmt::Assert { condition, .. } | HirStmt::Assume { condition, .. } | HirStmt::Admit { condition, .. } => {
            walk_expr(ctx, walk, condition);
        }
        HirStmt::Calc { .. } => ctx.unsupported(walk, "calc proof"),
        HirStmt::InlineAsm { .. } => ctx.unsupported(walk, "inline assembly"),
    }
}

fn walk_exprs(ctx: &Ctx<'_>, walk: &mut Walk, exprs: &[HirExpr]) {
    for expr in exprs {
        walk_expr(ctx, walk, expr);
    }
}

fn walk_expr(ctx: &Ctx<'_>, walk: &mut Walk, expr: &HirExpr) {
    match &expr.kind {
        HirExprKind::Integer(_)
        | HirExprKind::Float(_)
        | HirExprKind::String(_)
        | HirExprKind::Bool(_)
        | HirExprKind::Nil
        | HirExprKind::Local(_)
        | HirExprKind::Global(_)
        | HirExprKind::ConstGeneric(_)
        | HirExprKind::ContractResult => {}
        HirExprKind::Binary { op, left, right } => {
            if matches!(
                op,
                BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq
            ) && !comparison_allowed(ctx.module, left.ty, right.ty)
            {
                ctx.unsupported(
                    walk,
                    &format!(
                        "incompatible comparison between {} and {}",
                        describe_type(ctx.module, left.ty),
                        describe_type(ctx.module, right.ty)
                    ),
                );
            }
            walk_expr(ctx, walk, left);
            walk_expr(ctx, walk, right);
        }
        HirExprKind::Unary { operand, .. } => walk_expr(ctx, walk, operand),
        HirExprKind::Call { func, args } => {
            match &func.kind {
                HirExprKind::Global(name) => {
                    if let Some(callee) = ctx.module.functions.iter().find(|f| &f.name == name) {
                        for (index, arg) in args.iter().enumerate() {
                            match callee.params.get(index) {
                                Some(param) => ctx.flow(walk, format!("argument {index} of {name}"), param.ty, arg),
                                None => ctx.unsupported(walk, "call with more arguments than parameters"),
                            }
                        }
                    } else if let Some((enum_name, variant)) = name.split_once("::") {
                        // An enum constructor: its arguments become the payload.
                        let payload = ctx.module.types.iter().find_map(|(_, ty)| match ty {
                            HirType::Enum { name, variants, .. } if name == enum_name => variants
                                .iter()
                                .find(|(known, _)| known == variant)
                                .map(|(_, payload)| payload.clone().unwrap_or_default()),
                            _ => None,
                        });
                        match payload {
                            Some(payload) => {
                                for (index, arg) in args.iter().enumerate() {
                                    match payload.get(index) {
                                        Some(slot) => ctx.flow(walk, format!("payload {index} of {name}"), *slot, arg),
                                        None => {
                                            ctx.unsupported(walk, "enum constructor with more arguments than fields")
                                        }
                                    }
                                }
                            }
                            None => ctx.unsupported(walk, "constructor of an unresolved enum variant"),
                        }
                    }
                }
                _ => {
                    // A call through a value: the callee is read as a closure.
                    ctx.deref(walk, "call through a value", func);
                    if let Some(HirType::Function { params, .. }) = ctx.module.types.get(func.ty) {
                        for (index, arg) in args.iter().enumerate() {
                            if let Some(param) = params.get(index) {
                                ctx.flow(walk, format!("argument {index} of a function value"), *param, arg);
                            }
                        }
                    }
                }
            }
            walk_expr(ctx, walk, func);
            walk_exprs(ctx, walk, args);
        }
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            // Structs and enums are user types (an optional is a pointer, not
            // an enum), so a method on either must be a function of this
            // module whose parameters are checked.
            let receiver_user = match ctx.module.types.get(receiver.ty) {
                Some(HirType::Struct { name, .. } | HirType::Enum { name, .. }) => Some(name.clone()),
                _ => None,
            };
            match receiver_user {
                Some(owner) => {
                    // A method of a user type must be a function of this
                    // module, so its parameters are known.
                    let qualified = format!("{owner}.{method}");
                    match ctx.module.functions.iter().find(|f| f.name == qualified) {
                        Some(callee) => {
                            let skip = callee.params.len().saturating_sub(args.len());
                            for (index, arg) in args.iter().enumerate() {
                                match callee.params.get(index + skip) {
                                    Some(param) => {
                                        ctx.flow(walk, format!("argument {index} of {qualified}"), param.ty, arg)
                                    }
                                    None => ctx.unsupported(walk, "method call with more arguments than parameters"),
                                }
                            }
                        }
                        None => ctx.unsupported(walk, "call of a method this module does not define"),
                    }
                }
                // A receiver of no known built-in type (`any`, a pointer) may
                // dispatch to a method of this module, whose arguments are
                // then unchecked.
                None if !matches!(
                    ctx.module.types.get(receiver.ty),
                    Some(
                        HirType::Array { .. }
                            | HirType::Dict { .. }
                            | HirType::String
                            | HirType::Bool
                            | HirType::Char
                            | HirType::Int { .. }
                            | HirType::Float { .. }
                    )
                ) && ctx.module.functions.iter().any(|f| f.name.ends_with(&format!(".{method}"))) =>
                {
                    ctx.unsupported(walk, "call of a method of this module on a receiver of unknown type")
                }
                None => walk.container_calls.push(ContainerCall {
                    function: ctx.func.name.clone(),
                    method: method.clone(),
                    receiver: receiver.ty,
                    args: args.iter().map(|arg| arg.ty).collect(),
                    arg_is_lambda: args
                        .iter()
                        .map(|arg| matches!(arg.kind, HirExprKind::Lambda { .. }))
                        .collect(),
                }),
            }
            walk_expr(ctx, walk, receiver);
            walk_exprs(ctx, walk, args);
        }
        HirExprKind::TypeParamStaticCall { .. } => ctx.unsupported(walk, "type-parameter static call"),
        HirExprKind::FieldAccess { receiver, .. } => {
            ctx.deref(walk, "field access", receiver);
            walk_expr(ctx, walk, receiver);
        }
        HirExprKind::Index { receiver, index } => {
            walk_expr(ctx, walk, receiver);
            walk_expr(ctx, walk, index);
        }
        HirExprKind::Tuple(items) => {
            if let Some(HirType::Tuple(types)) = ctx.module.types.get(expr.ty) {
                for (index, item) in items.iter().enumerate() {
                    if let Some(slot) = types.get(index) {
                        ctx.flow(walk, format!("tuple element {index}"), *slot, item);
                    }
                }
            }
            walk_exprs(ctx, walk, items);
        }
        HirExprKind::Array(items) | HirExprKind::VecLiteral(items) => {
            if let Some(HirType::Array { element, .. }) = ctx.module.types.get(expr.ty) {
                for item in items {
                    ctx.flow(walk, "array element", *element, item);
                }
            }
            walk_exprs(ctx, walk, items);
        }
        HirExprKind::ArrayRepeat { value, count } => {
            if let Some(HirType::Array { element, .. }) = ctx.module.types.get(expr.ty) {
                ctx.flow(walk, "array element", *element, value);
            }
            walk_expr(ctx, walk, value);
            walk_expr(ctx, walk, count);
        }
        HirExprKind::StructInit { ty, fields } => {
            match ctx.module.types.get(*ty) {
                Some(HirType::Struct { fields: declared, .. }) => {
                    for (index, value) in fields.iter().enumerate() {
                        match declared.get(index) {
                            Some((name, slot)) => ctx.flow(walk, format!("field '{name}'"), *slot, value),
                            None => ctx.unsupported(walk, "struct literal with more values than fields"),
                        }
                    }
                }
                _ => ctx.unsupported(walk, "struct literal of an unresolved type"),
            }
            walk_exprs(ctx, walk, fields);
        }
        HirExprKind::Dict(pairs) => {
            let slots = match ctx.module.types.get(expr.ty) {
                Some(HirType::Dict { key, value }) => Some((*key, *value)),
                _ => None,
            };
            for (key, value) in pairs {
                if let Some((key_slot, value_slot)) = slots {
                    ctx.flow(walk, "dict key", key_slot, key);
                    ctx.flow(walk, "dict value", value_slot, value);
                }
                walk_expr(ctx, walk, key);
                walk_expr(ctx, walk, value);
            }
        }
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            if !is_bool_type(ctx.module, condition.ty) {
                ctx.unsupported(walk, &format!("non-boolean if condition ({})", describe_type(ctx.module, condition.ty)));
            }
            walk_expr(ctx, walk, condition);
            ctx.flow(walk, "if value", expr.ty, then_branch);
            walk_expr(ctx, walk, then_branch);
            if let Some(else_branch) = else_branch {
                ctx.flow(walk, "else value", expr.ty, else_branch);
                walk_expr(ctx, walk, else_branch);
            }
        }
        HirExprKind::Block(stmts) => walk_block(ctx, walk, stmts),
        HirExprKind::UnsafeBlock { .. } => ctx.unsupported(walk, "unsafe block"),
        HirExprKind::Ref(_) | HirExprKind::Deref(_) | HirExprKind::PointerNew { .. } => {
            ctx.unsupported(walk, "pointer operation")
        }
        HirExprKind::Cast { expr: inner, target } => {
            ctx.flow(walk, "cast", *target, inner);
            walk_expr(ctx, walk, inner);
        }
        HirExprKind::Lambda { params, body, .. } => {
            // A lambda is called through an `any` value, where arguments are
            // not checked against its parameters.
            if params.iter().any(|(_, ty)| class_of(ctx.module, *ty) == Class::Heap) {
                ctx.unsupported(walk, "lambda with a parameter of a heap type");
            }
            walk_expr(ctx, walk, body);
        }
        HirExprKind::Yield(_) | HirExprKind::GeneratorCreate { .. } => ctx.unsupported(walk, "generator"),
        HirExprKind::FutureCreate { .. } | HirExprKind::Await(_) => ctx.unsupported(walk, "async operation"),
        HirExprKind::ActorSpawn { .. } => ctx.unsupported(walk, "actor operation"),
        HirExprKind::BuiltinCall { name, args } => {
            // A variant test with enum id 0 checks the index alone, so over a
            // subject that is not statically an enum (`any`, a struct) a value
            // of another enum passes and its payload is bound as this
            // pattern's type. Lowering only knows the identity from the
            // subject's static type, so refuse what it cannot check.
            if name == "rt_enum_check_variant"
                && matches!(args.get(1).map(|id| &id.kind), Some(HirExprKind::Integer(0)))
                && !args
                    .first()
                    .is_some_and(|subject| matches!(ctx.module.types.get(subject.ty), Some(HirType::Enum { .. })))
            {
                ctx.unsupported(walk, "enum pattern on a value whose enum is not known statically");
            }
            walk_exprs(ctx, walk, args)
        }
        HirExprKind::ContractOld(inner) => walk_expr(ctx, walk, inner),
        HirExprKind::GpuIntrinsic { .. } | HirExprKind::NeighborAccess { .. } => ctx.unsupported(walk, "GPU operation"),
        HirExprKind::LetIn { local_idx, value, body } => {
            ctx.flow(walk, "let", ctx.local_type(*local_idx), value);
            walk_expr(ctx, walk, value);
            walk_expr(ctx, walk, body);
        }
    }
}

fn walk_module(module: &HirModule) -> Walk {
    let mut walk = Walk::default();
    for func in &module.functions {
        let ctx = Ctx { module, func };
        walk_block(&ctx, &mut walk, &func.body);
        // A body that ends in an expression returns it.
        if let Some(HirStmt::Expr(tail)) = func.body.last() {
            ctx.flow(&mut walk, "tail return", func.return_type, tail);
        }
    }
    walk
}

/// A short name of `ty` for messages.
pub fn describe_type(module: &HirModule, ty: TypeId) -> String {
    if ty == TypeId::UNKNOWN {
        return "<unknown>".to_string();
    }
    match module.types.get(ty) {
        None => format!("<unregistered {}>", ty.0),
        Some(HirType::Struct { name, .. }) => format!("struct {name}"),
        Some(HirType::Enum { name, .. }) => format!("enum {name}"),
        Some(HirType::Array { element, .. }) => format!("[{}]", describe_type(module, *element)),
        Some(HirType::Int { bits, .. }) => format!("int{bits}"),
        Some(HirType::Float { bits }) => format!("float{bits}"),
        Some(HirType::Pointer { inner, .. }) => format!("pointer to {}", describe_type(module, *inner)),
        Some(HirType::Tuple(items)) => format!("tuple of {}", items.len()),
        Some(HirType::Dict { key, value }) => {
            format!(
                "dict<{}, {}>",
                describe_type(module, *key),
                describe_type(module, *value)
            )
        }
        Some(HirType::Function { params, .. }) => format!("fn of {}", params.len()),
        Some(other) => {
            let text = format!("{other:?}");
            text.split(|c: char| !c.is_alphanumeric())
                .next()
                .unwrap_or("?")
                .to_lowercase()
        }
    }
}

/// Every value flow and pointer read of `module`, one line each. For tests
/// and for deriving the rules below from what lowering really produces.
pub fn dump_sandbox_flows(module: &HirModule) -> Vec<String> {
    let walk = walk_module(module);
    let mut lines = Vec::new();
    for flow in &walk.flows {
        let optional = module.types.optional_inner(flow.slot).is_some();
        lines.push(format!(
            "flow {}: {} slot={}{} value={} expr={}",
            flow.function,
            flow.site,
            describe_type(module, flow.slot),
            if optional { " (optional)" } else { "" },
            describe_type(module, flow.value),
            flow.value_text,
        ));
    }
    for deref in &walk.derefs {
        lines.push(format!(
            "deref {}: {} receiver={}",
            deref.function,
            deref.site,
            describe_type(module, deref.receiver)
        ));
    }
    for call in &walk.container_calls {
        lines.push(format!(
            "container-call {}: .{} on {} args={:?}",
            call.function,
            call.method,
            describe_type(module, call.receiver),
            call.args
                .iter()
                .map(|arg| describe_type(module, *arg))
                .collect::<Vec<_>>()
        ));
    }
    for unsupported in &walk.unsupported {
        lines.push(format!("unsupported {unsupported}"));
    }
    lines
}

// ---------------------------------------------------------------------------
// Rules
// ---------------------------------------------------------------------------

/// How compiled code holds a value of a type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Class {
    /// A machine word that is never dereferenced: integers, bool, float, char.
    Scalar,
    /// A pointer compiled code or the runtime reads through.
    Heap,
    /// `any` or an unresolved type: nothing is known.
    Opaque,
    /// `void` and `nil`.
    Unit,
}

fn class_of(module: &HirModule, ty: TypeId) -> Class {
    if ty == TypeId::UNKNOWN {
        return Class::Opaque;
    }
    match module.types.get(ty) {
        None | Some(HirType::Any) => Class::Opaque,
        Some(HirType::Void | HirType::Nil) => Class::Unit,
        Some(HirType::Bool | HirType::Char | HirType::Int { .. } | HirType::Float { .. }) => Class::Scalar,
        // Everything else is a pointer, including kinds this pass does not
        // know by name.
        Some(_) => Class::Heap,
    }
}

/// Do two types have the same representation all the way down? Structs and
/// enums compare by name, because lowering can register one declaration
/// under two ids.
fn same_shape(module: &HirModule, a: TypeId, b: TypeId) -> bool {
    if a == b && a != TypeId::UNKNOWN {
        return true;
    }
    let (Some(left), Some(right)) = (module.types.get(a), module.types.get(b)) else {
        return false;
    };
    match (left, right) {
        (HirType::String, HirType::String) => true,
        (HirType::Struct { name: x, .. }, HirType::Struct { name: y, .. }) => x == y,
        (HirType::Enum { name: x, .. }, HirType::Enum { name: y, .. }) => x == y,
        (HirType::Array { element: x, .. }, HirType::Array { element: y, .. }) => same_shape(module, *x, *y),
        (HirType::Pointer { inner: x, .. }, HirType::Pointer { inner: y, .. }) => same_shape(module, *x, *y),
        (HirType::Tuple(x), HirType::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same_shape(module, *p, *q))
        }
        (HirType::LabeledTuple(x), HirType::LabeledTuple(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|((_, p), (_, q))| same_shape(module, *p, *q))
        }
        (HirType::Dict { key: k1, value: v1 }, HirType::Dict { key: k2, value: v2 }) => {
            same_shape(module, *k1, *k2) && same_shape(module, *v1, *v2)
        }
        (HirType::Function { params: p1, ret: r1 }, HirType::Function { params: p2, ret: r2 }) => {
            p1.len() == p2.len()
                && p1.iter().zip(p2).all(|(p, q)| same_shape(module, *p, *q))
                && same_shape(module, *r1, *r2)
        }
        _ => class_of(module, a) == Class::Scalar && class_of(module, b) == Class::Scalar,
    }
}

fn is_bool_type(module: &HirModule, ty: TypeId) -> bool {
    matches!(module.types.get(ty), Some(HirType::Bool))
}

fn comparison_allowed(module: &HirModule, left: TypeId, right: TypeId) -> bool {
    if same_shape(module, left, right) {
        return true;
    }
    if let Some(inner) = module.types.optional_inner(left) {
        if class_of(module, right) == Class::Unit || same_shape(module, inner, right) {
            return true;
        }
    }
    if let Some(inner) = module.types.optional_inner(right) {
        if class_of(module, left) == Class::Unit || same_shape(module, left, inner) {
            return true;
        }
    }
    false
}

/// May a value of type `value` (with `shape`) enter a slot of type `slot`?
fn may_enter(module: &HirModule, slot: TypeId, value: TypeId, shape: &ValueShape) -> bool {
    match class_of(module, slot) {
        // A non-scalar (heap pointer or `any`/opaque) must never enter a
        // scalar slot: compiled code reads the word directly as an integer/bool/float,
        // so allowing `any` lets a heap address leak into guest arithmetic.
        Class::Scalar => return class_of(module, value) == Class::Scalar,
        Class::Unit => return true,
        Class::Opaque => {
            // A function with heap parameters must not lose its type: a call
            // through `any` checks no argument.
            if *shape == ValueShape::FunctionValue(true) {
                return false;
            }
            if let ValueShape::LambdaValue(params, _) = shape {
                if params.iter().any(|param| class_of(module, *param) == Class::Heap) {
                    return false;
                }
            }
            return !matches!(
                module.types.get(value),
                Some(HirType::Function { params, .. })
                    if params.iter().any(|param| class_of(module, *param) == Class::Heap)
            );
        }
        Class::Heap => {
            if let (
                Some(HirType::Function { params: slot_params, ret: slot_ret }),
                ValueShape::LambdaValue(lam_params, lam_ret),
            ) = (module.types.get(slot), shape)
            {
                return lam_params.len() == slot_params.len()
                    && lam_params.iter().zip(slot_params).all(|(p, q)| same_shape(module, *p, *q))
                    && same_shape(module, *lam_ret, *slot_ret);
            }
        }
    }
    if same_shape(module, slot, value) {
        return true;
    }
    if let Some(inner) = module.types.optional_inner(slot) {
        if class_of(module, value) == Class::Unit || same_shape(module, inner, value) {
            return true;
        }
        if let ValueShape::SomeOf(payload) = shape {
            return may_enter(module, inner, *payload, &ValueShape::Other);
        }
    }
    if *shape == ValueShape::EmptyCollection {
        return matches!(
            module.types.get(slot),
            Some(HirType::Array { .. } | HirType::Dict { .. })
        );
    }
    false
}

/// Container methods whose first argument is a position, not an element.
const INDEXED_METHODS: &[&str] = &[
    "get",
    "at",
    "remove",
    "remove_at",
    "insert",
    "set",
    "take",
    "drop",
    "skip",
    "truncate",
    "reserve",
    "repeat",
    "rotate",
    "chunks",
    "windows",
];
/// Container methods that store an argument as an element.
const STORING_METHODS: &[&str] = &["push", "append", "insert", "set", "fill", "prepend", "unshift", "push_front"];

/// Container methods whose arguments are all positions.
const RANGE_METHODS: &[&str] = &["slice", "swap"];

fn container_call_violation(module: &HirModule, call: &ContainerCall) -> Option<String> {
    // The element types an argument may be meant for.
    let (elements, whole): (Vec<TypeId>, TypeId) = match module.types.get(call.receiver) {
        Some(HirType::Array { element, .. }) => (vec![*element], call.receiver),
        Some(HirType::Dict { key, value }) => (vec![*key, *value], call.receiver),
        _ => return None,
    };
    // Elements of `any` take every value. Scalar elements refuse a heap value
    // (its address would be read as a number), checked on the methods that
    // store an argument (`join` takes a text it never stores).
    let has_heap = elements.iter().any(|element| class_of(module, *element) == Class::Heap);
    let has_scalar = elements.iter().any(|element| class_of(module, *element) == Class::Scalar);
    if !has_heap && !(has_scalar && STORING_METHODS.contains(&call.method.as_str())) {
        return None;
    }
    for (index, arg) in call.args.iter().enumerate() {
        let fits = elements
            .iter()
            .any(|element| may_enter(module, *element, *arg, &ValueShape::Other) && same_class(module, *element, *arg))
            || same_shape(module, whole, *arg)
            || call.arg_is_lambda[index];
        let is_position = class_of(module, *arg) == Class::Scalar
            && (RANGE_METHODS.contains(&call.method.as_str())
                || (index == 0 && INDEXED_METHODS.contains(&call.method.as_str())));
        if !fits && !is_position {
            return Some(format!(
                "argument {index} of `.{}` on {}: a value of type {} cannot be stored in it (function '{}')",
                call.method,
                describe_type(module, call.receiver),
                describe_type(module, *arg),
                call.function
            ));
        }
    }
    None
}

fn same_class(module: &HirModule, a: TypeId, b: TypeId) -> bool {
    class_of(module, a) == class_of(module, b)
}

/// Every reason `module` may not be compiled into the sandbox: a value that
/// enters a slot of another representation, a read through something that is
/// not known to be a pointer of the right type, or a construct this pass does
/// not model. Empty when the module is admitted.
pub fn check_sandbox_types(module: &HirModule) -> Vec<String> {
    let walk = walk_module(module);
    let mut violations = Vec::new();
    // A method of a built-in type (`impl i64:`) is reached through a receiver
    // whose calls this pass does not resolve, so its arguments go unchecked.
    // Only methods of the module's own structs and enums are admitted.
    for function in &module.functions {
        if let Some((owner, _)) = function.name.rsplit_once('.') {
            let own = module.types.iter().any(|(_, ty)| {
                matches!(ty, HirType::Struct { name, .. } | HirType::Enum { name, .. } if name == owner)
            });
            if !own {
                violations.push(format!(
                    "method '{}' of a type this module does not declare is not allowed in sandboxed source",
                    function.name
                ));
            }
        }
    }
    for unsupported in &walk.unsupported {
        violations.push(format!("{unsupported} is not allowed in sandboxed source"));
    }
    for flow in &walk.flows {
        if !may_enter(module, flow.slot, flow.value, &flow.shape) {
            violations.push(format!(
                "{}: a value of type {} cannot be bound to {} (function '{}')",
                flow.site,
                describe_type(module, flow.value),
                describe_type(module, flow.slot),
                flow.function
            ));
        }
    }
    for deref in &walk.derefs {
        let ok = match deref.site {
            "field access" => matches!(
                module.types.get(deref.receiver),
                Some(HirType::Struct { .. } | HirType::Tuple(_) | HirType::LabeledTuple(_))
            ),
            // A lambda is held as `any`; the runtime checks that the value is
            // callable before the call.
            _ => {
                matches!(class_of(module, deref.receiver), Class::Opaque)
                    || matches!(module.types.get(deref.receiver), Some(HirType::Function { .. }))
            }
        };
        if !ok {
            violations.push(format!(
                "{} on a value of type {} (function '{}')",
                deref.site,
                describe_type(module, deref.receiver),
                deref.function
            ));
        }
    }
    for call in &walk.container_calls {
        if let Some(violation) = container_call_violation(module, call) {
            violations.push(violation);
        }
    }
    for (name, ty) in &module.globals {
        if class_of(module, *ty) == Class::Heap && module.global_init_values.contains_key(name) {
            violations.push(format!(
                "global '{name}' of type {} has an integer initialiser",
                describe_type(module, *ty)
            ));
        }
    }
    violations
}
