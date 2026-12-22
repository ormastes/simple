//! Todo 1121: function-wide signature inference for unannotated lambda locals.
//!
//! `var f = \x: x` has no expected signature at its declaration, so single-pass
//! lowering gives `x` (and an identity body) `any`. A later `f = h.cb` or
//! `acc = f(acc)` in the same function cannot fill that open local on the fly
//! without letting an alias or array element carry the concrete closure into a
//! second signature.
//!
//! Before the body is lowered, collect every same-function constraint on an
//! unannotated lambda local: writes `f = rhs`, calls `f(args)` (argument types
//! and the consuming assignment/binding/return result type), and the lambda
//! body's own type once its parameters are known. Candidates are keyed by
//! `&ast::LetStmt` address and resolved through lexical binding and local-type
//! stacks, so repeated names (including inlined BDD `it` bodies) and shadowing
//! nested binders never collide. When all constraints agree on one fully
//! concrete `fn(..) -> ..` that the JIT closure ABI can carry, `Node::Let`
//! lowers the lambda with that signature as its expected type, giving the
//! local ONE concrete function type from the start. Any conflict, unknown
//! write or argument, or untyped escape leaves the local open, so the existing
//! E1003 plus annotation hint still fires.

use std::collections::{HashMap, HashSet};

use simple_parser::ast::{self, AssignOp, BinOp, DeferBody, Expr, LambdaParam, MatchArm, Node, Pattern, UnaryOp};

use super::context::FunctionContext;
use super::lowerer::Lowerer;
use crate::hir::types::{HirType, TypeId};

type Var = usize;

const MAX_FIXPOINT_ROUNDS: usize = 8;

struct Candidate {
    let_ptr: usize,
    name: String,
    is_mutable: bool,
    lambda_params: Vec<LambdaParam>,
    lambda_body: Expr,
    params: Vec<Var>,
    ret: Var,
    viable: bool,
}

#[derive(Default)]
struct Solver {
    parent: Vec<Var>,
    value: Vec<Option<TypeId>>,
    conflicted: Vec<bool>,
    candidates: Vec<Candidate>,
    by_let: HashMap<usize, usize>,
    revision: usize,
}

impl Solver {
    fn new_var(&mut self) -> Var {
        let var = self.parent.len();
        self.parent.push(var);
        self.value.push(None);
        self.conflicted.push(false);
        var
    }

    fn find(&mut self, v: Var) -> Var {
        if self.parent[v] != v {
            let root = self.find(self.parent[v]);
            self.parent[v] = root;
        }
        self.parent[v]
    }

    fn peek(&self, mut v: Var) -> Option<TypeId> {
        while self.parent[v] != v {
            v = self.parent[v];
        }
        self.value[v]
    }

    fn bind(&mut self, v: Var, ty: TypeId, lowerer: &Lowerer) -> bool {
        if !is_concrete_evidence(ty, lowerer) {
            return true;
        }
        let root = self.find(v);
        if self.conflicted[root] {
            return false;
        }
        match self.value[root] {
            Some(prev) if !types_agree(prev, ty, lowerer) => {
                self.conflicted[root] = true;
                self.revision += 1;
                false
            }
            Some(_) => true,
            None => {
                self.value[root] = Some(ty);
                self.revision += 1;
                true
            }
        }
    }

    fn unify(&mut self, a: Var, b: Var, lowerer: &Lowerer) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return !self.conflicted[ra];
        }
        let conflict = matches!(
            (self.value[ra], self.value[rb]),
            (Some(x), Some(y)) if !types_agree(x, y, lowerer)
        );
        let merged = match (self.value[ra], self.value[rb]) {
            (None, other) => other,
            (prev, _) => prev,
        };
        let bad = self.conflicted[ra] || self.conflicted[rb] || conflict;
        if self.value[ra] != merged || self.conflicted[ra] != bad {
            self.revision += 1;
        }
        self.value[ra] = merged;
        self.conflicted[ra] = bad;
        self.parent[rb] = ra;
        self.revision += 1;
        !bad
    }

    fn lookup(bindings: &[(String, Option<usize>)], name: &str) -> Option<usize> {
        bindings
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .and_then(|(_, idx)| *idx)
    }

    fn candidate_index(&self, bindings: &[(String, Option<usize>)], name: &str) -> Option<usize> {
        let idx = Self::lookup(bindings, name)?;
        self.candidates[idx].viable.then_some(idx)
    }

    /// Reading a candidate as a function value (rather than writing or calling
    /// it) only admits an immutable `val` closure in a declared `fn(..) -> ..`
    /// slot. A mutable `var` local may have been reassigned through an erased
    /// boundary, so todo 1110 keeps it at strict equality.
    fn candidate_value_index(&mut self, bindings: &[(String, Option<usize>)], name: &str) -> Option<usize> {
        let idx = self.candidate_index(bindings, name)?;
        if self.candidates[idx].is_mutable {
            self.invalidate(idx);
            return None;
        }
        Some(idx)
    }

    fn invalidate(&mut self, idx: usize) {
        if self.candidates[idx].viable {
            self.candidates[idx].viable = false;
            self.revision += 1;
        }
    }

    fn unify_fn_type(&mut self, idx: usize, fn_ty: TypeId, lowerer: &Lowerer) -> bool {
        let Some(HirType::Function { params: tp, ret: tr }) = lowerer.module.types.get(fn_ty).cloned() else {
            self.invalidate(idx);
            return false;
        };
        let sp = self.candidates[idx].params.clone();
        if sp.len() != tp.len() {
            self.invalidate(idx);
            return false;
        }
        let mut ok = true;
        for (p, t) in sp.into_iter().zip(tp.into_iter()) {
            ok &= self.bind(p, t, lowerer);
        }
        let ret_var = self.candidates[idx].ret;
        ok &= self.bind(ret_var, tr, lowerer);
        if !ok {
            self.invalidate(idx);
        }
        ok
    }

    fn unify_pair(&mut self, a: usize, b: usize, lowerer: &Lowerer) -> bool {
        let (ap, ar) = (self.candidates[a].params.clone(), self.candidates[a].ret);
        let (bp, br) = (self.candidates[b].params.clone(), self.candidates[b].ret);
        if ap.len() != bp.len() {
            self.invalidate(a);
            self.invalidate(b);
            return false;
        }
        let mut ok = true;
        for (x, y) in ap.into_iter().zip(bp.into_iter()) {
            ok &= self.unify(x, y, lowerer);
        }
        ok &= self.unify(ar, br, lowerer);
        if !ok {
            self.invalidate(a);
            self.invalidate(b);
        }
        ok
    }

    fn resolved_parts(&self, idx: usize, lowerer: &Lowerer) -> Option<(Vec<TypeId>, TypeId)> {
        if !self.candidates[idx].viable {
            return None;
        }
        let params: Vec<TypeId> = self.candidates[idx]
            .params
            .iter()
            .map(|&p| self.peek(p))
            .collect::<Option<_>>()?;
        let ret = self.peek(self.candidates[idx].ret)?;
        // Only commit signatures the seed JIT closure ABI can carry, so an
        // inferred lambda never demotes a module that compiled through the
        // boxed `any` door before (e.g. a `bool` parameter stays `any`).
        let params_ok = params.iter().all(|&t| {
            is_concrete_evidence(t, lowerer)
                && (crate::codegen::jit_closure_abi_supports(t)
                    || matches!(t, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32))
        });
        let ret_ok = is_concrete_evidence(ret, lowerer)
            && (ret == TypeId::VOID || ret == TypeId::BOOL || crate::codegen::jit_closure_abi_supports(ret));
        (params_ok && ret_ok).then_some((params, ret))
    }
}

fn types_agree(a: TypeId, b: TypeId, lowerer: &Lowerer) -> bool {
    a == b || lowerer.array_types_agree(a, b) || lowerer.fn_types_equal(a, b)
}

fn is_concrete_evidence(ty: TypeId, lowerer: &Lowerer) -> bool {
    if matches!(ty, TypeId::ANY | TypeId::VOID | TypeId::NIL)
        || lowerer.suffix_guessed_return_types.contains(&ty)
    {
        return false;
    }
    match lowerer.module.types.get(ty) {
        None | Some(HirType::Any | HirType::Unknown) => false,
        Some(HirType::Function { params, ret }) => {
            is_concrete_evidence(*ret, lowerer) && params.iter().all(|&p| is_concrete_evidence(p, lowerer))
        }
        Some(HirType::Array { element, .. }) => is_concrete_evidence(*element, lowerer),
        Some(HirType::Dict { key, value }) => is_concrete_evidence(*key, lowerer) && is_concrete_evidence(*value, lowerer),
        Some(HirType::Tuple(items)) => items.iter().all(|&t| is_concrete_evidence(t, lowerer)),
        Some(HirType::LabeledTuple(fields)) => fields.iter().all(|(_, t)| is_concrete_evidence(*t, lowerer)),
        Some(HirType::Pointer { inner, .. }) => is_concrete_evidence(*inner, lowerer),
        _ => true,
    }
}

fn pattern_bound_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => out.push(n.clone()),
        Pattern::Tuple(ps) | Pattern::Array(ps) | Pattern::Or(ps) => {
            for p in ps {
                pattern_bound_names(p, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                pattern_bound_names(p, out);
            }
        }
        Pattern::Enum { payload, .. } => {
            if let Some(ps) = payload {
                for p in ps {
                    pattern_bound_names(p, out);
                }
            }
        }
        Pattern::Typed { pattern, .. } => pattern_bound_names(pattern, out),
        _ => {}
    }
}

struct VisitScope<'a> {
    solver: &'a mut Solver,
    unstable: &'a mut HashSet<String>,
    fn_return: Option<TypeId>,
    bindings: Vec<(String, Option<usize>)>,
    local_types: HashMap<String, TypeId>,
    candidate_names: HashSet<String>,
}

impl<'a> VisitScope<'a> {
    fn mark(&self) -> (usize, HashMap<String, TypeId>, HashSet<String>) {
        (self.bindings.len(), self.local_types.clone(), self.candidate_names.clone())
    }

    fn restore(&mut self, mark: (usize, HashMap<String, TypeId>, HashSet<String>)) {
        self.bindings.truncate(mark.0);
        self.local_types = mark.1;
        self.candidate_names = mark.2;
    }

    fn push_binder(&mut self, name: String, candidate: Option<usize>) {
        if candidate.is_some() {
            self.candidate_names.insert(name.clone());
        } else {
            self.candidate_names.remove(&name);
        }
        self.bindings.push((name, candidate));
    }

    fn note_local_binding(&mut self, name: &str, ty: TypeId, lowerer: &Lowerer) {
        if !self.unstable.contains(name) {
            if let Some(&prev) = self.local_types.get(name) {
                if prev != TypeId::ANY && ty != TypeId::ANY && !types_agree(prev, ty, lowerer) {
                    self.unstable.insert(name.to_string());
                }
            }
        }
        let stored = if self.unstable.contains(name) { TypeId::ANY } else { ty };
        self.local_types.insert(name.to_string(), stored);
    }
}

impl Lowerer {
    /// Populate `ctx.inferred_lambda_sigs` for this function body. Runs before
    /// `lower_block` while `ctx` holds only the function parameters.
    pub(crate) fn infer_open_lambda_locals(
        &mut self,
        body: &ast::Block,
        declared_return_type: Option<TypeId>,
        params_len: usize,
        ctx: &mut FunctionContext,
    ) {
        let mut solver = Solver::default();
        self.collect_candidates_in_block(body, &mut solver);
        if solver.candidates.is_empty() {
            return;
        }

        let mut base_types = HashMap::new();
        let mut base_bindings = Vec::new();
        for local in &ctx.locals[..params_len] {
            let ty = if is_concrete_evidence(local.ty, self) {
                local.ty
            } else {
                TypeId::ANY
            };
            base_types.insert(local.name.clone(), ty);
            base_bindings.push((local.name.clone(), None));
        }
        let fn_return = declared_return_type.filter(|&t| is_concrete_evidence(t, self));
        let mut unstable = HashSet::new();

        for _ in 0..MAX_FIXPOINT_ROUNDS {
            let before = solver.revision;
            let mut scope = VisitScope {
                solver: &mut solver,
                unstable: &mut unstable,
                fn_return,
                bindings: base_bindings.clone(),
                local_types: base_types.clone(),
                candidate_names: HashSet::new(),
            };
            // Walk top-level statements without discarding their local types
            // at the end of the function body; nested blocks restore theirs.
            let len = body.statements.len();
            for (i, stmt) in body.statements.iter().enumerate() {
                let expected = if i + 1 == len { fn_return } else { None };
                self.visit_stmt(stmt, expected, &mut scope);
            }

            let lambda_bodies: Vec<(usize, Vec<LambdaParam>, Expr)> = scope
                .solver
                .candidates
                .iter()
                .enumerate()
                .filter(|(_, c)| c.viable)
                .map(|(i, c)| (i, c.lambda_params.clone(), c.lambda_body.clone()))
                .collect();
            for (idx, lp, lbody) in lambda_bodies {
                let mut body_types = scope.local_types.clone();
                for (j, p) in lp.iter().enumerate() {
                    let pty = p
                        .ty
                        .as_ref()
                        .and_then(|t| self.resolve_type(t).ok())
                        .filter(|&t| is_concrete_evidence(t, self))
                        .or_else(|| scope.solver.peek(scope.solver.candidates[idx].params[j]));
                    body_types.insert(
                        p.name.clone(),
                        pty.filter(|&t| is_concrete_evidence(t, self)).unwrap_or(TypeId::ANY),
                    );
                }
                if let Some(bt) = self.ast_expr_type(&lbody, &body_types) {
                    let rv = scope.solver.candidates[idx].ret;
                    if !scope.solver.bind(rv, bt, self) {
                        scope.solver.invalidate(idx);
                    }
                }
            }
            if scope.solver.revision == before {
                break;
            }
        }

        for idx in 0..solver.candidates.len() {
            if let Some((params, ret)) = solver.resolved_parts(idx, self) {
                let fn_ty = self.module.types.register(HirType::Function { params, ret });
                let let_ptr = solver.candidates[idx].let_ptr;
                ctx.inferred_lambda_sigs.insert(let_ptr, fn_ty);
            }
        }
    }

    fn collect_candidates_in_block(&mut self, block: &ast::Block, solver: &mut Solver) {
        for stmt in &block.statements {
            self.collect_candidates_in_node(stmt, solver);
        }
    }

    fn collect_candidates_in_node(&mut self, node: &Node, solver: &mut Solver) {
        match node {
            Node::Let(l) => {
                if let Some(v) = &l.value {
                    self.collect_candidates_in_expr(v, solver);
                }
                if l.ty.is_some() || Lowerer::extract_pattern_type(&l.pattern).is_some() {
                    return;
                }
                let (Pattern::Identifier(name) | Pattern::MutIdentifier(name)) = &l.pattern else {
                    return;
                };
                let Some(Expr::Lambda { params: lp, body: lbody, .. }) = &l.value else {
                    return;
                };
                if !lp.iter().any(|p| p.ty.is_none()) {
                    return;
                }
                let let_ptr = l as *const ast::LetStmt as usize;
                if solver.by_let.contains_key(&let_ptr) {
                    return;
                }
                let param_vars: Vec<Var> = lp.iter().map(|_| solver.new_var()).collect();
                let identity_ret = match lbody.as_ref() {
                    Expr::Identifier(pname) => lp.iter().position(|p| &p.name == pname),
                    _ => None,
                };
                let ret = identity_ret.map_or_else(|| solver.new_var(), |i| param_vars[i]);
                let idx = solver.candidates.len();
                solver.by_let.insert(let_ptr, idx);
                solver.candidates.push(Candidate {
                    let_ptr,
                    name: name.clone(),
                    is_mutable: matches!(l.mutability, ast::Mutability::Mutable),
                    lambda_params: lp.clone(),
                    lambda_body: lbody.as_ref().clone(),
                    params: param_vars,
                    ret,
                    viable: true,
                });
            }
            Node::Const(c) => self.collect_candidates_in_expr(&c.value, solver),
            Node::Static(s) => self.collect_candidates_in_expr(&s.value, solver),
            Node::Assignment(a) => {
                self.collect_candidates_in_expr(&a.target, solver);
                self.collect_candidates_in_expr(&a.value, solver);
            }
            Node::Return(r) => {
                if let Some(v) = &r.value {
                    self.collect_candidates_in_expr(v, solver);
                }
            }
            Node::Expression(e) => self.collect_candidates_in_expr(e, solver),
            Node::If(i) => {
                self.collect_candidates_in_expr(&i.condition, solver);
                self.collect_candidates_in_block(&i.then_block, solver);
                for (_, cond, blk) in &i.elif_branches {
                    self.collect_candidates_in_expr(cond, solver);
                    self.collect_candidates_in_block(blk, solver);
                }
                if let Some(eb) = &i.else_block {
                    self.collect_candidates_in_block(eb, solver);
                }
            }
            Node::Match(m) => {
                self.collect_candidates_in_expr(&m.subject, solver);
                self.collect_candidates_in_arms(&m.arms, solver);
            }
            Node::For(f) => {
                self.collect_candidates_in_expr(&f.iterable, solver);
                self.collect_candidates_in_block(&f.body, solver);
            }
            Node::While(w) => {
                self.collect_candidates_in_expr(&w.condition, solver);
                self.collect_candidates_in_block(&w.body, solver);
            }
            Node::Loop(l) => self.collect_candidates_in_block(&l.body, solver),
            Node::Break(b) => {
                if let Some(v) = &b.value {
                    self.collect_candidates_in_expr(v, solver);
                }
            }
            Node::Defer(d) => match &d.body {
                DeferBody::Expr(e) => self.collect_candidates_in_expr(e, solver),
                DeferBody::Block(b) => self.collect_candidates_in_block(b, solver),
            },
            Node::ErrDefer(d) => match &d.body {
                DeferBody::Expr(e) => self.collect_candidates_in_expr(e, solver),
                DeferBody::Block(b) => self.collect_candidates_in_block(b, solver),
            },
            Node::Guard(g) => {
                if let Some(c) = &g.condition {
                    self.collect_candidates_in_expr(c, solver);
                }
                self.collect_candidates_in_expr(&g.result, solver);
            }
            Node::Assert(a) => self.collect_candidates_in_expr(&a.condition, solver),
            Node::Assume(a) => self.collect_candidates_in_expr(&a.condition, solver),
            Node::Admit(a) => self.collect_candidates_in_expr(&a.condition, solver),
            Node::Calc(c) => {
                for step in &c.steps {
                    self.collect_candidates_in_expr(&step.expr, solver);
                }
            }
            Node::Context(c) => {
                self.collect_candidates_in_expr(&c.context, solver);
                self.collect_candidates_in_block(&c.body, solver);
            }
            Node::With(w) => {
                self.collect_candidates_in_expr(&w.resource, solver);
                self.collect_candidates_in_block(&w.body, solver);
            }
            Node::Function(f) => self.collect_candidates_in_block(&f.body, solver),
            _ => {}
        }
    }

    fn collect_candidates_in_arms(&mut self, arms: &[MatchArm], solver: &mut Solver) {
        for arm in arms {
            if let Some(g) = &arm.guard {
                self.collect_candidates_in_expr(g, solver);
            }
            self.collect_candidates_in_block(&arm.body, solver);
        }
    }

    fn collect_candidates_in_expr(&mut self, expr: &Expr, solver: &mut Solver) {
        match expr {
            Expr::MacroInvocation { args, .. } => {
                for arg in args {
                    if let ast::MacroArg::Expr(e) = arg {
                        self.collect_candidates_in_expr(e, solver);
                    }
                }
            }
            Expr::Binary { left, right, .. } => {
                self.collect_candidates_in_expr(left, solver);
                self.collect_candidates_in_expr(right, solver);
            }
            Expr::Unary { operand, .. } => self.collect_candidates_in_expr(operand, solver),
            Expr::Call { callee, args } => {
                self.collect_candidates_in_expr(callee, solver);
                for a in args {
                    self.collect_candidates_in_expr(&a.value, solver);
                }
            }
            Expr::KernelLaunch {
                kernel,
                grid,
                block,
                stream,
                shared,
                args,
            } => {
                self.collect_candidates_in_expr(kernel, solver);
                self.collect_candidates_in_expr(grid, solver);
                self.collect_candidates_in_expr(block, solver);
                if let Some(s) = stream {
                    self.collect_candidates_in_expr(s, solver);
                }
                if let Some(sh) = shared {
                    self.collect_candidates_in_expr(sh, solver);
                }
                for a in args {
                    self.collect_candidates_in_expr(&a.value, solver);
                }
            }
            Expr::MethodCall { receiver, args, .. } | Expr::OptionalMethodCall { receiver, args, .. } => {
                self.collect_candidates_in_expr(receiver, solver);
                for a in args {
                    self.collect_candidates_in_expr(&a.value, solver);
                }
            }
            Expr::FieldAccess { receiver, .. } | Expr::TupleIndex { receiver, .. } => {
                self.collect_candidates_in_expr(receiver, solver);
            }
            Expr::Index { receiver, index } => {
                self.collect_candidates_in_expr(receiver, solver);
                self.collect_candidates_in_expr(index, solver);
            }
            Expr::Slice { receiver, start, end, step } => {
                self.collect_candidates_in_expr(receiver, solver);
                for p in [start, end, step].into_iter().flatten() {
                    self.collect_candidates_in_expr(p, solver);
                }
            }
            Expr::Tuple(es) | Expr::Array(es) | Expr::VecLiteral(es) => {
                for e in es {
                    self.collect_candidates_in_expr(e, solver);
                }
            }
            Expr::LabeledTuple(fields) => {
                for f in fields {
                    self.collect_candidates_in_expr(&f.value, solver);
                }
            }
            Expr::ArrayRepeat { value, count } => {
                self.collect_candidates_in_expr(value, solver);
                self.collect_candidates_in_expr(count, solver);
            }
            Expr::GenericInst { expr, .. } => self.collect_candidates_in_expr(expr, solver),
            Expr::Dict(entries) => {
                for (k, v) in entries {
                    self.collect_candidates_in_expr(k, solver);
                    self.collect_candidates_in_expr(v, solver);
                }
            }
            Expr::ListComprehension { expr, iterable, condition, .. } => {
                self.collect_candidates_in_expr(iterable, solver);
                self.collect_candidates_in_expr(expr, solver);
                if let Some(c) = condition {
                    self.collect_candidates_in_expr(c, solver);
                }
            }
            Expr::DictComprehension { key, value, iterable, condition, .. } => {
                self.collect_candidates_in_expr(iterable, solver);
                self.collect_candidates_in_expr(key, solver);
                self.collect_candidates_in_expr(value, solver);
                if let Some(c) = condition {
                    self.collect_candidates_in_expr(c, solver);
                }
            }
            Expr::If { condition, then_branch, else_branch, .. } => {
                self.collect_candidates_in_expr(condition, solver);
                self.collect_candidates_in_expr(then_branch, solver);
                if let Some(eb) = else_branch {
                    self.collect_candidates_in_expr(eb, solver);
                }
            }
            Expr::Lambda { body, .. } => self.collect_candidates_in_expr(body, solver),
            Expr::Go { args, body, .. } => {
                for a in args {
                    self.collect_candidates_in_expr(a, solver);
                }
                self.collect_candidates_in_expr(body, solver);
            }
            Expr::Cast { expr, .. }
            | Expr::CastOrReturn { expr, .. }
            | Expr::New { expr, .. }
            | Expr::ContractOld(expr)
            | Expr::Await(expr)
            | Expr::Try(expr)
            | Expr::ForceUnwrap(expr)
            | Expr::ExistsCheck(expr)
            | Expr::Spread(expr)
            | Expr::DictSpread(expr)
            | Expr::StructSpread(expr)
            | Expr::OptionalChain { expr, .. } => self.collect_candidates_in_expr(expr, solver),
            Expr::UnwrapOr { expr, default }
            | Expr::UnwrapOrReturn { expr, default }
            | Expr::CastOr { expr, default, .. }
            | Expr::Coalesce { expr, default } => {
                self.collect_candidates_in_expr(expr, solver);
                self.collect_candidates_in_expr(default, solver);
            }
            Expr::UnwrapElse { expr, fallback_fn } | Expr::CastElse { expr, fallback_fn, .. } => {
                self.collect_candidates_in_expr(expr, solver);
                self.collect_candidates_in_expr(fallback_fn, solver);
            }
            Expr::Range { start, end, .. } => {
                for p in [start, end].into_iter().flatten() {
                    self.collect_candidates_in_expr(p, solver);
                }
            }
            Expr::FunctionalUpdate { target, args, .. } => {
                self.collect_candidates_in_expr(target, solver);
                for a in args {
                    self.collect_candidates_in_expr(&a.value, solver);
                }
            }
            Expr::FString { parts, .. } => {
                for part in parts {
                    if let ast::FStringPart::Expr(e) | ast::FStringPart::ExprWithFormat(e, _) = part {
                        self.collect_candidates_in_expr(e, solver);
                    }
                }
            }
            Expr::I18nTemplate { args, .. } => {
                for (_, e) in args {
                    self.collect_candidates_in_expr(e, solver);
                }
            }
            Expr::StructInit { fields, spread, .. } => {
                for (_, v) in fields {
                    self.collect_candidates_in_expr(v, solver);
                }
                if let Some(s) = spread {
                    self.collect_candidates_in_expr(s, solver);
                }
            }
            Expr::Yield(Some(v)) | Expr::Spawn(v) => self.collect_candidates_in_expr(v, solver),
            Expr::Forall { range, predicate, .. } | Expr::Exists { range, predicate, .. } => {
                self.collect_candidates_in_expr(range, solver);
                self.collect_candidates_in_expr(predicate, solver);
            }
            Expr::Match { subject, arms } => {
                self.collect_candidates_in_expr(subject, solver);
                self.collect_candidates_in_arms(arms, solver);
            }
            Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
                for n in nodes {
                    self.collect_candidates_in_node(n, solver);
                }
            }
            Expr::GridLiteral { rows, .. } => {
                for row in rows {
                    for e in row {
                        self.collect_candidates_in_expr(e, solver);
                    }
                }
            }
            Expr::VolatileAccess { address, .. } => self.collect_candidates_in_expr(address, solver),
            _ => {}
        }
    }

    fn visit_block(
        &mut self,
        stmts: &[Node],
        tail_expected: Option<TypeId>,
        scope: &mut VisitScope<'_>,
    ) {
        let mark = scope.mark();
        let len = stmts.len();
        for (i, stmt) in stmts.iter().enumerate() {
            let expected = if i + 1 == len { tail_expected } else { None };
            self.visit_stmt(stmt, expected, scope);
        }
        scope.restore(mark);
    }

    fn visit_stmt(
        &mut self,
        stmt: &Node,
        tail_expected: Option<TypeId>,
        scope: &mut VisitScope<'_>,
    ) {
        match stmt {
            Node::Expression(e) => self.visit_expr(e, tail_expected, scope),
            Node::Let(l) => {
                let mut value_ty = None;
                if let Some(v) = &l.value {
                    let annotated_fn = l
                        .ty
                        .as_ref()
                        .or_else(|| Lowerer::extract_pattern_type(&l.pattern))
                        .and_then(|t| self.resolve_type(t).ok())
                        .filter(|&t| is_concrete_evidence(t, self));
                    if let Expr::Identifier(name) = v {
                        if let Some(idx) = scope.solver.candidate_value_index(&scope.bindings, name) {
                            match annotated_fn {
                                Some(fty) => {
                                    scope.solver.unify_fn_type(idx, fty, self);
                                }
                                None => scope.solver.invalidate(idx),
                            }
                        } else {
                            self.visit_expr(v, annotated_fn, scope);
                        }
                    } else {
                        self.visit_expr(v, annotated_fn, scope);
                    }
                    value_ty = annotated_fn.or_else(|| self.ast_expr_type(v, &scope.local_types));
                }
                let mut names = Vec::new();
                pattern_bound_names(&l.pattern, &mut names);
                if names.len() == 1 {
                    let name = names.pop().expect("one name");
                    if let Some(&idx) = scope.solver.by_let.get(&(l as *const ast::LetStmt as usize)) {
                        let ty = scope
                            .solver
                            .resolved_parts(idx, self)
                            .map(|(ps, r)| self.module.types.register(HirType::Function { params: ps, ret: r }))
                            .unwrap_or(TypeId::ANY);
                        scope.push_binder(name.clone(), Some(idx));
                        scope.local_types.insert(name, ty);
                    } else {
                        scope.push_binder(name.clone(), None);
                        let ty = value_ty.filter(|&t| is_concrete_evidence(t, self)).unwrap_or(TypeId::ANY);
                        scope.note_local_binding(&name, ty, self);
                    }
                } else {
                    for n in names {
                        scope.push_binder(n.clone(), None);
                        scope.local_types.insert(n, TypeId::ANY);
                    }
                }
            }
            Node::Const(c) => {
                self.visit_expr(&c.value, None, scope);
                scope.push_binder(c.name.clone(), None);
                let ty = self
                    .ast_expr_type(&c.value, &scope.local_types)
                    .filter(|&t| is_concrete_evidence(t, self))
                    .unwrap_or(TypeId::ANY);
                scope.local_types.insert(c.name.clone(), ty);
            }
            Node::Static(s) => {
                self.visit_expr(&s.value, None, scope);
                scope.push_binder(s.name.clone(), None);
                let ty = self
                    .ast_expr_type(&s.value, &scope.local_types)
                    .filter(|&t| is_concrete_evidence(t, self))
                    .unwrap_or(TypeId::ANY);
                scope.local_types.insert(s.name.clone(), ty);
            }
            Node::Assignment(a) => {
                if let Expr::Identifier(name) = &a.target {
                    if let Some(idx) = scope.solver.candidate_index(&scope.bindings, name) {
                        if a.op != AssignOp::Assign {
                            scope.solver.invalidate(idx);
                        } else {
                            self.visit_candidate_write(idx, &a.value, scope);
                        }
                        return;
                    }
                }
                self.visit_expr(&a.target, None, scope);
                let target_ty = match &a.target {
                    Expr::Identifier(name) => scope.local_types.get(name).copied(),
                    _ => None,
                };
                self.visit_expr(&a.value, target_ty, scope);
                if let Expr::Identifier(name) = &a.target {
                    if !scope.candidate_names.contains(name) && scope.local_types.contains_key(name) {
                        let prev = scope.local_types[name];
                        let rhs = if a.op == AssignOp::Assign && prev != TypeId::ANY {
                            self.ast_expr_type(&a.value, &scope.local_types)
                        } else {
                            None
                        };
                        if a.op != AssignOp::Assign || rhs.is_some_and(|rt| !types_agree(prev, rt, self)) {
                            scope.unstable.insert(name.clone());
                            scope.local_types.insert(name.clone(), TypeId::ANY);
                        }
                    }
                }
            }
            Node::Return(r) => {
                if let Some(v) = &r.value {
                    self.visit_expr(v, scope.fn_return, scope);
                }
            }
            Node::If(i) => {
                self.visit_expr(&i.condition, None, scope);
                let mark = scope.mark();
                if let Some(p) = &i.let_pattern {
                    let mut names = Vec::new();
                    pattern_bound_names(p, &mut names);
                    for n in names {
                        scope.push_binder(n.clone(), None);
                        scope.local_types.insert(n, TypeId::ANY);
                    }
                }
                self.visit_block(&i.then_block.statements, tail_expected, scope);
                scope.restore(mark);
                for (pat, cond, blk) in &i.elif_branches {
                    let emark = scope.mark();
                    self.visit_expr(cond, None, scope);
                    if let Some(p) = pat {
                        let mut names = Vec::new();
                        pattern_bound_names(p, &mut names);
                        for n in names {
                            scope.push_binder(n.clone(), None);
                            scope.local_types.insert(n, TypeId::ANY);
                        }
                    }
                    self.visit_block(&blk.statements, tail_expected, scope);
                    scope.restore(emark);
                }
                if let Some(eb) = &i.else_block {
                    self.visit_block(&eb.statements, tail_expected, scope);
                }
            }
            Node::Match(m) => {
                self.visit_expr(&m.subject, None, scope);
                self.visit_match_arms(&m.arms, tail_expected, scope);
            }
            Node::For(f) => {
                self.visit_expr(&f.iterable, None, scope);
                let mark = scope.mark();
                let mut names = Vec::new();
                pattern_bound_names(&f.pattern, &mut names);
                for n in names {
                    scope.push_binder(n.clone(), None);
                    scope.local_types.insert(n, TypeId::ANY);
                }
                self.visit_block(&f.body.statements, None, scope);
                scope.restore(mark);
            }
            Node::While(w) => {
                let mark = scope.mark();
                self.visit_expr(&w.condition, None, scope);
                if let Some(p) = &w.let_pattern {
                    let mut names = Vec::new();
                    pattern_bound_names(p, &mut names);
                    for n in names {
                        scope.push_binder(n.clone(), None);
                        scope.local_types.insert(n, TypeId::ANY);
                    }
                }
                self.visit_block(&w.body.statements, None, scope);
                scope.restore(mark);
            }
            Node::Loop(l) => self.visit_block(&l.body.statements, None, scope),
            Node::Break(b) => {
                if let Some(v) = &b.value {
                    self.visit_expr(v, None, scope);
                }
            }
            Node::Defer(d) => match &d.body {
                DeferBody::Expr(e) => self.visit_expr(e, None, scope),
                DeferBody::Block(b) => self.visit_block(&b.statements, None, scope),
            },
            Node::ErrDefer(d) => match &d.body {
                DeferBody::Expr(e) => self.visit_expr(e, None, scope),
                DeferBody::Block(b) => self.visit_block(&b.statements, None, scope),
            },
            Node::Guard(g) => {
                if let Some(c) = &g.condition {
                    self.visit_expr(c, None, scope);
                }
                self.visit_expr(&g.result, scope.fn_return, scope);
            }
            Node::Assert(a) => self.visit_expr(&a.condition, None, scope),
            Node::Assume(a) => self.visit_expr(&a.condition, None, scope),
            Node::Admit(a) => self.visit_expr(&a.condition, None, scope),
            Node::Calc(c) => {
                for step in &c.steps {
                    self.visit_expr(&step.expr, None, scope);
                }
            }
            Node::Context(c) => {
                self.visit_expr(&c.context, None, scope);
                self.visit_block(&c.body.statements, None, scope);
            }
            Node::With(w) => {
                self.visit_expr(&w.resource, None, scope);
                let mark = scope.mark();
                if let Some(n) = &w.name {
                    scope.push_binder(n.clone(), None);
                    scope.local_types.insert(n.clone(), TypeId::ANY);
                }
                self.visit_block(&w.body.statements, None, scope);
                scope.restore(mark);
            }
            Node::Function(f) => {
                let mark = scope.mark();
                for p in &f.params {
                    scope.push_binder(p.name.clone(), None);
                    scope.local_types.insert(p.name.clone(), TypeId::ANY);
                }
                self.visit_block(&f.body.statements, None, scope);
                scope.restore(mark);
            }
            _ => {}
        }
    }

    fn visit_match_arms(
        &mut self,
        arms: &[MatchArm],
        tail_expected: Option<TypeId>,
        scope: &mut VisitScope<'_>,
    ) {
        for arm in arms {
            let mark = scope.mark();
            let mut names = Vec::new();
            pattern_bound_names(&arm.pattern, &mut names);
            for n in names {
                scope.push_binder(n.clone(), None);
                scope.local_types.insert(n, TypeId::ANY);
            }
            if let Some(g) = &arm.guard {
                self.visit_expr(g, None, scope);
            }
            self.visit_block(&arm.body.statements, tail_expected, scope);
            scope.restore(mark);
        }
    }

    fn visit_candidate_write(
        &mut self,
        idx: usize,
        rhs: &Expr,
        scope: &mut VisitScope<'_>,
    ) {
        match rhs {
            Expr::Lambda { params, body, .. } => {
                if params.len() != scope.solver.candidates[idx].params.len() {
                    scope.solver.invalidate(idx);
                    return;
                }
                let mark = scope.mark();
                for (j, p) in params.iter().enumerate() {
                    let pty = p
                        .ty
                        .as_ref()
                        .and_then(|t| self.resolve_type(t).ok())
                        .filter(|&t| is_concrete_evidence(t, self));
                    if let Some(pty) = pty {
                        let pv = scope.solver.candidates[idx].params[j];
                        if !scope.solver.bind(pv, pty, self) {
                            scope.solver.invalidate(idx);
                        }
                    }
                    scope.push_binder(p.name.clone(), None);
                    scope.local_types.insert(
                        p.name.clone(),
                        pty.or_else(|| scope.solver.peek(scope.solver.candidates[idx].params[j]))
                            .unwrap_or(TypeId::ANY),
                    );
                }
                let identity_param = match body.as_ref() {
                    Expr::Identifier(pname) => params.iter().position(|p| &p.name == pname),
                    _ => None,
                };
                if let Some(j) = identity_param {
                    let pv = scope.solver.candidates[idx].params[j];
                    let rv = scope.solver.candidates[idx].ret;
                    if !scope.solver.unify(rv, pv, self) {
                        scope.solver.invalidate(idx);
                    }
                } else if let Some(bt) = self.ast_expr_type(body, &scope.local_types) {
                    let rv = scope.solver.candidates[idx].ret;
                    if !scope.solver.bind(rv, bt, self) {
                        scope.solver.invalidate(idx);
                    }
                }
                self.visit_expr(body, None, scope);
                scope.restore(mark);
            }
            Expr::Identifier(other) => {
                if let Some(other_idx) = scope.solver.candidate_value_index(&scope.bindings, other) {
                    scope.solver.unify_pair(idx, other_idx, self);
                } else if let Some(fty) = self.ast_expr_type(rhs, &scope.local_types) {
                    scope.solver.unify_fn_type(idx, fty, self);
                } else {
                    scope.solver.invalidate(idx);
                }
            }
            Expr::Nil => {}
            _ => {
                if let Some(fty) = self.ast_expr_type(rhs, &scope.local_types) {
                    scope.solver.unify_fn_type(idx, fty, self);
                } else {
                    scope.solver.invalidate(idx);
                }
                self.visit_expr(rhs, None, scope);
            }
        }
    }

    fn visit_expr(
        &mut self,
        expr: &Expr,
        expected: Option<TypeId>,
        scope: &mut VisitScope<'_>,
    ) {
        let concrete_expected = expected.filter(|&t| is_concrete_evidence(t, self));
        match expr {
            Expr::Identifier(name) => {
                if let Some(idx) = scope.solver.candidate_value_index(&scope.bindings, name) {
                    match concrete_expected {
                        Some(fty) if matches!(self.module.types.get(fty), Some(HirType::Function { .. })) => {
                            scope.solver.unify_fn_type(idx, fty, self);
                        }
                        _ => scope.solver.invalidate(idx),
                    }
                }
            }
            Expr::Call { callee, args } => {
                if let Expr::Identifier(name) = callee.as_ref() {
                    if let Some(idx) = scope.solver.candidate_index(&scope.bindings, name) {
                        let arity = scope.solver.candidates[idx].params.len();
                        if args.len() != arity || args.iter().any(|a| a.name.is_some() || matches!(a.value, Expr::Spread(_))) {
                            scope.solver.invalidate(idx);
                        } else {
                            for (j, a) in args.iter().enumerate() {
                                match self.ast_expr_type(&a.value, &scope.local_types) {
                                    Some(aty) if is_concrete_evidence(aty, self) => {
                                        let pv = scope.solver.candidates[idx].params[j];
                                        if !scope.solver.bind(pv, aty, self) {
                                            scope.solver.invalidate(idx);
                                        }
                                    }
                                    _ => scope.solver.invalidate(idx),
                                }
                                self.visit_expr(&a.value, None, scope);
                            }
                        }
                        if let Some(ety) = concrete_expected {
                            let rv = scope.solver.candidates[idx].ret;
                            if !scope.solver.bind(rv, ety, self) {
                                scope.solver.invalidate(idx);
                            }
                        }
                        return;
                    }
                }
                // Do not propagate a callee's parameter types into arguments:
                // overloaded callees (`expect(f(3))`, `apply(f, 3)`) resolve by
                // argument types, and `check_fn_value_call_args` already binds
                // immutable closures at the call boundary. Passing `f` as an
                // argument is a value read and conservatively blocks inference.
                self.visit_expr(callee, None, scope);
                for a in args {
                    self.visit_expr(&a.value, None, scope);
                }
            }
            Expr::Binary { left, right, .. } => {
                // Comparison and mixed int/float arithmetic promote or dispatch
                // at run time, so a sibling operand's type is not evidence of a
                // call's result type (`f(3) == 3.0` allows `f` to return i64).
                self.visit_expr(left, None, scope);
                self.visit_expr(right, None, scope);
            }
            Expr::Unary { operand, .. } => self.visit_expr(operand, None, scope),
            Expr::MethodCall { receiver, args, .. } | Expr::OptionalMethodCall { receiver, args, .. } => {
                self.visit_expr(receiver, None, scope);
                for a in args {
                    self.visit_expr(&a.value, None, scope);
                }
            }
            Expr::FieldAccess { receiver, .. } | Expr::TupleIndex { receiver, .. } => {
                self.visit_expr(receiver, None, scope);
            }
            Expr::Index { receiver, index } => {
                self.visit_expr(receiver, None, scope);
                self.visit_expr(index, None, scope);
            }
            Expr::Slice { receiver, start, end, step } => {
                self.visit_expr(receiver, None, scope);
                for p in [start, end, step].into_iter().flatten() {
                    self.visit_expr(p, None, scope);
                }
            }
            Expr::Tuple(es) | Expr::Array(es) | Expr::VecLiteral(es) => {
                for e in es {
                    self.visit_expr(e, None, scope);
                }
            }
            Expr::LabeledTuple(fields) => {
                for f in fields {
                    self.visit_expr(&f.value, None, scope);
                }
            }
            Expr::ArrayRepeat { value, count } => {
                self.visit_expr(value, None, scope);
                self.visit_expr(count, None, scope);
            }
            Expr::GenericInst { expr, .. } => self.visit_expr(expr, concrete_expected, scope),
            Expr::Dict(entries) => {
                for (k, v) in entries {
                    self.visit_expr(k, None, scope);
                    self.visit_expr(v, None, scope);
                }
            }
            Expr::ListComprehension { expr, pattern, iterable, condition } => {
                self.visit_expr(iterable, None, scope);
                let mark = scope.mark();
                let mut names = Vec::new();
                pattern_bound_names(pattern, &mut names);
                for n in names {
                    scope.push_binder(n.clone(), None);
                    scope.local_types.insert(n, TypeId::ANY);
                }
                self.visit_expr(expr, None, scope);
                if let Some(c) = condition {
                    self.visit_expr(c, None, scope);
                }
                scope.restore(mark);
            }
            Expr::DictComprehension { key, value, pattern, iterable, condition } => {
                self.visit_expr(iterable, None, scope);
                let mark = scope.mark();
                let mut names = Vec::new();
                pattern_bound_names(pattern, &mut names);
                for n in names {
                    scope.push_binder(n.clone(), None);
                    scope.local_types.insert(n, TypeId::ANY);
                }
                self.visit_expr(key, None, scope);
                self.visit_expr(value, None, scope);
                if let Some(c) = condition {
                    self.visit_expr(c, None, scope);
                }
                scope.restore(mark);
            }
            Expr::If { let_pattern, condition, then_branch, else_branch } => {
                let mark = scope.mark();
                self.visit_expr(condition, None, scope);
                if let Some(p) = let_pattern {
                    let mut names = Vec::new();
                    pattern_bound_names(p, &mut names);
                    for n in names {
                        scope.push_binder(n.clone(), None);
                        scope.local_types.insert(n, TypeId::ANY);
                    }
                }
                self.visit_expr(then_branch, concrete_expected, scope);
                scope.restore(mark);
                if let Some(eb) = else_branch {
                    self.visit_expr(eb, concrete_expected, scope);
                }
            }
            Expr::Lambda { params, body, .. } => {
                let mark = scope.mark();
                for p in params {
                    scope.push_binder(p.name.clone(), None);
                    let ty = p
                        .ty
                        .as_ref()
                        .and_then(|t| self.resolve_type(t).ok())
                        .filter(|&t| is_concrete_evidence(t, self))
                        .unwrap_or(TypeId::ANY);
                    scope.local_types.insert(p.name.clone(), ty);
                }
                self.visit_expr(body, None, scope);
                scope.restore(mark);
            }
            Expr::Go { args, params, body } => {
                for a in args {
                    self.visit_expr(a, None, scope);
                }
                let mark = scope.mark();
                for p in params {
                    scope.push_binder(p.clone(), None);
                    scope.local_types.insert(p.clone(), TypeId::ANY);
                }
                self.visit_expr(body, None, scope);
                scope.restore(mark);
            }
            Expr::Cast { expr, .. } => {
                // An explicit `as T` converts the value, so `T` does not
                // constrain the callee's own result type.
                self.visit_expr(expr, None, scope);
            }
            Expr::CastOrReturn { expr, .. } | Expr::New { expr, .. } | Expr::ContractOld(expr) => {
                self.visit_expr(expr, None, scope);
            }
            Expr::Await(expr)
            | Expr::Try(expr)
            | Expr::ForceUnwrap(expr)
            | Expr::ExistsCheck(expr)
            | Expr::Spread(expr)
            | Expr::DictSpread(expr)
            | Expr::StructSpread(expr)
            | Expr::OptionalChain { expr, .. } => self.visit_expr(expr, None, scope),
            Expr::UnwrapOr { expr, default }
            | Expr::UnwrapOrReturn { expr, default }
            | Expr::CastOr { expr, default, .. }
            | Expr::Coalesce { expr, default } => {
                self.visit_expr(expr, concrete_expected, scope);
                self.visit_expr(default, concrete_expected, scope);
            }
            Expr::UnwrapElse { expr, fallback_fn } | Expr::CastElse { expr, fallback_fn, .. } => {
                self.visit_expr(expr, concrete_expected, scope);
                self.visit_expr(fallback_fn, None, scope);
            }
            Expr::Range { start, end, .. } => {
                for p in [start, end].into_iter().flatten() {
                    self.visit_expr(p, None, scope);
                }
            }
            Expr::FunctionalUpdate { target, args, .. } => {
                self.visit_expr(target, None, scope);
                for a in args {
                    self.visit_expr(&a.value, None, scope);
                }
            }
            Expr::FString { parts, .. } => {
                for part in parts {
                    if let ast::FStringPart::Expr(e) | ast::FStringPart::ExprWithFormat(e, _) = part {
                        self.visit_expr(e, None, scope);
                    }
                }
            }
            Expr::I18nTemplate { args, .. } => {
                for (_, e) in args {
                    self.visit_expr(e, None, scope);
                }
            }
            Expr::StructInit { fields, spread, .. } => {
                for (_, v) in fields {
                    self.visit_expr(v, None, scope);
                }
                if let Some(s) = spread {
                    self.visit_expr(s, None, scope);
                }
            }
            Expr::Yield(Some(v)) | Expr::Spawn(v) => self.visit_expr(v, None, scope),
            Expr::Forall { pattern, range, predicate } | Expr::Exists { pattern, range, predicate } => {
                self.visit_expr(range, None, scope);
                let mark = scope.mark();
                let mut names = Vec::new();
                pattern_bound_names(pattern, &mut names);
                for n in names {
                    scope.push_binder(n.clone(), None);
                    scope.local_types.insert(n, TypeId::ANY);
                }
                self.visit_expr(predicate, None, scope);
                scope.restore(mark);
            }
            Expr::Match { subject, arms } => {
                self.visit_expr(subject, None, scope);
                self.visit_match_arms(arms, concrete_expected, scope);
            }
            Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
                self.visit_block(nodes, concrete_expected, scope);
            }
            Expr::KernelLaunch {
                kernel,
                grid,
                block,
                stream,
                shared,
                args,
            } => {
                self.visit_expr(kernel, None, scope);
                self.visit_expr(grid, None, scope);
                self.visit_expr(block, None, scope);
                if let Some(s) = stream {
                    self.visit_expr(s, None, scope);
                }
                if let Some(sh) = shared {
                    self.visit_expr(sh, None, scope);
                }
                for a in args {
                    self.visit_expr(&a.value, None, scope);
                }
            }
            Expr::MacroInvocation { args, .. } => {
                for arg in args {
                    if let ast::MacroArg::Expr(e) = arg {
                        self.visit_expr(e, None, scope);
                    }
                }
            }
            Expr::GridLiteral { rows, .. } => {
                for row in rows {
                    for e in row {
                        self.visit_expr(e, None, scope);
                    }
                }
            }
            Expr::VolatileAccess { address, .. } => {
                self.visit_expr(address, None, scope);
            }
            _ => {}
        }
    }

    /// Conservative AST type probe for inference evidence. `local_types` holds
    /// the lexically current type of every local/parameter in scope (`ANY`
    /// when unknown). Returns `Some` only for forms whose HIR type is fully
    /// determined by declarations, literal kinds, or same-shape arithmetic.
    pub(crate) fn ast_expr_type(
        &mut self,
        expr: &Expr,
        local_types: &HashMap<String, TypeId>,
    ) -> Option<TypeId> {
        match expr {
            Expr::Integer(_) => Some(TypeId::I64),
            Expr::Float(_) => Some(TypeId::F64),
            Expr::String(_) | Expr::FString { .. } | Expr::I18nString { .. } | Expr::I18nTemplate { .. } => {
                Some(TypeId::STRING)
            }
            Expr::Bool(_) => Some(TypeId::BOOL),
            Expr::Identifier(name) => {
                if let Some(&ty) = local_types.get(name) {
                    return is_concrete_evidence(ty, self).then_some(ty);
                }
                if self.overloaded_function_names.contains(name)
                    || self.module.functions.iter().filter(|f| f.name == *name).count() > 1
                {
                    return None;
                }
                let ty = self.named_callable_value_type(name)?;
                is_concrete_evidence(ty, self).then_some(ty)
            }
            Expr::FieldAccess { receiver, field } => {
                let rty = self.ast_expr_type(receiver, local_types)?;
                match self.module.types.get(rty) {
                    Some(HirType::Struct { fields, .. }) => fields
                        .iter()
                        .find(|(n, _)| n == field)
                        .map(|(_, t)| *t)
                        .filter(|&t| is_concrete_evidence(t, self)),
                    _ => None,
                }
            }
            Expr::StructInit { name, .. } => {
                let ty = self.module.types.lookup(name)?;
                matches!(self.module.types.get(ty), Some(HirType::Struct { .. })).then_some(ty)
            }
            Expr::Call { callee, args } => {
                if let Expr::Identifier(name) = callee.as_ref() {
                    if !local_types.contains_key(name) {
                        if self.overloaded_function_names.contains(name)
                            || self.module.functions.iter().filter(|f| f.name == *name).count() > 1
                        {
                            return None;
                        }
                        if let Some(ty) = self.module.types.lookup(name) {
                            if matches!(self.module.types.get(ty), Some(HirType::Struct { .. })) {
                                return Some(ty);
                            }
                        }
                    }
                }
                if args.iter().any(|a| a.name.is_some() || matches!(a.value, Expr::Spread(_))) {
                    return None;
                }
                if let Expr::Identifier(name) = callee.as_ref() {
                    if let Some(&aty) = local_types.get(name) {
                        return match self.module.types.get(aty) {
                            Some(HirType::Function { params, ret })
                                if params.len() == args.len() && is_concrete_evidence(*ret, self) =>
                            {
                                Some(*ret)
                            }
                            _ => None,
                        };
                    }
                    let fty = self.named_callable_value_type(name)?;
                    return match self.module.types.get(fty) {
                        Some(HirType::Function { params, ret })
                            if params.len() == args.len() && is_concrete_evidence(*ret, self) =>
                        {
                            Some(*ret)
                        }
                        _ => None,
                    };
                }
                let fty = self.ast_expr_type(callee, local_types)?;
                match self.module.types.get(fty) {
                    Some(HirType::Function { params, ret })
                        if params.len() == args.len() && is_concrete_evidence(*ret, self) =>
                    {
                        Some(*ret)
                    }
                    _ => None,
                }
            }
            Expr::Lambda { params, body, .. } => {
                let mut ptys = Vec::with_capacity(params.len());
                let mut scope = local_types.clone();
                for p in params {
                    let ty = self.resolve_type(p.ty.as_ref()?).ok()?;
                    if !is_concrete_evidence(ty, self) {
                        return None;
                    }
                    ptys.push(ty);
                    scope.insert(p.name.clone(), ty);
                }
                let ret = self.ast_expr_type(body, &scope)?;
                is_concrete_evidence(ret, self).then(|| self.module.types.register(HirType::Function { params: ptys, ret }))
            }
            Expr::Cast { target_type, .. } => self
                .resolve_type(target_type)
                .ok()
                .filter(|&t| is_concrete_evidence(t, self)),
            Expr::Unary { op, operand } => match op {
                UnaryOp::Neg => {
                    let t = self.ast_expr_type(operand, local_types)?;
                    matches!(t, TypeId::I64 | TypeId::F64).then_some(t)
                }
                UnaryOp::Not => Some(TypeId::BOOL),
                _ => None,
            },
            Expr::Binary { op, left, right } => {
                let lt = self.ast_expr_type(left, local_types)?;
                let rt = self.ast_expr_type(right, local_types)?;
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => match (lt, rt) {
                        (TypeId::I64, TypeId::I64) => Some(TypeId::I64),
                        (TypeId::F64, TypeId::F64) | (TypeId::F64, TypeId::I64) | (TypeId::I64, TypeId::F64) => {
                            Some(TypeId::F64)
                        }
                        (TypeId::STRING, TypeId::STRING) if matches!(op, BinOp::Add) => Some(TypeId::STRING),
                        _ => None,
                    },
                    BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq => {
                        Some(TypeId::BOOL)
                    }
                    BinOp::And | BinOp::Or if lt == TypeId::BOOL && rt == TypeId::BOOL => Some(TypeId::BOOL),
                    _ => None,
                }
            }
            Expr::If { then_branch, else_branch, .. } => {
                let tt = self.ast_expr_type(then_branch, local_types)?;
                let et = self.ast_expr_type(else_branch.as_ref()?, local_types)?;
                if tt == et {
                    Some(tt)
                } else if matches!((tt, et), (TypeId::I64, TypeId::F64) | (TypeId::F64, TypeId::I64)) {
                    Some(TypeId::F64)
                } else {
                    None
                }
            }
            Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => match nodes.last() {
                Some(Node::Expression(tail)) => self.ast_expr_type(tail, local_types),
                _ => None,
            },
            _ => None,
        }
    }
}
