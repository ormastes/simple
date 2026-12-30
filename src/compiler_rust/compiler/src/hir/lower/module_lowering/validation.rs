use std::collections::HashMap;

use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::{HirExpr, HirExprKind, HirStmt};

impl Lowerer {
    /// Validate that sync functions do not call async functions (design decision #3).
    ///
    /// This implements async validation by checking that sync functions
    /// never call functions that have suspension operators.
    pub(super) fn validate_sync_async_calls(&self) -> LowerResult<()> {
        // Build a map of function names to their suspension status
        let mut function_suspension: HashMap<String, bool> = HashMap::new();
        for func in &self.module.functions {
            function_suspension.insert(func.name.clone(), func.has_suspension);
        }

        // Check each sync function for calls to async functions
        for func in &self.module.functions {
            if func.is_sync {
                // Walk the function body looking for calls to async functions
                for stmt in &func.body {
                    self.check_stmt_for_async_calls(stmt, &func.name, &function_suspension)?;
                }
            }
        }

        Ok(())
    }

    /// Check a statement for async function calls from sync functions.
    pub(super) fn check_stmt_for_async_calls(
        &self,
        stmt: &HirStmt,
        caller_name: &str,
        function_suspension: &HashMap<String, bool>,
    ) -> LowerResult<()> {
        match stmt {
            HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => {
                self.check_expr_for_async_calls(expr, caller_name, function_suspension)?;
            }
            HirStmt::Let { value: Some(expr), .. } => {
                self.check_expr_for_async_calls(expr, caller_name, function_suspension)?;
            }
            HirStmt::Assign { value, .. } => {
                self.check_expr_for_async_calls(value, caller_name, function_suspension)?;
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                self.check_expr_for_async_calls(condition, caller_name, function_suspension)?;
                for s in then_block {
                    self.check_stmt_for_async_calls(s, caller_name, function_suspension)?;
                }
                if let Some(else_stmts) = else_block {
                    for s in else_stmts {
                        self.check_stmt_for_async_calls(s, caller_name, function_suspension)?;
                    }
                }
            }
            HirStmt::While { condition, body, .. } => {
                self.check_expr_for_async_calls(condition, caller_name, function_suspension)?;
                for s in body {
                    self.check_stmt_for_async_calls(s, caller_name, function_suspension)?;
                }
            }
            HirStmt::For { iterable, body, .. } => {
                self.check_expr_for_async_calls(iterable, caller_name, function_suspension)?;
                for s in body {
                    self.check_stmt_for_async_calls(s, caller_name, function_suspension)?;
                }
            }
            HirStmt::Loop { body, .. } => {
                for s in body {
                    self.check_stmt_for_async_calls(s, caller_name, function_suspension)?;
                }
            }
            HirStmt::Assert { condition, .. }
            | HirStmt::Assume { condition, .. }
            | HirStmt::Admit { condition, .. } => {
                self.check_expr_for_async_calls(condition, caller_name, function_suspension)?;
            }
            HirStmt::ProofHint { .. } => {
                // Proof hints contain no async calls
            }
            HirStmt::Calc { steps } => {
                // Check each calc step expression for async calls
                for step in steps {
                    self.check_expr_for_async_calls(&step.expr, caller_name, function_suspension)?;
                }
            }
            HirStmt::Let { value: None, .. }
            | HirStmt::Return(None)
            | HirStmt::InlineAsm { .. }
            | HirStmt::Break
            | HirStmt::Continue => {}
            HirStmt::Defer { .. } => {
                // Defer statements can contain async calls - check the body
                // TODO: Implement defer body validation for async calls
            }
        }
        Ok(())
    }

    /// Check an expression for async function calls from sync functions.
    #[allow(clippy::only_used_in_recursion)] // reason: parameter threaded for consistency with sibling function signatures
    pub(super) fn check_expr_for_async_calls(
        &self,
        expr: &HirExpr,
        caller_name: &str,
        function_suspension: &HashMap<String, bool>,
    ) -> LowerResult<()> {
        match &expr.kind {
            HirExprKind::Call { func, args } => {
                // Check if this is a call to an async function
                if let HirExprKind::Global(callee_name) = &func.kind {
                    if let Some(&has_suspension) = function_suspension.get(callee_name) {
                        if has_suspension {
                            return Err(LowerError::Unsupported(format!(
                                "Sync function '{}' cannot call async function '{}'.\n\
                                 Function '{}' uses suspension operators (~=, if~, while~, for~) and is async.\n\
                                 \n\
                                 To fix:\n\
                                 - Remove the 'sync' keyword from '{}' to allow async behavior, OR\n\
                                 - Replace the call to '{}' with a non-suspending alternative",
                                caller_name, callee_name, callee_name, caller_name, callee_name
                            )));
                        }
                    }
                }
                // Check arguments
                for arg in args {
                    self.check_expr_for_async_calls(arg, caller_name, function_suspension)?;
                }
            }
            HirExprKind::Binary { left, right, .. } => {
                self.check_expr_for_async_calls(left, caller_name, function_suspension)?;
                self.check_expr_for_async_calls(right, caller_name, function_suspension)?;
            }
            HirExprKind::Unary { operand, .. } => {
                self.check_expr_for_async_calls(operand, caller_name, function_suspension)?;
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.check_expr_for_async_calls(condition, caller_name, function_suspension)?;
                self.check_expr_for_async_calls(then_branch, caller_name, function_suspension)?;
                if let Some(else_expr) = else_branch {
                    self.check_expr_for_async_calls(else_expr, caller_name, function_suspension)?;
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                for stmt in stmts {
                    self.check_stmt_for_async_calls(stmt, caller_name, function_suspension)?;
                }
            }
            HirExprKind::Lambda { body, .. } => {
                self.check_expr_for_async_calls(body, caller_name, function_suspension)?;
            }
            HirExprKind::Tuple(exprs) | HirExprKind::Array(exprs) | HirExprKind::VecLiteral(exprs) => {
                for e in exprs {
                    self.check_expr_for_async_calls(e, caller_name, function_suspension)?;
                }
            }
            HirExprKind::ArrayRepeat { value, count } => {
                self.check_expr_for_async_calls(value, caller_name, function_suspension)?;
                self.check_expr_for_async_calls(count, caller_name, function_suspension)?;
            }
            HirExprKind::FieldAccess { receiver, .. } => {
                self.check_expr_for_async_calls(receiver, caller_name, function_suspension)?;
            }
            HirExprKind::Index { receiver, index } => {
                self.check_expr_for_async_calls(receiver, caller_name, function_suspension)?;
                self.check_expr_for_async_calls(index, caller_name, function_suspension)?;
            }
            HirExprKind::StructInit { fields, .. } => {
                for e in fields {
                    self.check_expr_for_async_calls(e, caller_name, function_suspension)?;
                }
            }
            HirExprKind::PointerNew { value, .. } => {
                self.check_expr_for_async_calls(value, caller_name, function_suspension)?;
            }
            HirExprKind::MethodCall { receiver, args, .. } => {
                self.check_expr_for_async_calls(receiver, caller_name, function_suspension)?;
                for arg in args {
                    self.check_expr_for_async_calls(arg, caller_name, function_suspension)?;
                }
            }
            HirExprKind::TypeParamStaticCall { args, .. } => {
                for arg in args {
                    self.check_expr_for_async_calls(arg, caller_name, function_suspension)?;
                }
            }
            HirExprKind::GeneratorCreate { body } | HirExprKind::FutureCreate { body } | HirExprKind::Await(body) => {
                self.check_expr_for_async_calls(body, caller_name, function_suspension)?;
            }
            HirExprKind::ActorSpawn { body } => {
                self.check_expr_for_async_calls(body, caller_name, function_suspension)?;
            }
            HirExprKind::BuiltinCall { args, .. } => {
                for arg in args {
                    self.check_expr_for_async_calls(arg, caller_name, function_suspension)?;
                }
            }
            HirExprKind::Cast { expr, .. } => {
                self.check_expr_for_async_calls(expr, caller_name, function_suspension)?;
            }
            HirExprKind::Ref(expr) | HirExprKind::Deref(expr) => {
                self.check_expr_for_async_calls(expr, caller_name, function_suspension)?;
            }
            HirExprKind::Yield(expr) | HirExprKind::ContractOld(expr) => {
                self.check_expr_for_async_calls(expr, caller_name, function_suspension)?;
            }
            HirExprKind::GpuIntrinsic { args, .. } => {
                for arg in args {
                    self.check_expr_for_async_calls(arg, caller_name, function_suspension)?;
                }
            }
            HirExprKind::NeighborAccess { array, .. } => {
                self.check_expr_for_async_calls(array, caller_name, function_suspension)?;
            }
            HirExprKind::Dict(entries) => {
                for (key, value) in entries {
                    self.check_expr_for_async_calls(key, caller_name, function_suspension)?;
                    self.check_expr_for_async_calls(value, caller_name, function_suspension)?;
                }
            }
            // Leaf expressions - no recursive calls needed
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::Bool(_)
            | HirExprKind::String(_)
            | HirExprKind::Nil
            | HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::ContractResult
            | HirExprKind::ConstGeneric(_) => {}
            HirExprKind::LetIn { value, body, .. } => {
                self.check_expr_for_async_calls(value, caller_name, function_suspension)?;
                self.check_expr_for_async_calls(body, caller_name, function_suspension)?;
            }
        }
        Ok(())
    }
}

/// Receiver-normalised parameter count, identical to `trait_conformance_arity`
/// in `interpreter_eval.rs` (and `pcount` in `scripts/check/check-trait-arity.spl`).
fn trait_conformance_arity(f: &simple_parser::ast::FunctionDef) -> usize {
    f.params.iter().filter(|p| p.name != "self" && p.name != "me").count()
}

/// Trait-impl arity conformance on the HIR (JIT/native) path.
///
/// The interpreter checks this when it registers an impl block
/// (`interpreter_eval.rs`); the JIT never went through that code, so a wrong-arity
/// impl compiled and ran (bug trait_conformance_check_ignores_arity_2026-08-04).
/// Only traits declared in this (flattened) module are checked, and an impl is
/// conformant when it satisfies ANY same-named candidate — the same rule the
/// interpreter applies. Missing methods are left to existing checks.
pub(super) fn validate_trait_impl_arity(ast_module: &simple_parser::ast::Module) -> LowerResult<()> {
    use simple_parser::ast::Node;
    let mut traits: HashMap<&str, Vec<&simple_parser::ast::TraitDef>> = HashMap::new();
    for item in &ast_module.items {
        if let Node::Trait(t) = item {
            traits.entry(t.name.as_str()).or_default().push(t);
        }
    }
    let mut problems: Vec<String> = Vec::new();
    for item in &ast_module.items {
        let Node::Impl(impl_block) = item else { continue };
        let Some(trait_name) = impl_block.trait_name.as_ref() else { continue };
        let Some(candidates) = traits.get(trait_name.as_str()) else { continue };
        let type_name = super::super::Lowerer::impl_target_type_name(&impl_block.target_type)
            .unwrap_or_else(|| format!("{:?}", impl_block.target_type));
        let mut best: Option<Vec<String>> = None;
        for trait_def in candidates {
            let mut p = Vec::new();
            for tm in &trait_def.methods {
                if let Some(im) = impl_block.methods.iter().find(|m| m.name == tm.name) {
                    let (declared, implemented) = (trait_conformance_arity(tm), trait_conformance_arity(im));
                    if declared != implemented {
                        p.push(format!(
                            "type `{}` implements method `{}` from trait `{}` with {} parameter(s), but the trait declares {}",
                            type_name, tm.name, trait_name, implemented, declared
                        ));
                    }
                }
            }
            if p.is_empty() {
                best = None;
                break;
            }
            if best.as_ref().map_or(true, |b| p.len() < b.len()) {
                best = Some(p);
            }
        }
        if let Some(p) = best {
            problems.extend(p);
        }
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(LowerError::Unsupported(format!("trait conformance: {}", problems.join("; "))))
    }
}

/// Reject duplicate `impl` methods (same type, name and signature) so the JIT
/// agrees with the interpreter (bug compiler_interpreter_integration_real_gaps_found_2026-09-06 gap 1).
pub(super) fn validate_no_duplicate_impl_methods(ast_module: &simple_parser::ast::Module) -> LowerResult<()> {
    if let Some(message) = crate::impl_duplicate_check::find_duplicate_impl_method(&ast_module.items) {
        return Err(LowerError::Unsupported(message));
    }
    if let Some(message) = crate::impl_duplicate_check::find_duplicate_top_level_function(&ast_module.items) {
        return Err(LowerError::Unsupported(message));
    }
    if let Some(message) = crate::impl_duplicate_check::find_unit_me_method(&ast_module.items) {
        return Err(LowerError::Unsupported(message));
    }
    Ok(())
}
