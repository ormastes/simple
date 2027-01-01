//! Fast cached pure-integer / boolean scalar VM for the normal interpreter.
//!
//! Pure interpreter recursive calls (e.g. `fib(28)`) and hot scalar helper calls
//! otherwise allocate a new `CowEnv`/`HashMap`, bind parameter names as strings,
//! touch thread-local state tables, and walk raw AST nodes on every invocation.
//! When stack-free, non-capturing pure functions over `i64`/`bool` qualify,
//! we compile their AST once per `Arc<FunctionDef>` into compact slot-indexed
//! bytecode and run nested calls in Rust stack frames without allocating `Env`
//! or heap `Value`s.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::{Arc, Weak};

use simple_parser::ast::{
    AssignOp, BinOp, Block, ClassDef, EnumDef, Expr, FunctionDef, LetStmt, Node, Pattern, Type, UnaryOp,
};
use simple_runtime::value::diagram_sffi;

use crate::error::CompileError;
use crate::interpreter::{
    check_execution_limit, evaluate_expr, is_coverage_enabled, is_execution_limit_enabled, is_timeout_exceeded,
    recursion_depth_budget, timeout_limit_secs, CONST_NAMES, EXTERN_FUNCTIONS,
    FUNCTION_OVERLOADS, GLOBAL_ENUMS, IMMUTABLE_VARS, MODULE_GLOBALS, PRELUDE_UNSHADOWABLE,
};
use crate::interpreter::expr::division_by_zero_error;
use crate::value::{Env, Value};

use super::arg_binding::name_callee;
use super::function_exec::is_call_trace_active;
use super::super::gate_private_call;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FastParamTy {
    AnyScalar,
    I64,
    Bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FastVal {
    Int(i64),
    Bool(bool),
    Unit,
}

impl FastVal {
    fn into_value(self) -> Value {
        match self {
            FastVal::Int(n) => Value::Int(n),
            FastVal::Bool(b) => Value::Bool(b),
            FastVal::Unit => Value::Nil,
        }
    }

    fn from_value(v: &Value, expected: FastParamTy) -> Option<Self> {
        match (v, expected) {
            (Value::Int(n), FastParamTy::I64 | FastParamTy::AnyScalar) => Some(FastVal::Int(*n)),
            (Value::Bool(b), FastParamTy::Bool | FastParamTy::AnyScalar) => Some(FastVal::Bool(*b)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
enum FastUnaryOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Clone, Copy)]
enum FastBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    And,
    Or,
}

#[derive(Clone, Copy)]
enum FastAssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
}

enum FastExpr {
    Int(i64),
    Bool(bool),
    Slot(usize),
    Unary {
        op: FastUnaryOp,
        expr: Box<FastExpr>,
    },
    Binary {
        op: FastBinOp,
        left: Box<FastExpr>,
        right: Box<FastExpr>,
    },
    If {
        cond: Box<FastExpr>,
        then_expr: Box<FastExpr>,
        else_expr: Box<FastExpr>,
    },
    Call {
        callee_idx: usize,
        args: Vec<FastExpr>,
    },
}

enum FastStmt {
    Let {
        slot: usize,
        expr: FastExpr,
    },
    Assign {
        slot: usize,
        op: FastAssignOp,
        expr: FastExpr,
    },
    Expr {
        expr: FastExpr,
        yields_tail: bool,
    },
    If {
        cond: FastExpr,
        then_body: Vec<FastStmt>,
        elifs: Vec<(FastExpr, Vec<FastStmt>)>,
        else_body: Option<Vec<FastStmt>>,
    },
    While {
        cond: FastExpr,
        body: Vec<FastStmt>,
    },
    Return(Option<FastExpr>),
    Break,
    Continue,
}

struct CompiledFastFn {
    name: String,
    params: Vec<FastParamTy>,
    slot_count: usize,
    ret: FastRet,
    is_pure_i64: bool,
    callee_names: Vec<String>,
    body: Vec<FastStmt>,
}

enum CachedEntry {
    Ineligible(Weak<FunctionDef>),
    Compiled(Weak<FunctionDef>, Arc<CompiledFastFn>),
}

const FAST_FN_CACHE_LIMIT: usize = 1024;
const MAX_FAST_SLOTS: usize = 64;

thread_local! {
    static FAST_FN_CACHE: RefCell<HashMap<usize, CachedEntry>> = RefCell::new(HashMap::new());
}

struct Compiler {
    scopes: Vec<HashMap<String, (usize, bool)>>,
    slot_count: usize,
    callee_names: Vec<String>,
    callee_indices: HashMap<String, usize>,
}

impl Compiler {
    fn lookup_slot(&self, name: &str) -> Option<(usize, bool)> {
        for scope in self.scopes.iter().rev() {
            if let Some(&entry) = scope.get(name) {
                return Some(entry);
            }
        }
        None
    }

    fn alloc_slot(&mut self, name: String, mutable: bool) -> Option<usize> {
        if self.slot_count >= MAX_FAST_SLOTS {
            return None;
        }
        let slot = self.slot_count;
        self.slot_count += 1;
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, (slot, mutable));
        }
        Some(slot)
    }

    fn intern_callee(&mut self, name: &str) -> usize {
        if let Some(&idx) = self.callee_indices.get(name) {
            return idx;
        }
        let idx = self.callee_names.len();
        self.callee_names.push(name.to_string());
        self.callee_indices.insert(name.to_string(), idx);
        idx
    }

    fn compile_expr(&mut self, expr: &Expr) -> Option<FastExpr> {
        match expr {
            Expr::Integer(n) => Some(FastExpr::Int(*n)),
            Expr::Bool(b) => Some(FastExpr::Bool(*b)),
            Expr::Identifier(name) => {
                let (slot, _) = self.lookup_slot(name)?;
                Some(FastExpr::Slot(slot))
            }
            Expr::Unary { op, operand } => {
                let uop = match op {
                    UnaryOp::Neg => FastUnaryOp::Neg,
                    UnaryOp::Not => FastUnaryOp::Not,
                    UnaryOp::BitNot => FastUnaryOp::BitNot,
                    _ => return None,
                };
                Some(FastExpr::Unary {
                    op: uop,
                    expr: Box::new(self.compile_expr(operand)?),
                })
            }
            Expr::Binary { op, left, right } => {
                let bop = match op {
                    BinOp::Add => FastBinOp::Add,
                    BinOp::Sub => FastBinOp::Sub,
                    BinOp::Mul => FastBinOp::Mul,
                    BinOp::Div => FastBinOp::Div,
                    BinOp::Mod => FastBinOp::Mod,
                    BinOp::BitAnd => FastBinOp::BitAnd,
                    BinOp::BitOr => FastBinOp::BitOr,
                    BinOp::BitXor => FastBinOp::BitXor,
                    BinOp::Eq => FastBinOp::Eq,
                    BinOp::NotEq => FastBinOp::NotEq,
                    BinOp::Lt => FastBinOp::Lt,
                    BinOp::LtEq => FastBinOp::LtEq,
                    BinOp::Gt => FastBinOp::Gt,
                    BinOp::GtEq => FastBinOp::GtEq,
                    BinOp::And => FastBinOp::And,
                    BinOp::Or => FastBinOp::Or,
                    _ => return None,
                };
                Some(FastExpr::Binary {
                    op: bop,
                    left: Box::new(self.compile_expr(left)?),
                    right: Box::new(self.compile_expr(right)?),
                })
            }
            Expr::If {
                let_pattern: None,
                condition,
                then_branch,
                else_branch: Some(else_branch),
            } => Some(FastExpr::If {
                cond: Box::new(self.compile_expr(condition)?),
                then_expr: Box::new(self.compile_expr(then_branch)?),
                else_expr: Box::new(self.compile_expr(else_branch)?),
            }),
            Expr::Call { callee, args } => {
                let Expr::Identifier(name) = callee.as_ref() else {
                    return None;
                };
                if self.lookup_slot(name).is_some() {
                    return None;
                }
                if args.iter().any(|a| a.name.is_some() || a.label.is_some()) {
                    return None;
                }
                let mut compiled_args = Vec::with_capacity(args.len());
                for a in args {
                    compiled_args.push(self.compile_expr(&a.value)?);
                }
                let callee_idx = self.intern_callee(name);
                Some(FastExpr::Call {
                    callee_idx,
                    args: compiled_args,
                })
            }
            _ => None,
        }
    }

    fn compile_block(&mut self, block: &Block, allow_tail: bool) -> Option<Vec<FastStmt>> {
        self.scopes.push(HashMap::new());
        let len = block.statements.len();
        let mut stmts = Vec::with_capacity(len);
        for (idx, node) in block.statements.iter().enumerate() {
            let is_last = allow_tail && idx + 1 == len;
            let compiled = self.compile_node(node, is_last)?;
            stmts.push(compiled);
        }
        self.scopes.pop();
        Some(stmts)
    }

    fn compile_node(&mut self, node: &Node, is_tail: bool) -> Option<FastStmt> {
        match node {
            Node::Let(LetStmt {
                pattern,
                ty,
                value: Some(value),
                mutability,
                is_ghost: false,
                is_suspend: false,
                ..
            }) => {
                let (name, pat_mut) = match pattern {
                    Pattern::Identifier(n) => (n.clone(), mutability.is_mutable()),
                    Pattern::MutIdentifier(n) => (n.clone(), true),
                    _ => return None,
                };
                if !is_simple_scalar_or_none(ty.as_ref()) {
                    return None;
                }
                let expr = self.compile_expr(value)?;
                let slot = self.alloc_slot(name, pat_mut)?;
                Some(FastStmt::Let { slot, expr })
            }
            Node::Assignment(assign) => {
                let Expr::Identifier(name) = &assign.target else {
                    return None;
                };
                let (slot, mutable) = self.lookup_slot(name)?;
                if !mutable {
                    return None;
                }
                let op = match assign.op {
                    AssignOp::Assign => FastAssignOp::Assign,
                    AssignOp::AddAssign => FastAssignOp::AddAssign,
                    AssignOp::SubAssign => FastAssignOp::SubAssign,
                    AssignOp::MulAssign => FastAssignOp::MulAssign,
                    _ => return None,
                };
                let expr = self.compile_expr(&assign.value)?;
                Some(FastStmt::Assign { slot, op, expr })
            }
            Node::Return(ret) => {
                let expr = match &ret.value {
                    Some(e) => Some(self.compile_expr(e)?),
                    None => None,
                };
                Some(FastStmt::Return(expr))
            }
            Node::If(if_stmt) => {
                if if_stmt.is_suspend || if_stmt.let_pattern.is_some() {
                    return None;
                }
                let cond = self.compile_expr(&if_stmt.condition)?;
                let then_body = self.compile_block(&if_stmt.then_block, is_tail)?;
                let mut elifs = Vec::with_capacity(if_stmt.elif_branches.len());
                for (pat, e_cond, e_block) in &if_stmt.elif_branches {
                    if pat.is_some() {
                        return None;
                    }
                    elifs.push((self.compile_expr(e_cond)?, self.compile_block(e_block, is_tail)?));
                }
                let else_body = match &if_stmt.else_block {
                    Some(b) => Some(self.compile_block(b, is_tail)?),
                    None => None,
                };
                Some(FastStmt::If {
                    cond,
                    then_body,
                    elifs,
                    else_body,
                })
            }
            Node::While(w) => {
                if w.is_suspend || w.let_pattern.is_some() || w.label.is_some() || !w.invariants.is_empty() {
                    return None;
                }
                let cond = self.compile_expr(&w.condition)?;
                let body = self.compile_block(&w.body, false)?;
                Some(FastStmt::While { cond, body })
            }
            Node::Break(b) if b.label.is_none() && b.value.is_none() => Some(FastStmt::Break),
            Node::Continue(c) if c.label.is_none() => Some(FastStmt::Continue),
            Node::Expression(expr) => {
                let compiled = self.compile_expr(expr)?;
                Some(FastStmt::Expr {
                    expr: compiled,
                    yields_tail: is_tail,
                })
            }
            _ => None,
        }
    }
}

fn is_simple_scalar_or_none(ty: Option<&Type>) -> bool {
    match ty {
        None => true,
        Some(Type::Simple(n)) => n == "i64" || n == "bool",
        _ => false,
    }
}

fn parse_param_ty(ty: Option<&Type>) -> Option<FastParamTy> {
    match ty {
        None => Some(FastParamTy::AnyScalar),
        Some(Type::Simple(n)) if n == "i64" => Some(FastParamTy::I64),
        Some(Type::Simple(n)) if n == "bool" => Some(FastParamTy::Bool),
        _ => None,
    }
}

/// What a compiled fast function hands back to its caller.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FastRet {
    /// Declared unit (`-> ()`, `-> unit`, `-> void`): any tail value is dropped.
    Unit,
    /// Declared `-> i64` / `-> bool`: every path must produce a value.
    Value,
    /// No declared return type. Like the general interpreter
    /// (`execute_function_body`), the `return` or tail value comes back as-is
    /// and a body that produces none yields unit (nil). Treating this as
    /// `Unit` returned nil from `fn f(k): k` and `fn g(a: i64, b): a + b`
    /// while every compiled lane returned the value.
    /// Bug: doc/08_tracking/bug/interp_fast_fn_untyped_return_nil_2026-12-09.md
    Undeclared,
}

fn classify_return_ty(ty: Option<&Type>) -> Option<FastRet> {
    match ty {
        None => Some(FastRet::Undeclared),
        Some(Type::Tuple(v)) if v.is_empty() => Some(FastRet::Unit),
        Some(Type::Simple(n)) if n == "()" || n == "unit" || n == "void" => Some(FastRet::Unit),
        Some(Type::Simple(n)) if n == "i64" || n == "bool" => Some(FastRet::Value),
        _ => None,
    }
}

fn compile_function(func: &FunctionDef) -> Option<CompiledFastFn> {
    if func.is_abstract
        || func.is_generator
        || func.is_async()
        || !func.generic_params.is_empty()
        || !func.type_bindings.is_empty()
        || !func.decorators.is_empty()
        || crate::hir::lower::module_lowering::ast_extern_runtime_target(func).is_some()
        || func.bounds_block.is_some()
        || func.contract.is_some()
        || func.return_constraint.is_some()
        || func.body.statements.is_empty()
    {
        return None;
    }
    let ret = classify_return_ty(func.return_type.as_ref())?;
    let mut param_tys = Vec::with_capacity(func.params.len());
    let mut initial_scope = HashMap::with_capacity(func.params.len());
    for (idx, p) in func.params.iter().enumerate() {
        if p.default.is_some() || p.inject || p.variadic || p.call_site_label.is_some() || p.mutability.is_mutable() {
            return None;
        }
        param_tys.push(parse_param_ty(p.ty.as_ref())?);
        initial_scope.insert(p.name.clone(), (idx, false));
    }
    if param_tys.len() >= MAX_FAST_SLOTS {
        return None;
    }

    let mut compiler = Compiler {
        scopes: vec![initial_scope],
        slot_count: param_tys.len(),
        callee_names: Vec::new(),
        callee_indices: HashMap::new(),
    };
    // Tail values in value-returning functions without explicit `return` must yield
    // cleanly from their final statement, so bail if the tail statement can fall
    // through empty. An undeclared return keeps its tail value but may fall through.
    let body = compiler.compile_block(&func.body, ret != FastRet::Unit)?;
    if ret == FastRet::Value {
        match body.last() {
            Some(FastStmt::Return(Some(_)) | FastStmt::Expr { yields_tail: true, .. }) => {}
            Some(FastStmt::If { else_body: Some(_), .. }) => {}
            _ => return None,
        }
    }

    let is_i64_ret = matches!(func.return_type.as_ref(), Some(Type::Simple(n)) if n == "i64");
    let is_pure_i64 = is_i64_ret
        && compiler.slot_count <= 8
        && param_tys.iter().all(|p| *p == FastParamTy::I64)
        && stmts_are_pure_i64(&body);

    Some(CompiledFastFn {
        name: func.name.clone(),
        params: param_tys,
        slot_count: compiler.slot_count,
        ret,
        is_pure_i64,
        callee_names: compiler.callee_names,
        body,
    })
}

fn expr_is_pure_i64(expr: &FastExpr) -> bool {
    match expr {
        FastExpr::Int(_) | FastExpr::Slot(_) | FastExpr::Call { .. } => true,
        FastExpr::Unary {
            op: FastUnaryOp::Neg | FastUnaryOp::BitNot,
            expr,
        } => expr_is_pure_i64(expr),
        FastExpr::Binary {
            op:
                FastBinOp::Add
                | FastBinOp::Sub
                | FastBinOp::Mul
                | FastBinOp::Div
                | FastBinOp::Mod
                | FastBinOp::BitAnd
                | FastBinOp::BitOr
                | FastBinOp::BitXor,
            left,
            right,
        } => expr_is_pure_i64(left) && expr_is_pure_i64(right),
        FastExpr::If {
            cond,
            then_expr,
            else_expr,
        } => cond_is_pure_i64(cond) && expr_is_pure_i64(then_expr) && expr_is_pure_i64(else_expr),
        _ => false,
    }
}

fn cond_is_pure_i64(expr: &FastExpr) -> bool {
    match expr {
        FastExpr::Bool(_) => true,
        FastExpr::Unary {
            op: FastUnaryOp::Not,
            expr,
        } => cond_is_pure_i64(expr),
        FastExpr::Binary {
            op: FastBinOp::And | FastBinOp::Or,
            left,
            right,
        } => cond_is_pure_i64(left) && cond_is_pure_i64(right),
        FastExpr::Binary {
            op: FastBinOp::Eq | FastBinOp::NotEq | FastBinOp::Lt | FastBinOp::LtEq | FastBinOp::Gt | FastBinOp::GtEq,
            left,
            right,
        } => expr_is_pure_i64(left) && expr_is_pure_i64(right),
        other => expr_is_pure_i64(other),
    }
}

fn stmts_are_pure_i64(stmts: &[FastStmt]) -> bool {
    stmts.iter().all(|stmt| match stmt {
        FastStmt::Let { expr, .. } | FastStmt::Assign { expr, .. } | FastStmt::Expr { expr, .. } => expr_is_pure_i64(expr),
        FastStmt::Return(Some(expr)) => expr_is_pure_i64(expr),
        FastStmt::Return(None) => false,
        FastStmt::Break | FastStmt::Continue => true,
        FastStmt::While { cond, body } => cond_is_pure_i64(cond) && stmts_are_pure_i64(body),
        FastStmt::If {
            cond,
            then_body,
            elifs,
            else_body,
        } => {
            cond_is_pure_i64(cond)
                && stmts_are_pure_i64(then_body)
                && elifs.iter().all(|(c, b)| cond_is_pure_i64(c) && stmts_are_pure_i64(b))
                && else_body.as_ref().map_or(true, |b| stmts_are_pure_i64(b))
        }
    })
}

fn get_or_compile(func: &Arc<FunctionDef>) -> Option<Arc<CompiledFastFn>> {
    let key = Arc::as_ptr(func) as usize;
    FAST_FN_CACHE.with(|cell| {
        let mut cache = cell.borrow_mut();
        if let Some(entry) = cache.get(&key) {
            match entry {
                CachedEntry::Compiled(weak, compiled) if weak.as_ptr() == Arc::as_ptr(func) && weak.strong_count() > 0 => {
                    return Some(Arc::clone(compiled));
                }
                CachedEntry::Ineligible(weak) if weak.as_ptr() == Arc::as_ptr(func) && weak.strong_count() > 0 => {
                    return None;
                }
                _ => {}
            }
        }
        if cache.len() >= FAST_FN_CACHE_LIMIT {
            cache.clear();
        }
        match compile_function(func) {
            Some(compiled) => {
                let arc = Arc::new(compiled);
                cache.insert(key, CachedEntry::Compiled(Arc::downgrade(func), Arc::clone(&arc)));
                Some(arc)
            }
            None => {
                cache.insert(key, CachedEntry::Ineligible(Arc::downgrade(func)));
                None
            }
        }
    })
}

#[derive(Clone, Copy)]
enum Flow {
    Next(Option<FastVal>),
    Return(FastVal),
    Break,
    Continue,
}

struct ExecCtx<'a> {
    fns: &'a [Arc<CompiledFastFn>],
    callee_tables: &'a [Vec<usize>],
    call_count: u64,
    depth: usize,
    depth_limit: Option<usize>,
    execution_limit_enabled: bool,
}

fn eval_unary(op: FastUnaryOp, v: FastVal) -> Result<FastVal, CompileError> {
    match (op, v) {
        (FastUnaryOp::Neg, FastVal::Int(n)) => Ok(FastVal::Int(n.wrapping_neg())),
        (FastUnaryOp::Not, FastVal::Bool(b)) => Ok(FastVal::Bool(!b)),
        (FastUnaryOp::BitNot, FastVal::Int(n)) => Ok(FastVal::Int(!n)),
        _ => Err(CompileError::semantic("type mismatch in unary operation".to_string())),
    }
}

fn eval_binary(op: FastBinOp, l: FastVal, r: FastVal) -> Result<FastVal, CompileError> {
    match (op, l, r) {
        (FastBinOp::Add, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Int(a.wrapping_add(b))),
        (FastBinOp::Sub, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Int(a.wrapping_sub(b))),
        (FastBinOp::Mul, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Int(a.wrapping_mul(b))),
        (FastBinOp::Div, FastVal::Int(a), FastVal::Int(b)) => {
            if b == 0 {
                Err(division_by_zero_error("division by zero", "cannot divide by zero"))
            } else {
                Ok(FastVal::Int(a.wrapping_div(b)))
            }
        }
        (FastBinOp::Mod, FastVal::Int(a), FastVal::Int(b)) => {
            if b == 0 {
                Err(division_by_zero_error("modulo by zero", "cannot perform modulo by zero"))
            } else {
                Ok(FastVal::Int(a.wrapping_rem(b)))
            }
        }
        (FastBinOp::BitAnd, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Int(a & b)),
        (FastBinOp::BitOr, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Int(a | b)),
        (FastBinOp::BitXor, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Int(a ^ b)),
        (FastBinOp::Eq, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Bool(a == b)),
        (FastBinOp::Eq, FastVal::Bool(a), FastVal::Bool(b)) => Ok(FastVal::Bool(a == b)),
        (FastBinOp::NotEq, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Bool(a != b)),
        (FastBinOp::NotEq, FastVal::Bool(a), FastVal::Bool(b)) => Ok(FastVal::Bool(a != b)),
        (FastBinOp::Lt, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Bool(a < b)),
        (FastBinOp::LtEq, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Bool(a <= b)),
        (FastBinOp::Gt, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Bool(a > b)),
        (FastBinOp::GtEq, FastVal::Int(a), FastVal::Int(b)) => Ok(FastVal::Bool(a >= b)),
        _ => Err(CompileError::semantic("type mismatch in binary operation".to_string())),
    }
}

fn truthy(v: FastVal) -> Result<bool, CompileError> {
    match v {
        FastVal::Bool(b) => Ok(b),
        FastVal::Int(n) => Ok(n != 0),
        FastVal::Unit => Err(CompileError::semantic("expected boolean condition".to_string())),
    }
}

fn eval_expr(
    expr: &FastExpr,
    slots: &[FastVal],
    callee_map: &[usize],
    ctx: &mut ExecCtx<'_>,
) -> Result<FastVal, CompileError> {
    match expr {
        FastExpr::Int(n) => Ok(FastVal::Int(*n)),
        FastExpr::Bool(b) => Ok(FastVal::Bool(*b)),
        FastExpr::Slot(s) => Ok(slots[*s]),
        FastExpr::Unary { op, expr } => {
            let v = eval_expr(expr, slots, callee_map, ctx)?;
            eval_unary(*op, v)
        }
        FastExpr::Binary { op, left, right } => match op {
            FastBinOp::And => {
                let lv = eval_expr(left, slots, callee_map, ctx)?;
                if !truthy(lv)? {
                    Ok(FastVal::Bool(false))
                } else {
                    let rv = eval_expr(right, slots, callee_map, ctx)?;
                    Ok(FastVal::Bool(truthy(rv)?))
                }
            }
            FastBinOp::Or => {
                let lv = eval_expr(left, slots, callee_map, ctx)?;
                if truthy(lv)? {
                    Ok(FastVal::Bool(true))
                } else {
                    let rv = eval_expr(right, slots, callee_map, ctx)?;
                    Ok(FastVal::Bool(truthy(rv)?))
                }
            }
            _ => {
                let lv = eval_expr(left, slots, callee_map, ctx)?;
                let rv = eval_expr(right, slots, callee_map, ctx)?;
                eval_binary(*op, lv, rv)
            }
        },
        FastExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = eval_expr(cond, slots, callee_map, ctx)?;
            if truthy(c)? {
                eval_expr(then_expr, slots, callee_map, ctx)
            } else {
                eval_expr(else_expr, slots, callee_map, ctx)
            }
        }
        FastExpr::Call { callee_idx, args } => {
            let target_fn_idx = callee_map[*callee_idx];
            let callee = &ctx.fns[target_fn_idx];
            if args.len() != callee.params.len() {
                return Err(CompileError::semantic(format!(
                    "function `{}` expects {} argument(s), got {}",
                    callee.name,
                    callee.params.len(),
                    args.len()
                )));
            }
            if callee.slot_count <= 4 {
                let mut next_slots = [FastVal::Unit; 4];
                for (i, arg_expr) in args.iter().enumerate() {
                    let v = eval_expr(arg_expr, slots, callee_map, ctx)?;
                    match (v, callee.params[i]) {
                        (FastVal::Int(_), FastParamTy::I64 | FastParamTy::AnyScalar)
                        | (FastVal::Bool(_), FastParamTy::Bool | FastParamTy::AnyScalar) => {
                            next_slots[i] = v;
                        }
                        _ => return Err(CompileError::semantic(format!("argument type mismatch in `{}`", callee.name))),
                    }
                }
                call_fn(target_fn_idx, &mut next_slots, ctx)
            } else if callee.slot_count <= 16 {
                let mut next_slots = [FastVal::Unit; 16];
                for (i, arg_expr) in args.iter().enumerate() {
                    let v = eval_expr(arg_expr, slots, callee_map, ctx)?;
                    match (v, callee.params[i]) {
                        (FastVal::Int(_), FastParamTy::I64 | FastParamTy::AnyScalar)
                        | (FastVal::Bool(_), FastParamTy::Bool | FastParamTy::AnyScalar) => {
                            next_slots[i] = v;
                        }
                        _ => return Err(CompileError::semantic(format!("argument type mismatch in `{}`", callee.name))),
                    }
                }
                call_fn(target_fn_idx, &mut next_slots, ctx)
            } else {
                let mut next_slots = [FastVal::Unit; MAX_FAST_SLOTS];
                for (i, arg_expr) in args.iter().enumerate() {
                    let v = eval_expr(arg_expr, slots, callee_map, ctx)?;
                    match (v, callee.params[i]) {
                        (FastVal::Int(_), FastParamTy::I64 | FastParamTy::AnyScalar)
                        | (FastVal::Bool(_), FastParamTy::Bool | FastParamTy::AnyScalar) => {
                            next_slots[i] = v;
                        }
                        _ => return Err(CompileError::semantic(format!("argument type mismatch in `{}`", callee.name))),
                    }
                }
                call_fn(target_fn_idx, &mut next_slots, ctx)
            }
        }
    }
}

fn exec_stmts(
    stmts: &[FastStmt],
    slots: &mut [FastVal],
    callee_map: &[usize],
    ctx: &mut ExecCtx<'_>,
) -> Result<Flow, CompileError> {
    let mut last = None;
    for stmt in stmts {
        match stmt {
            FastStmt::Let { slot, expr } => {
                slots[*slot] = eval_expr(expr, slots, callee_map, ctx)?;
                last = None;
            }
            FastStmt::Assign { slot, op, expr } => {
                let rhs = eval_expr(expr, slots, callee_map, ctx)?;
                slots[*slot] = match (*op, slots[*slot], rhs) {
                    (FastAssignOp::Assign, _, _) => rhs,
                    (FastAssignOp::AddAssign, FastVal::Int(a), FastVal::Int(b)) => FastVal::Int(a.wrapping_add(b)),
                    (FastAssignOp::SubAssign, FastVal::Int(a), FastVal::Int(b)) => FastVal::Int(a.wrapping_sub(b)),
                    (FastAssignOp::MulAssign, FastVal::Int(a), FastVal::Int(b)) => FastVal::Int(a.wrapping_mul(b)),
                    _ => return Err(CompileError::semantic("type mismatch in assignment".to_string())),
                };
                last = None;
            }
            FastStmt::Expr { expr, yields_tail } => {
                let val = eval_expr(expr, slots, callee_map, ctx)?;
                last = if *yields_tail { Some(val) } else { None };
            }
            FastStmt::Return(opt) => {
                let val = match opt {
                    Some(e) => eval_expr(e, slots, callee_map, ctx)?,
                    None => FastVal::Unit,
                };
                return Ok(Flow::Return(val));
            }
            FastStmt::Break => return Ok(Flow::Break),
            FastStmt::Continue => return Ok(Flow::Continue),
            FastStmt::If {
                cond,
                then_body,
                elifs,
                else_body,
            } => {
                let c = eval_expr(cond, slots, callee_map, ctx)?;
                let flow = if truthy(c)? {
                    exec_stmts(then_body, slots, callee_map, ctx)?
                } else {
                    let mut chosen = None;
                    for (e_cond, e_body) in elifs {
                        let ec = eval_expr(e_cond, slots, callee_map, ctx)?;
                        if truthy(ec)? {
                            chosen = Some(e_body);
                            break;
                        }
                    }
                    if let Some(body) = chosen {
                        exec_stmts(body, slots, callee_map, ctx)?
                    } else if let Some(body) = else_body {
                        exec_stmts(body, slots, callee_map, ctx)?
                    } else {
                        Flow::Next(None)
                    }
                };
                match flow {
                    Flow::Next(v) => last = v,
                    other => return Ok(other),
                }
            }
            FastStmt::While { cond, body } => {
                let mut iter = 0u64;
                loop {
                    if iter & 0x3ff == 0 && is_timeout_exceeded() {
                        return Err(CompileError::TimeoutExceeded {
                            timeout_secs: timeout_limit_secs(),
                        });
                    }
                    if ctx.execution_limit_enabled {
                        check_execution_limit()?;
                    }
                    iter = iter.wrapping_add(1);
                    let c = eval_expr(cond, slots, callee_map, ctx)?;
                    if !truthy(c)? {
                        break;
                    }
                    match exec_stmts(body, slots, callee_map, ctx)? {
                        Flow::Next(_) | Flow::Continue => {}
                        Flow::Break => break,
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                    }
                }
                last = None;
            }
        }
    }
    Ok(Flow::Next(last))
}

#[inline]
fn call_fn(fn_idx: usize, slots: &mut [FastVal], ctx: &mut ExecCtx<'_>) -> Result<FastVal, CompileError> {
    let f = &ctx.fns[fn_idx];
    if let Some(limit) = ctx.depth_limit {
        if ctx.depth >= limit {
            return Err(CompileError::StackOverflow {
                depth: ctx.depth as u64,
                limit: limit as u64,
                function_name: f.name.clone(),
            });
        }
    }
    if ctx.call_count & 0xfff == 0 && is_timeout_exceeded() {
        return Err(CompileError::TimeoutExceeded {
            timeout_secs: timeout_limit_secs(),
        });
    }
    if ctx.execution_limit_enabled {
        check_execution_limit()?;
    }
    ctx.call_count = ctx.call_count.wrapping_add(1);
    ctx.depth += 1;
    let callee_map = &ctx.callee_tables[fn_idx];
    let flow = exec_stmts(&f.body, &mut slots[..f.slot_count], callee_map, ctx);
    ctx.depth -= 1;
    match flow? {
        Flow::Return(v) | Flow::Next(Some(v)) => Ok(if f.ret == FastRet::Unit { FastVal::Unit } else { v }),
        Flow::Next(None) if f.ret != FastRet::Value => Ok(FastVal::Unit),
        Flow::Next(None) => Err(CompileError::semantic(format!(
            "missing return in non-unit function '{}'",
            f.name
        ))),
        Flow::Break | Flow::Continue => Err(CompileError::semantic(format!(
            "invalid break/continue outside loop in '{}'",
            f.name
        ))),
    }
}

fn callee_name_unshadowed(
    name: &str,
    func: &Arc<FunctionDef>,
    env: &Env,
    classes: &HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
) -> Result<bool, CompileError> {
    if PRELUDE_UNSHADOWABLE.contains(&name)
        || classes.contains_key(name)
        || enums.contains_key(name)
        || env.get(name).is_some()
    {
        return Ok(false);
    }
    if CONST_NAMES.with(|c| c.borrow().contains(name))
        || IMMUTABLE_VARS.with(|c| c.borrow().contains(name))
        || EXTERN_FUNCTIONS.with(|c| c.borrow().contains(name))
        || FUNCTION_OVERLOADS.with(|c| c.borrow().contains_key(name))
        || GLOBAL_ENUMS.with(|c| c.borrow().contains_key(name))
        || MODULE_GLOBALS.with(|c| c.borrow().contains_key(name))
    {
        return Ok(false);
    }
    gate_private_call(name, func)?;
    Ok(true)
}

pub(crate) enum FastCallOutcome {
    Executed(Value),
    Declined,
}

/// Attempt to execute `func` (and any pure recursive/peer callees) in the fast scalar VM.
/// Always falls back cleanly (`FastCallOutcome::Declined`) before evaluating any arguments
/// if `func` or its call graph is ineligible or shadowed.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_exec_fast_fn(
    func: &Arc<FunctionDef>,
    args: &[simple_parser::ast::Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<FastCallOutcome, CompileError> {
    if is_coverage_enabled()
        || crate::runtime_profile::is_profiling_active()
        || diagram_sffi::is_diagram_enabled()
        || is_call_trace_active()
        || args.iter().any(|a| a.name.is_some() || a.label.is_some() || matches!(a.value, Expr::Spread(_)))
    {
        return Ok(FastCallOutcome::Declined);
    }

    let Some(root_compiled) = get_or_compile(func) else {
        return Ok(FastCallOutcome::Declined);
    };
    if args.len() != root_compiled.params.len() {
        return Ok(FastCallOutcome::Declined);
    }

    // Resolve the transitive pure callee closure once per outer entry.
    let mut resolved: Vec<Arc<CompiledFastFn>> = vec![Arc::clone(&root_compiled)];
    let mut visited: HashMap<String, usize> = HashMap::from([(root_compiled.name.clone(), 0)]);
    let mut callee_tables: Vec<Vec<usize>> = Vec::new();
    let mut idx = 0usize;
    while idx < resolved.len() {
        let cur = Arc::clone(&resolved[idx]);
        let mut row = Vec::with_capacity(cur.callee_names.len());
        for callee_name in &cur.callee_names {
            let target_idx = if let Some(&existing) = visited.get(callee_name) {
                existing
            } else {
                let Some(callee_def) = functions.get(callee_name).cloned() else {
                    return Ok(FastCallOutcome::Declined);
                };
                if !callee_name_unshadowed(callee_name, &callee_def, env, classes, enums)? {
                    return Ok(FastCallOutcome::Declined);
                }
                let Some(callee_compiled) = get_or_compile(&callee_def) else {
                    return Ok(FastCallOutcome::Declined);
                };
                let new_idx = resolved.len();
                visited.insert(callee_name.clone(), new_idx);
                resolved.push(callee_compiled);
                new_idx
            };
            row.push(target_idx);
        }
        callee_tables.push(row);
        idx += 1;
    }

    let (base_depth, depth_limit) = match recursion_depth_budget() {
        Some((d, limit)) => (d, Some(limit)),
        None => (0, None),
    };

    // Enforce typed-literal parameter admission (e.g. `bool` / narrow-int
    // parameters) before evaluating entry arguments, matching `bind_args` and
    // preventing the `!all_scalar` fallback to `exec_function_with_values`
    // (which has no AST `arg_exprs`) from silently coercing literal non-bools.
    super::reject_accessor_args(&func.name, &func.params, args, env, functions, classes, enums)?;
    super::reject_typed_literal_args_for_slice(&func.params, args)
        .map_err(|e| super::name_callee(e, func))?;

    // Evaluate entry arguments safely once via the standard expression evaluator.
    // Note: if any evaluated argument is not an Int/Bool matching the signature,
    // fall back to `exec_function_with_values` without double-evaluating arguments.
    let mut slots = [FastVal::Unit; MAX_FAST_SLOTS];
    let mut raw_values = Vec::with_capacity(args.len());
    let mut all_scalar = true;
    for (i, arg) in args.iter().enumerate() {
        let expected_ty = (root_compiled.params[i] == FastParamTy::Bool)
            .then(|| simple_parser::ast::Type::Simple("bool".to_string()));
        let _arg_expected_target = crate::interpreter::push_expected_target_type(expected_ty);
        let val = evaluate_expr(&arg.value, env, functions, classes, enums, impl_methods)?;
        if all_scalar {
            if let Some(fv) = FastVal::from_value(&val, root_compiled.params[i]) {
                slots[i] = fv;
            } else {
                all_scalar = false;
            }
        }
        raw_values.push(val);
    }
    if !all_scalar {
        let res = super::exec_function_with_values(func, &raw_values, env, functions, classes, enums, impl_methods)?;
        return Ok(FastCallOutcome::Executed(res));
    }

    let mut ctx = ExecCtx {
        fns: &resolved,
        callee_tables: &callee_tables,
        call_count: 0,
        depth: base_depth,
        depth_limit,
        execution_limit_enabled: is_execution_limit_enabled(),
    };
    if resolved.iter().all(|f| f.is_pure_i64) {
        let mut i64_slots = [0i64; 8];
        for (i, val) in slots[..root_compiled.params.len()].iter().enumerate() {
            if let FastVal::Int(n) = val {
                i64_slots[i] = *n;
            }
        }
        let out = call_i64_fn(0, &mut i64_slots, &mut ctx).map_err(|e| name_callee(e, func))?;
        return Ok(FastCallOutcome::Executed(Value::Int(out)));
    }
    let out = call_fn(0, &mut slots, &mut ctx).map_err(|e| name_callee(e, func))?;
    Ok(FastCallOutcome::Executed(out.into_value()))
}

#[derive(Clone, Copy)]
enum I64Flow {
    Next(Option<i64>),
    Return(i64),
    Break,
    Continue,
}

#[inline(always)]
fn eval_i64_cond(
    expr: &FastExpr,
    slots: &[i64; 8],
    callee_map: &[usize],
    ctx: &mut ExecCtx<'_>,
) -> Result<bool, CompileError> {
    match expr {
        FastExpr::Bool(b) => Ok(*b),
        FastExpr::Unary {
            op: FastUnaryOp::Not,
            expr,
        } => Ok(!eval_i64_cond(expr, slots, callee_map, ctx)?),
        FastExpr::Binary {
            op: FastBinOp::And,
            left,
            right,
        } => {
            if !eval_i64_cond(left, slots, callee_map, ctx)? {
                Ok(false)
            } else {
                eval_i64_cond(right, slots, callee_map, ctx)
            }
        }
        FastExpr::Binary {
            op: FastBinOp::Or,
            left,
            right,
        } => {
            if eval_i64_cond(left, slots, callee_map, ctx)? {
                Ok(true)
            } else {
                eval_i64_cond(right, slots, callee_map, ctx)
            }
        }
        FastExpr::Binary { op, left, right } => {
            let l = eval_i64_expr(left, slots, callee_map, ctx)?;
            let r = eval_i64_expr(right, slots, callee_map, ctx)?;
            Ok(match op {
                FastBinOp::Lt => l < r,
                FastBinOp::LtEq => l <= r,
                FastBinOp::Gt => l > r,
                FastBinOp::GtEq => l >= r,
                FastBinOp::Eq => l == r,
                FastBinOp::NotEq => l != r,
                _ => unreachable!("non-comparison op in pure i64 condition"),
            })
        }
        other => Ok(eval_i64_expr(other, slots, callee_map, ctx)? != 0),
    }
}

#[inline(always)]
fn eval_i64_expr(
    expr: &FastExpr,
    slots: &[i64; 8],
    callee_map: &[usize],
    ctx: &mut ExecCtx<'_>,
) -> Result<i64, CompileError> {
    match expr {
        FastExpr::Int(n) => Ok(*n),
        FastExpr::Slot(s) => Ok(slots[*s]),
        FastExpr::Unary { op, expr } => {
            let v = eval_i64_expr(expr, slots, callee_map, ctx)?;
            Ok(match op {
                FastUnaryOp::Neg => v.wrapping_neg(),
                FastUnaryOp::BitNot => !v,
                FastUnaryOp::Not => unreachable!("Not in pure i64 value expr"),
            })
        }
        FastExpr::Binary { op, left, right } => {
            let l = eval_i64_expr(left, slots, callee_map, ctx)?;
            let r = eval_i64_expr(right, slots, callee_map, ctx)?;
            Ok(match op {
                FastBinOp::Add => l.wrapping_add(r),
                FastBinOp::Sub => l.wrapping_sub(r),
                FastBinOp::Mul => l.wrapping_mul(r),
                FastBinOp::Div => {
                    if r == 0 {
                        return Err(division_by_zero_error("division by zero", "cannot divide by zero"));
                    }
                    l.wrapping_div(r)
                }
                FastBinOp::Mod => {
                    if r == 0 {
                        return Err(division_by_zero_error("modulo by zero", "cannot perform modulo by zero"));
                    }
                    l.wrapping_rem(r)
                }
                FastBinOp::BitAnd => l & r,
                FastBinOp::BitOr => l | r,
                FastBinOp::BitXor => l ^ r,
                _ => unreachable!("non-int binary op in pure i64 expr"),
            })
        }
        FastExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            if eval_i64_cond(cond, slots, callee_map, ctx)? {
                eval_i64_expr(then_expr, slots, callee_map, ctx)
            } else {
                eval_i64_expr(else_expr, slots, callee_map, ctx)
            }
        }
        FastExpr::Call { callee_idx, args } => {
            let target_fn_idx = callee_map[*callee_idx];
            let callee = &ctx.fns[target_fn_idx];
            if args.len() != callee.params.len() {
                return Err(CompileError::semantic(format!(
                    "function `{}` expects {} argument(s), got {}",
                    callee.name,
                    callee.params.len(),
                    args.len()
                )));
            }
            let mut next_slots = [0i64; 8];
            for (i, arg_expr) in args.iter().enumerate() {
                next_slots[i] = eval_i64_expr(arg_expr, slots, callee_map, ctx)?;
            }
            call_i64_fn(target_fn_idx, &mut next_slots, ctx)
        }
        FastExpr::Bool(_) => unreachable!("bool literal in pure i64 value expr"),
    }
}

#[inline(always)]
fn exec_i64_stmts(
    stmts: &[FastStmt],
    slots: &mut [i64; 8],
    callee_map: &[usize],
    ctx: &mut ExecCtx<'_>,
) -> Result<I64Flow, CompileError> {
    let mut last = None;
    for stmt in stmts {
        match stmt {
            FastStmt::Let { slot, expr } => {
                slots[*slot] = eval_i64_expr(expr, slots, callee_map, ctx)?;
                last = None;
            }
            FastStmt::Assign { slot, op, expr } => {
                let rhs = eval_i64_expr(expr, slots, callee_map, ctx)?;
                slots[*slot] = match op {
                    FastAssignOp::Assign => rhs,
                    FastAssignOp::AddAssign => slots[*slot].wrapping_add(rhs),
                    FastAssignOp::SubAssign => slots[*slot].wrapping_sub(rhs),
                    FastAssignOp::MulAssign => slots[*slot].wrapping_mul(rhs),
                };
                last = None;
            }
            FastStmt::Expr { expr, yields_tail } => {
                let v = eval_i64_expr(expr, slots, callee_map, ctx)?;
                last = if *yields_tail { Some(v) } else { None };
            }
            FastStmt::Return(Some(e)) => {
                return Ok(I64Flow::Return(eval_i64_expr(e, slots, callee_map, ctx)?));
            }
            FastStmt::Return(None) => unreachable!("empty return in pure i64 fn"),
            FastStmt::Break => return Ok(I64Flow::Break),
            FastStmt::Continue => return Ok(I64Flow::Continue),
            FastStmt::If {
                cond,
                then_body,
                elifs,
                else_body,
            } => {
                let flow = if eval_i64_cond(cond, slots, callee_map, ctx)? {
                    exec_i64_stmts(then_body, slots, callee_map, ctx)?
                } else {
                    let mut chosen = None;
                    for (e_cond, e_body) in elifs {
                        if eval_i64_cond(e_cond, slots, callee_map, ctx)? {
                            chosen = Some(e_body);
                            break;
                        }
                    }
                    if let Some(b) = chosen {
                        exec_i64_stmts(b, slots, callee_map, ctx)?
                    } else if let Some(b) = else_body {
                        exec_i64_stmts(b, slots, callee_map, ctx)?
                    } else {
                        I64Flow::Next(None)
                    }
                };
                match flow {
                    I64Flow::Next(v) => last = v,
                    other => return Ok(other),
                }
            }
            FastStmt::While { cond, body } => {
                let mut iter = 0u64;
                loop {
                    if iter & 0x3ff == 0 && is_timeout_exceeded() {
                        return Err(CompileError::TimeoutExceeded {
                            timeout_secs: timeout_limit_secs(),
                        });
                    }
                    if ctx.execution_limit_enabled {
                        check_execution_limit()?;
                    }
                    iter = iter.wrapping_add(1);
                    if !eval_i64_cond(cond, slots, callee_map, ctx)? {
                        break;
                    }
                    match exec_i64_stmts(body, slots, callee_map, ctx)? {
                        I64Flow::Next(_) | I64Flow::Continue => {}
                        I64Flow::Break => break,
                        I64Flow::Return(v) => return Ok(I64Flow::Return(v)),
                    }
                }
                last = None;
            }
        }
    }
    Ok(I64Flow::Next(last))
}

#[inline]
fn call_i64_fn(fn_idx: usize, slots: &mut [i64; 8], ctx: &mut ExecCtx<'_>) -> Result<i64, CompileError> {
    let f = &ctx.fns[fn_idx];
    if let Some(limit) = ctx.depth_limit {
        if ctx.depth >= limit {
            return Err(CompileError::StackOverflow {
                depth: ctx.depth as u64,
                limit: limit as u64,
                function_name: f.name.clone(),
            });
        }
    }
    if ctx.call_count & 0xfff == 0 && is_timeout_exceeded() {
        return Err(CompileError::TimeoutExceeded {
            timeout_secs: timeout_limit_secs(),
        });
    }
    if ctx.execution_limit_enabled {
        check_execution_limit()?;
    }
    ctx.call_count = ctx.call_count.wrapping_add(1);
    ctx.depth += 1;
    let flow = exec_i64_stmts(&f.body, slots, &ctx.callee_tables[fn_idx], ctx);
    ctx.depth -= 1;
    match flow? {
        I64Flow::Return(v) => Ok(v),
        I64Flow::Next(Some(v)) => Ok(v),
        I64Flow::Next(None) => Err(CompileError::semantic(format!(
            "missing return in non-unit function '{}'",
            f.name
        ))),
        I64Flow::Break | I64Flow::Continue => Err(CompileError::semantic(format!(
            "invalid break/continue outside loop in '{}'",
            f.name
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::ast::Argument;
    use simple_parser::Parser;

    fn parse_fns(src: &str) -> HashMap<String, Arc<FunctionDef>> {
        let module = Parser::new(src).parse().expect("parse");
        let mut map = HashMap::new();
        for node in module.items {
            if let Node::Function(f) = node {
                map.insert(f.name.clone(), Arc::new(f));
            }
        }
        map
    }

    fn int_arg(v: i64) -> Argument {
        Argument::new(None, Expr::Integer(v))
    }

    #[test]
    fn fast_fn_executes_recursive_pure_i64_fib() {
        let mut fns = parse_fns(
            "fn fib(n: i64) -> i64:\n    if n <= 1:\n        return n\n    return fib(n - 1) + fib(n - 2)\n",
        );
        let func = Arc::clone(fns.get("fib").unwrap());
        assert!(get_or_compile(&func).is_some_and(|c| c.is_pure_i64));
        let mut env = Env::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let out = try_exec_fast_fn(&func, &[int_arg(20)], &mut env, &mut fns, &mut classes, &enums, &impl_methods)
            .expect("fast_fn fib(20)");
        match out {
            FastCallOutcome::Executed(Value::Int(v)) => assert_eq!(v, 6765),
            _ => panic!("expected Executed(Value::Int(6765))"),
        }
    }

    #[test]
    fn fast_fn_reports_modulo_by_zero() {
        let mut fns = parse_fns("fn rem(a: i64, b: i64) -> i64:\n    return a % b\n");
        let func = Arc::clone(fns.get("rem").unwrap());
        let mut env = Env::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let err = try_exec_fast_fn(
            &func,
            &[int_arg(10), int_arg(0)],
            &mut env,
            &mut fns,
            &mut classes,
            &enums,
            &impl_methods,
        )
        .err()
        .expect("modulo by zero must fail");
        assert!(err.to_string().contains("modulo by zero"));
    }

    #[test]
    fn fast_fn_declines_when_callee_shadowed_in_env() {
        let mut fns = parse_fns(
            "fn helper(x: i64) -> i64:\n    return x + 1\nfn outer(x: i64) -> i64:\n    return helper(x)\n",
        );
        let func = Arc::clone(fns.get("outer").unwrap());
        let mut env = Env::new();
        env.insert("helper".into(), Value::Int(123));
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        let out = try_exec_fast_fn(&func, &[int_arg(5)], &mut env, &mut fns, &mut classes, &enums, &impl_methods)
            .expect("shadow check");
        assert!(matches!(out, FastCallOutcome::Declined));
    }

    /// Run `name` through the fast VM, requiring that it was compiled (not declined).
    fn run_fast(src: &str, name: &str, args: &[Argument]) -> Value {
        let mut fns = parse_fns(src);
        let func = Arc::clone(fns.get(name).unwrap());
        assert!(get_or_compile(&func).is_some(), "`{name}` must be fast-path eligible");
        let mut env = Env::new();
        let mut classes = HashMap::new();
        let enums = HashMap::new();
        let impl_methods = HashMap::new();
        match try_exec_fast_fn(&func, args, &mut env, &mut fns, &mut classes, &enums, &impl_methods)
            .expect("fast_fn call")
        {
            FastCallOutcome::Executed(v) => v,
            FastCallOutcome::Declined => panic!("`{name}` declined"),
        }
    }

    // Bug interp_fast_fn_untyped_return_nil_2026-12-09: an undeclared return
    // type was classified as unit, so these all came back as nil.
    #[test]
    fn fast_fn_undeclared_return_keeps_tail_int() {
        let v = run_fast("fn untr(a: i64, b):\n    a + b\n", "untr", &[int_arg(3), int_arg(4)]);
        assert!(matches!(v, Value::Int(7)), "got {v:?}");
        let v = run_fast("fn ident(k):\n    k\n", "ident", &[int_arg(2)]);
        assert!(matches!(v, Value::Int(2)), "got {v:?}");
    }

    #[test]
    fn fast_fn_undeclared_return_keeps_explicit_return_and_bool() {
        let v = run_fast("fn ret_int(a: i64):\n    return a * 2\n", "ret_int", &[int_arg(21)]);
        assert!(matches!(v, Value::Int(42)), "got {v:?}");
        let v = run_fast("fn tail_bool(a: i64):\n    a > 3\n", "tail_bool", &[int_arg(5)]);
        assert!(matches!(v, Value::Bool(true)), "got {v:?}");
        let v = run_fast("fn tail_bool(a: i64):\n    a > 3\n", "tail_bool", &[int_arg(1)]);
        assert!(matches!(v, Value::Bool(false)), "got {v:?}");
    }

    #[test]
    fn fast_fn_typed_caller_sees_undeclared_callee_value() {
        let v = run_fast(
            "fn ident(k):\n    k\nfn typed_caller(x: i64) -> i64:\n    return ident(x) + 1\n",
            "typed_caller",
            &[int_arg(41)],
        );
        assert!(matches!(v, Value::Int(42)), "got {v:?}");
    }

    #[test]
    fn fast_fn_undeclared_return_without_value_yields_unit() {
        let v = run_fast("fn proc_only(a: i64):\n    var t = a\n    t = t + 1\n", "proc_only", &[int_arg(3)]);
        assert!(matches!(v, Value::Nil), "got {v:?}");
        let v = run_fast(
            "fn bare_return(a: i64):\n    if a > 0:\n        return\n    var t = a\n    t = t + 1\n",
            "bare_return",
            &[int_arg(3)],
        );
        assert!(matches!(v, Value::Nil), "got {v:?}");
    }

    #[test]
    fn fast_fn_declared_unit_still_drops_tail_value() {
        let v = run_fast("fn u(a: i64) -> ():\n    a + 1\n", "u", &[int_arg(3)]);
        assert!(matches!(v, Value::Nil), "got {v:?}");
    }

    #[test]
    fn fast_fn_declines_for_immutable_slot_assignment() {
        let fns = parse_fns("fn bad(x: i64) -> i64:\n    x = x + 1\n    return x\n");
        let func = fns.get("bad").unwrap();
        assert!(compile_function(func).is_none());
    }
}
