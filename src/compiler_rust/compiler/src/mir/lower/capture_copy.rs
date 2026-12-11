//! Todo 1139: closures capture enclosing locals BY VALUE.
//!
//! The JIT seats each capture word verbatim (`rt_closure_set_capture`), so a
//! captured array shared its heap buffer with the parent binding: a `push` in
//! the lambda body showed up in the parent, and a parent `a[0] = 9` after the
//! closure was built showed up in the closure (design doc
//! `seed_jit_array_reclamation.md` alias row A7). The interpreter snapshots
//! the value at capture.
//!
//! The interpreter snapshots the value when the closure is built AND each
//! call starts from that snapshot (a `push` in the body is dropped when the
//! call returns: `\: a.push(2).len()` answers 2 on every call). So the JIT
//! copies in two places, each only where sharing is observable:
//!
//! - at CALL entry, when the lambda body itself may change the captured
//!   array: the body works on a private copy of its capture slot;
//! - at CREATION, when the enclosing function may change the array after the
//!   closure exists (a later statement, or any statement of a loop that
//!   builds the closure): the capture slot holds a snapshot.
//!
//! A mention is unsafe unless allowlisted (never the reverse): a read-only
//! builtin method receiver, an index read base, a `for` iterable, a binary
//! operand, a plain rebinding target, an argument of a function that only
//! reads that parameter, a declaration, a capture or lambda parameter slot.
//! Neither copy is ever freed (the JIT lane has no release for it), which is
//! why read-only captures keep sharing the buffer.

use std::collections::{HashMap, HashSet};

use super::array_move::{child_stmt_lists, collect_local_uses_stmt, expr_children, stmt_direct_exprs, ReadsParamOnly};
use crate::hir::{HirExpr, HirExprKind, HirFunction, HirStmt};

/// Builtin array methods that read their receiver and neither change nor keep
/// it (`READ_ONLY_ARRAY_METHODS` in array_move.rs plus the element-wise
/// readers that build a new result).
const READ_ONLY_METHODS: &[&str] = &[
    "len", "size", "is_empty", "contains", "first", "last", "index_of", "get", "map", "filter", "reduce", "join",
    "sum", "any", "all", "count",
];

/// Builtins that print or measure an argument without keeping it.
const READ_ONLY_CALLS: &[&str] = &["print", "println", "eprint", "eprintln", "len", "str"];

/// Where creation-time snapshots are owed in one function.
#[derive(Default)]
pub(super) struct CapturePlan {
    /// Per local: the largest statement number of an unsafe mention outside
    /// every lambda body.
    last_parent_mention: HashMap<usize, u32>,
    /// Per lambda at depth 0 (keyed by its body's address): mentions at or
    /// after this statement number run while the closure may exist.
    lambda_threshold: HashMap<usize, u32>,
    /// Every local with an unsafe mention anywhere (lambda bodies included):
    /// the answer for a lambda the plan has no position for.
    any_unsafe: HashSet<usize>,
}

impl CapturePlan {
    pub(super) fn new(func: &HirFunction, ro: ReadsParamOnly<'_>) -> Self {
        let mut w = Walk::new(ro);
        w.only_called = only_called_locals(&func.body);
        w.stmts(&func.body);
        CapturePlan {
            last_parent_mention: w.parent_mentions,
            lambda_threshold: w.lambda_threshold,
            any_unsafe: w.bad,
        }
    }

    /// The closure built from `body` must snapshot its capture of `local`.
    pub(super) fn copy_at_creation(&self, body: &HirExpr, local: usize) -> bool {
        match self.lambda_threshold.get(&(body as *const HirExpr as usize)) {
            Some(&t) => self.last_parent_mention.get(&local).is_some_and(|&m| m >= t),
            None => self.any_unsafe.contains(&local),
        }
    }
}

/// Locals with an unsafe mention inside `body` (nested lambdas included):
/// a lambda whose body may change its capture of one copies it per call.
pub(super) fn body_unsafe_locals(body: &HirExpr, ro: ReadsParamOnly<'_>) -> HashSet<usize> {
    let mut w = Walk::new(ro);
    w.lambda_depth = 1;
    w.expr(body);
    w.bad
}

/// Locals whose every mention in `body` is a `Let` declaration or the callee
/// of a call (`f(..)`): never stored, passed, captured or returned.
fn only_called_locals(body: &[HirStmt]) -> HashSet<usize> {
    fn stmt(s: &HirStmt, ok: &mut HashMap<usize, usize>) {
        if let HirStmt::Let { local_index, .. } = s {
            *ok.entry(*local_index).or_insert(0) += 1;
        }
        if let HirStmt::While { body, .. } | HirStmt::For { body, .. } = s {
            for b in body {
                stmt(b, ok);
            }
        }
        for e in stmt_direct_exprs(s) {
            expr(e, ok);
        }
        if !matches!(s, HirStmt::While { .. } | HirStmt::For { .. }) {
            for list in child_stmt_lists(s) {
                for b in list {
                    stmt(b, ok);
                }
            }
        }
    }
    fn expr(e: &HirExpr, ok: &mut HashMap<usize, usize>) {
        match &e.kind {
            HirExprKind::Call { func, .. } if matches!(func.kind, HirExprKind::Local(_)) => {
                if let HirExprKind::Local(idx) = &func.kind {
                    *ok.entry(*idx).or_insert(0) += 1;
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                for s in stmts {
                    stmt(s, ok);
                }
                return;
            }
            HirExprKind::Lambda { body, .. } => {
                expr(body, ok);
                return;
            }
            HirExprKind::LetIn { value, body, .. } => {
                expr(value, ok);
                expr(body, ok);
                return;
            }
            _ => {}
        }
        let mut children = Vec::new();
        expr_children(e, &mut children);
        for c in children {
            expr(c, ok);
        }
    }
    let mut ok = HashMap::new();
    for s in body {
        stmt(s, &mut ok);
    }
    let mut all = Vec::new();
    for s in body {
        collect_local_uses_stmt(s, &mut all);
    }
    let mut total: HashMap<usize, usize> = HashMap::new();
    for l in all {
        *total.entry(l).or_insert(0) += 1;
    }
    ok.into_iter()
        .filter(|(l, n)| total.get(l) == Some(n))
        .map(|(l, _)| l)
        .collect()
}

struct Walk<'r> {
    ro: ReadsParamOnly<'r>,
    bad: HashSet<usize>,
    parent_mentions: HashMap<usize, u32>,
    lambda_threshold: HashMap<usize, u32>,
    /// Statement number of the statement being walked (pre-order).
    seq: u32,
    /// Statement number of the outermost enclosing loop at depth 0.
    loop_start: Option<u32>,
    lambda_depth: u32,
    /// Locals whose every mention is a declaration or the callee of a call.
    only_called: HashSet<usize>,
    /// The lambda about to be walked is bound by a `Let` of an only-called local.
    iteration_scoped: bool,
}

impl<'r> Walk<'r> {
    fn new(ro: ReadsParamOnly<'r>) -> Self {
        Walk {
            ro,
            bad: HashSet::new(),
            parent_mentions: HashMap::new(),
            lambda_threshold: HashMap::new(),
            seq: 0,
            loop_start: None,
            lambda_depth: 0,
            only_called: HashSet::new(),
            iteration_scoped: false,
        }
    }

    fn unsafe_mention(&mut self, idx: usize) {
        self.bad.insert(idx);
        if self.lambda_depth == 0 {
            let m = self.parent_mentions.entry(idx).or_insert(0);
            *m = (*m).max(self.seq);
        }
    }

    /// Walk a loop body (and condition) with the loop's start recorded.
    fn in_loop(&mut self, f: impl FnOnce(&mut Self)) {
        let outer = self.loop_start;
        if outer.is_none() && self.lambda_depth == 0 {
            self.loop_start = Some(self.seq);
        }
        f(self);
        self.loop_start = outer;
    }
    fn stmts(&mut self, stmts: &[HirStmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, stmt: &HirStmt) {
        self.seq += 1;
        match stmt {
            // A declaration slot is not a use of the old buffer.
            HirStmt::Let { local_index, value, .. } => {
                if let Some(v) = value {
                    // `val f = \..` whose `f` is only ever called cannot
                    // outlive the statement list that declares it, so in a
                    // loop body it dies with the iteration: only mentions
                    // after its creation can reach it.
                    self.iteration_scoped =
                        matches!(v.kind, HirExprKind::Lambda { .. }) && self.only_called.contains(local_index);
                    self.expr(v);
                    self.iteration_scoped = false;
                }
            }
            HirStmt::Assign { target, value } => {
                // Rebinding the local leaves the captured buffer alone; any
                // other target shape (index, field) writes into a buffer.
                if !matches!(target.kind, HirExprKind::Local(_)) {
                    self.mark_all(target);
                }
                self.expr(value);
            }
            HirStmt::While {
                condition,
                invariants,
                body,
                ..
            } => self.in_loop(|w| {
                w.expr(condition);
                for c in invariants {
                    w.expr(&c.condition);
                }
                w.stmts(body);
            }),
            HirStmt::For {
                iterable,
                invariants,
                body,
                ..
            } => {
                if !matches!(iterable.kind, HirExprKind::Local(_)) {
                    self.expr(iterable);
                }
                self.in_loop(|w| {
                    for c in invariants {
                        w.expr(&c.condition);
                    }
                    w.stmts(body);
                });
            }
            HirStmt::Loop { body, .. } => self.in_loop(|w| w.stmts(body)),
            _ => {
                for e in stmt_direct_exprs(stmt) {
                    self.expr(e);
                }
                for list in child_stmt_lists(stmt) {
                    self.stmts(list);
                }
            }
        }
    }

    /// Every local mentioned anywhere in `e` is unsafe.
    fn mark_all(&mut self, e: &HirExpr) {
        if let HirExprKind::Local(idx) = &e.kind {
            self.unsafe_mention(*idx);
        }
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                for s in stmts {
                    for d in stmt_direct_exprs(s) {
                        self.mark_all(d);
                    }
                }
            }
            _ => {
                let mut children = Vec::new();
                expr_children(e, &mut children);
                for c in children {
                    self.mark_all(c);
                }
            }
        }
    }

    /// Visit `e` where a bare `Local` operand is a read that cannot change
    /// or keep the buffer.
    fn operand(&mut self, e: &HirExpr) {
        if !matches!(e.kind, HirExprKind::Local(_)) {
            self.expr(e);
        }
    }

    fn expr(&mut self, e: &HirExpr) {
        match &e.kind {
            // A bare mention may alias (a `val b = a`, a struct field, an
            // element of a literal, a return value).
            HirExprKind::Local(idx) => self.unsafe_mention(*idx),
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if READ_ONLY_METHODS.contains(&method.as_str()) {
                    self.operand(receiver);
                } else {
                    // `a[0].push(9)` changes `a`'s element through an index
                    // read, so every local under a changing receiver counts.
                    self.mark_all(receiver);
                }
                for a in args {
                    self.expr(a);
                }
            }
            HirExprKind::Index { receiver, index } => {
                self.operand(receiver);
                self.expr(index);
            }
            HirExprKind::Binary { left, right, .. } => {
                self.operand(left);
                self.operand(right);
            }
            HirExprKind::Call { func, args } => match &func.kind {
                HirExprKind::Global(name) => {
                    let n = args.len();
                    for (pos, a) in args.iter().enumerate() {
                        if READ_ONLY_CALLS.contains(&name.as_str()) || (self.ro)(name, pos, n) {
                            self.operand(a);
                        } else {
                            self.expr(a);
                        }
                    }
                }
                _ => {
                    self.expr(func);
                    for a in args {
                        self.expr(a);
                    }
                }
            },
            // The capture list and parameter slots are not uses of a buffer;
            // the body's mentions are classified like the parent's.
            HirExprKind::Lambda { body, .. } => {
                if self.lambda_depth == 0 {
                    let threshold = if std::mem::take(&mut self.iteration_scoped) {
                        self.seq
                    } else {
                        self.loop_start.unwrap_or(self.seq)
                    };
                    self.lambda_threshold
                        .insert(&**body as *const HirExpr as usize, threshold);
                }
                self.lambda_depth += 1;
                self.expr(body);
                self.lambda_depth -= 1;
            }
            HirExprKind::LetIn { value, body, .. } => {
                self.expr(value);
                self.expr(body);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => self.stmts(stmts),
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
