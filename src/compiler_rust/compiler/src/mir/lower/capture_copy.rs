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
//! A WRITE is the receiver of a builtin array method that changes it in
//! place (`WRITING_METHODS`, rooted anywhere under the receiver, so
//! `a[0].push(9)` counts) or an assignment target rooted at the local
//! (`a[i] = v`). Every other mention keeps sharing the buffer, exactly as
//! before: reads stay allocation-free. Handing the captured array to user
//! code that changes it (a function or method that pushes onto its
//! parameter) is not seen and still aliases -- an open remainder of todo
//! 1139, chosen over copying (and never freeing) on every opaque call.
//! Neither copy is ever freed (an open remainder of todo 1139), which is why
//! the windows are kept tight: an only-called `val f = \..` sees writes only
//! from its creation to its last call (to its enclosing loop's end when that
//! call sits in a loop entered after the creation).

use std::collections::{HashMap, HashSet};

use super::array_move::{child_stmt_lists, collect_local_uses_stmt, expr_children, stmt_direct_exprs};
use crate::hir::{HirExpr, HirExprKind, HirFunction, HirStmt};

/// Builtin array methods that change their receiver in place (the parser's
/// W-CAPTURE-MUTATION set plus the in-place array methods of array_move.rs).
const WRITING_METHODS: &[&str] = &[
    "push",
    "insert",
    "remove",
    "pop",
    "clear",
    "set",
    "sort",
    "extend",
    "append",
    "reverse",
    "fill",
    "swap",
    "truncate",
    "write_span",
];

/// Where creation-time snapshots are owed in one function.
#[derive(Default)]
pub(super) struct CapturePlan {
    /// Per local: the statement numbers of its writes outside every lambda
    /// body.
    parent_writes: HashMap<usize, Vec<u32>>,
    /// Per lambda at depth 0 (keyed by its body's address): the statement
    /// numbers `[lo, hi]` (`hi` open when `None`) whose writes the closure
    /// can observe.
    lambda_window: HashMap<usize, (u32, Option<u32>)>,
    /// Every local with an unsafe mention anywhere (lambda bodies included):
    /// the answer for a lambda the plan has no position for.
    any_unsafe: HashSet<usize>,
}

impl CapturePlan {
    pub(super) fn new(func: &HirFunction) -> Self {
        let mut w = Walk::new();
        w.only_called = only_called_locals(&func.body);
        w.stmts(&func.body);
        // An only-called closure is observable from its creation to its last
        // call; a call inside a loop entered after the creation observes
        // everything up to that loop's end (the next iteration's call).
        let mut lambda_window = w.lambda_window;
        for (local, (body, lo)) in &w.scoped {
            let hi = w
                .scoped_calls
                .iter()
                .filter(|(f, ..)| f == local)
                .map(|(_, call, outer_loop)| outer_loop.and_then(|l| w.loop_end.get(&l).copied()).unwrap_or(*call))
                .max()
                .unwrap_or(*lo);
            lambda_window.insert(*body, (*lo, Some(hi)));
        }
        CapturePlan {
            parent_writes: w.parent_writes,
            lambda_window,
            any_unsafe: w.bad,
        }
    }

    /// The closure built from `body` must snapshot its capture of `local`.
    pub(super) fn copy_at_creation(&self, body: &HirExpr, local: usize) -> bool {
        match self.lambda_window.get(&(body as *const HirExpr as usize)) {
            Some(&(lo, hi)) => self
                .parent_writes
                .get(&local)
                .is_some_and(|ws| ws.iter().any(|&m| m >= lo && hi.is_none_or(|h| m <= h))),
            None => self.any_unsafe.contains(&local),
        }
    }
}

/// Locals with an unsafe mention inside `body` (nested lambdas included):
/// a lambda whose body may change its capture of one copies it per call.
pub(super) fn body_unsafe_locals(body: &HirExpr) -> HashSet<usize> {
    let mut w = Walk::new();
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

struct Walk {
    bad: HashSet<usize>,
    parent_writes: HashMap<usize, Vec<u32>>,
    lambda_window: HashMap<usize, (u32, Option<u32>)>,
    /// Statement number of the statement being walked (pre-order).
    seq: u32,
    /// Statement number of the outermost enclosing loop at depth 0.
    loop_start: Option<u32>,
    lambda_depth: u32,
    /// Locals whose every mention is a declaration or the callee of a call.
    only_called: HashSet<usize>,
    /// The lambda about to be walked is bound by a `Let` of this
    /// only-called local.
    scoped_let: Option<usize>,
    /// Only-called closure locals at depth 0: (lambda body address, creation
    /// statement number).
    scoped: HashMap<usize, (usize, u32)>,
    /// Calls of those: (local, statement number, start of the outermost loop
    /// entered after the closure's creation that encloses the call).
    scoped_calls: Vec<(usize, u32, Option<u32>)>,
    /// Starts of the loops enclosing the current statement at depth 0.
    loop_stack: Vec<u32>,
    /// Loop start statement number -> last statement number of its body.
    loop_end: HashMap<u32, u32>,
}

impl Walk {
    fn new() -> Self {
        Walk {
            bad: HashSet::new(),
            parent_writes: HashMap::new(),
            lambda_window: HashMap::new(),
            seq: 0,
            loop_start: None,
            lambda_depth: 0,
            only_called: HashSet::new(),
            scoped_let: None,
            scoped: HashMap::new(),
            scoped_calls: Vec::new(),
            loop_stack: Vec::new(),
            loop_end: HashMap::new(),
        }
    }

    fn unsafe_mention(&mut self, idx: usize) {
        self.bad.insert(idx);
        if self.lambda_depth == 0 {
            self.parent_writes.entry(idx).or_default().push(self.seq);
        }
    }

    /// Walk a loop body (and condition) with the loop's start recorded.
    fn in_loop(&mut self, f: impl FnOnce(&mut Self)) {
        let outer = self.loop_start;
        let start = self.seq;
        let tracked = self.lambda_depth == 0;
        if tracked {
            if outer.is_none() {
                self.loop_start = Some(start);
            }
            self.loop_stack.push(start);
        }
        f(self);
        if tracked {
            self.loop_stack.pop();
            self.loop_end.insert(start, self.seq);
        }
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
                    // outlive the statement list that declares it: only
                    // writes from its creation to its last call reach it.
                    self.scoped_let = (matches!(v.kind, HirExprKind::Lambda { .. })
                        && self.only_called.contains(local_index))
                    .then_some(*local_index);
                    self.expr(v);
                    self.scoped_let = None;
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
                self.expr(iterable);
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

    fn expr(&mut self, e: &HirExpr) {
        if let HirExprKind::Call { func, .. } = &e.kind {
            if let HirExprKind::Local(f) = &func.kind {
                if let Some(&(_, created)) = self.scoped.get(f).filter(|_| self.lambda_depth == 0) {
                    let outer_loop = self.loop_stack.iter().copied().find(|&l| l > created);
                    self.scoped_calls.push((*f, self.seq, outer_loop));
                }
            }
        }
        match &e.kind {
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if WRITING_METHODS.contains(&method.as_str()) {
                    // `a[0].push(9)` changes `a`'s element through an index
                    // read, so every local under a written receiver counts.
                    self.mark_all(receiver);
                } else {
                    self.expr(receiver);
                }
                for a in args {
                    self.expr(a);
                }
            }
            // The capture list and parameter slots are not uses of a buffer;
            // the body's mentions are classified like the parent's.
            HirExprKind::Lambda { body, .. } => {
                if self.lambda_depth == 0 {
                    let key = &**body as *const HirExpr as usize;
                    match self.scoped_let.take() {
                        Some(local) => {
                            self.scoped.insert(local, (key, self.seq));
                        }
                        None => {
                            let lo = self.loop_start.unwrap_or(self.seq);
                            self.lambda_window.insert(key, (lo, None));
                        }
                    }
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
