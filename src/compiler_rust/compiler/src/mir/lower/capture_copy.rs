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
//! (`a[i] = v`). A direct indexed leaf writer in the parent also counts
//! for a scoped indexed reader. Other calls into user code that changes
//! the array still alias (todo 1139). Reads stay allocation-free.
//! The windows are kept tight: an only-called `val f = \..` sees writes only
//! from its creation to its last call (to its enclosing loop's end when that
//! call sits in a loop entered after the creation).
//!
//! Both copies are released where that is provably safe, and only when no
//! transient scope or session owned the copy at its allocation
//! (`rt_allocation_owner_identity_v1() == 0`; such an owner frees it at its
//! own end):
//!
//! - the call-entry copy on every exit of the body, unless the body hands it
//!   out (`copy_stays_private`);
//! - the creation snapshot of an only-called closure (`CapturePlan::scoped`)
//!   whose body does not hand the capture out (`copy_stays_private`)
//!   at fallthrough and on the early exit edges that leave its declaring
//!   statement list. An escaping closure still retains its snapshot.
//!
//! Copies are shallow: `a[0].push(9)` on `[[i64]]` copies the outer array
//! and still reaches the shared inner one (open remainder of todo 1139).

use std::collections::{HashMap, HashSet};

use super::array_move::{child_stmt_lists, collect_local_mentions_stmt, expr_children, stmt_direct_exprs};
use crate::hir::{HirExpr, HirExprKind, HirFunction, HirStmt, TypeRegistry};

type WriterContext<'a> = (&'a super::array_move::BorrowSummary, &'a TypeRegistry);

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
    indexed_writes: HashMap<usize, Vec<u32>>,
    /// Per lambda at depth 0 (keyed by its body's address): the statement
    /// numbers `[lo, hi]` (`hi` open when `None`) whose writes the closure
    /// can observe.
    lambda_window: HashMap<usize, (u32, Option<u32>)>,
    /// Every local with an unsafe mention anywhere (lambda bodies included):
    /// the answer for a lambda the plan has no position for.
    any_unsafe: HashSet<usize>,
    /// Locals bound by `val f = \..` whose every mention is that `Let` or a
    /// call `f(..)` (capture lists do not count). A lambda whose body never
    /// names `f` cannot reach it, so it need not seat it.
    scoped_closures: HashSet<usize>,
    /// Statement address to lambda bodies whose owning declaration the exit leaves.
    pub(super) exit_bodies: HashMap<usize, Vec<usize>>,
    /// Closure bodies with bounded nested or deferred calls. Their handles
    /// can cross MIR blocks, and are released on exits from the declaring list.
    pub(super) scoped_handle_releases: HashSet<usize>,
}

impl CapturePlan {
    pub(super) fn new(func: &HirFunction, summary: Option<WriterContext<'_>>) -> Self {
        let mut w = Walk::new(summary);
        w.only_called = only_called_locals(&func.body);
        w.stmts(&func.body);
        // An only-called closure is observable from its creation to its last
        // call; a call inside a loop entered after the creation observes
        // everything up to that loop's end (the next iteration's call).
        let mut lambda_window = w.lambda_window;
        let mut scoped_handle_releases = HashSet::new();
        for (local, (body, lo)) in &w.scoped {
            // A direct call through a second, only-called local is bounded
            // by the caller's list too: that caller must be declared where
            // this local is visible. Account for writes throughout its life.
            // An escaping or indirectly nested caller has no such bound.
            if let Some(callers) = w.nested_callers.get(local) {
                let bounded = callers.iter().all(|caller| {
                    caller.is_some_and(|idx| w.scoped.contains_key(&idx) && !w.nested_callers.contains_key(&idx))
                });
                if bounded {
                    scoped_handle_releases.insert(*body);
                }
                lambda_window.insert(*body, (*lo, bounded.then_some(u32::MAX)));
                continue;
            }
            if w.deferred_callees.contains(local) {
                scoped_handle_releases.insert(*body);
            }
            let hi = w
                .scoped_calls
                .iter()
                .filter(|(f, ..)| f == local)
                .map(|(_, call, outer_loop)| outer_loop.and_then(|l| w.loop_end.get(&l).copied()).unwrap_or(*call))
                .max()
                .unwrap_or(*lo);
            lambda_window.insert(*body, (*lo, Some(hi)));
        }
        let scoped_closures: HashSet<_> = w.scoped.keys().copied().collect();
        let (mut exit_bodies, _) =
            super::array_move::exit_release_sites(&func.body, &scoped_closures, &scoped_closures, &HashMap::new());
        for locals in exit_bodies.values_mut() {
            for local in locals {
                *local = w.scoped[local].0;
            }
        }
        CapturePlan {
            scoped_closures,
            exit_bodies,
            scoped_handle_releases,
            parent_writes: w.parent_writes,
            indexed_writes: w.indexed_writes,
            lambda_window,
            any_unsafe: w.bad,
        }
    }

    /// `local` is an only-called closure local (`scoped_closures`).
    pub(super) fn is_scoped_closure(&self, local: usize) -> bool {
        self.scoped_closures.contains(&local)
    }

    /// The closure built from `body` is an only-called `val f = \..` whose
    /// calls cannot outlive the statement list declaring `f`.
    pub(super) fn scoped(&self, body: &HirExpr) -> bool {
        matches!(self.lambda_window.get(&(body as *const HirExpr as usize)), Some((_, Some(_))))
    }

    /// Only top-level lambdas have windows keyed to the current function's locals.
    /// An escaping closure can observe a caller mutation beyond any recorded write.
    pub(super) fn snapshot_length(&self, body: &HirExpr, local: usize) -> bool {
        match self.lambda_window.get(&(body as *const HirExpr as usize)) {
            Some((_, None)) => true,
            Some((_, Some(_))) => self.copy_at_creation(body, local),
            None => false,
        }
    }

    /// The closure built from `body` must snapshot its capture of `local`.
    pub(super) fn copy_at_creation(&self, body: &HirExpr, local: usize) -> bool {
        match self.lambda_window.get(&(body as *const HirExpr as usize)) {
            Some(&(lo, hi)) => {
                let in_window = |ws: &Vec<u32>| ws.iter().any(|&m| m >= lo && hi.is_none_or(|h| m <= h));
                self.parent_writes.get(&local).is_some_and(in_window)
                    || (hi.is_some()
                        && self.indexed_writes.get(&local).is_some_and(in_window)
                        && matches!(&body.kind, HirExprKind::Index { receiver, index }
                            if matches!(receiver.kind, HirExprKind::Local(i) if i == local)
                            && matches!(index.kind, HirExprKind::Integer(_))))
            }
            None => self.any_unsafe.contains(&local),
        }
    }
}

/// Locals with an unsafe mention inside `body` (nested lambdas included):
/// a lambda whose body may change its capture of one copies it per call.
pub(super) fn body_unsafe_locals(body: &HirExpr) -> HashSet<usize> {
    let mut w = Walk::new(None);
    w.lambda_depth = 1;
    w.expr(body);
    w.bad
}

/// Builtin array methods whose result is never the receiver's buffer.
const SCALAR_METHODS: &[&str] = &[
    "len", "get", "contains", "is_empty", "first", "last", "index_of", "sum", "count", "join", "min", "max", "pop",
    "remove",
];

/// No value of `body` (a lambda body) can hold local `p`'s buffer after the
/// body returns: every mention of `p` is the receiver of an index read or of
/// a builtin array method (`WRITING_METHODS` ones chain: `p.push(1)` IS `p`'s
/// buffer, so it must itself sit in such a place), or an index-assignment
/// target. `p` is never rebound, returned, stored, passed or captured.
pub(super) fn copy_stays_private(body: &HirExpr, p: usize) -> bool {
    !escapes(body, p)
}

/// `e` evaluates to `p`'s buffer.
fn is_buffer(e: &HirExpr, p: usize) -> bool {
    match &e.kind {
        HirExprKind::Local(idx) => *idx == p,
        HirExprKind::MethodCall { receiver, method, .. } => {
            !SCALAR_METHODS.contains(&method.as_str()) && is_buffer(receiver, p)
        }
        _ => false,
    }
}

/// `e`'s value may carry `p`'s buffer out (or `e` rebinds `p`).
fn escapes(e: &HirExpr, p: usize) -> bool {
    if is_buffer(e, p) {
        return true;
    }
    match &e.kind {
        HirExprKind::Lambda { captures, .. } => captures.contains(&p),
        HirExprKind::FutureCreate { body } | HirExprKind::GeneratorCreate { body } => {
            let mut uses = Vec::new();
            super::array_move::collect_local_uses_expr(body, &mut uses);
            uses.contains(&p)
        }
        HirExprKind::Index { receiver, index } => {
            (!is_buffer(receiver, p) && escapes(receiver, p)) || escapes(index, p)
        }
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            let known = SCALAR_METHODS.contains(&method.as_str()) || WRITING_METHODS.contains(&method.as_str());
            (if is_buffer(receiver, p) { !known } else { escapes(receiver, p) }) || args.iter().any(|a| escapes(a, p))
        }
        HirExprKind::LetIn { local_idx, value, body } => *local_idx == p || escapes(value, p) || escapes(body, p),
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts_escape(stmts, p, true),
        _ => {
            let mut children = Vec::new();
            expr_children(e, &mut children);
            children.into_iter().any(|c| escapes(c, p))
        }
    }
}

/// A statement list; its last statement is its value when `tail_is_value`.
fn stmts_escape(stmts: &[HirStmt], p: usize, tail_is_value: bool) -> bool {
    stmts.iter().enumerate().any(|(i, s)| match s {
        // A discarded `p.push(1)` hands nothing out.
        HirStmt::Expr(e) if !(tail_is_value && i + 1 == stmts.len()) && is_buffer(e, p) => discarded_escapes(e, p),
        _ => stmt_escapes(s, p),
    })
}

/// `e` is `p`'s buffer and its value is dropped: only its arguments, or a
/// method outside `WRITING_METHODS` (that may keep it), can hand it out.
fn discarded_escapes(e: &HirExpr, p: usize) -> bool {
    match &e.kind {
        HirExprKind::MethodCall {
            receiver, method, args, ..
        } => {
            !WRITING_METHODS.contains(&method.as_str())
                || discarded_escapes(receiver, p)
                || args.iter().any(|a| escapes(a, p))
        }
        _ => false,
    }
}

fn stmt_escapes(s: &HirStmt, p: usize) -> bool {
    match s {
        HirStmt::Let { local_index, value, .. } => *local_index == p || value.as_ref().is_some_and(|v| escapes(v, p)),
        HirStmt::Assign { target, value } => {
            let target_escapes = match &target.kind {
                HirExprKind::Index { receiver, index } if is_buffer(receiver, p) => escapes(index, p),
                _ => escapes(target, p),
            };
            target_escapes || escapes(value, p)
        }
        HirStmt::For { iterable, pattern_local, body, .. } => {
            // Iterating the capture reads its elements and never hands the
            // array itself to the pattern. Other iterable expressions can
            // pass the buffer to arbitrary code during evaluation.
            *pattern_local == Some(p)
                || (!matches!(iterable.kind, HirExprKind::Local(idx) if idx == p) && escapes(iterable, p))
                || stmts_escape(body, p, false)
        }
        _ => {
            // Loop bodies drop their values; any other list may be one.
            let loop_body = matches!(s, HirStmt::While { .. } | HirStmt::Loop { .. });
            stmt_direct_exprs(s).into_iter().any(|e| escapes(e, p))
                || child_stmt_lists(s).into_iter().any(|l| stmts_escape(l, p, !loop_body))
        }
    }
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
        collect_local_mentions_stmt(s, &mut all);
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

struct Walk<'a> {
    summary: Option<WriterContext<'a>>,
    bad: HashSet<usize>,
    parent_writes: HashMap<usize, Vec<u32>>,
    indexed_writes: HashMap<usize, Vec<u32>>,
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
    /// Direct calls visited while walking registered defer bodies.
    in_defer: bool,
    deferred_callees: HashSet<usize>,
    /// Starts of the loops enclosing the current statement at depth 0.
    loop_stack: Vec<u32>,
    /// Loop start statement number -> last statement number of its body.
    loop_end: HashMap<u32, u32>,
    /// Only-called outer lambda currently being walked, if there is one.
    outer_caller: Option<usize>,
    /// Enclosing callers for each local callee. None means a caller can escape.
    nested_callers: HashMap<usize, HashSet<Option<usize>>>,
}

impl<'a> Walk<'a> {
    fn new(summary: Option<WriterContext<'a>>) -> Self {
        Walk {
            summary,
            indexed_writes: HashMap::new(),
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
            in_defer: false,
            deferred_callees: HashSet::new(),
            loop_stack: Vec::new(),
            loop_end: HashMap::new(),
            outer_caller: None,
            nested_callers: HashMap::new(),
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
        // Defer registers a body now and executes it at lexical scope exit.
        let mut deferred = Vec::new();
        for stmt in stmts {
            if let HirStmt::Defer { body } = stmt {
                deferred.push(body);
            } else {
                self.stmt(stmt);
            }
        }
        let enclosing_defer = self.in_defer;
        for body in deferred.into_iter().rev() {
            self.in_defer = true;
            self.stmts(body);
        }
        self.in_defer = enclosing_defer;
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
                    // Index and receiver expressions also evaluate calls.
                    self.expr(target);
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
        if let HirExprKind::Call { func, args } = &e.kind {
            // The sole argument is a local load, so no argument effects can
            // reorder this write. Leave nested and opaque calls untouched.
            if let (0, false, Some((summary, registry)), HirExprKind::Global(name), [arg]) =
                (self.lambda_depth, self.in_defer, self.summary, &func.kind, args.as_slice())
            {
                if let HirExprKind::Local(local) = arg.kind {
                    if summary.indexed_leaf_writer(name, arg.ty, registry) {
                        self.indexed_writes.entry(local).or_default().push(self.seq);
                    }
                }
            }
            if let HirExprKind::Local(f) = &func.kind {
                if self.lambda_depth > 0 {
                    let caller = if self.lambda_depth == 1 { self.outer_caller } else { None };
                    self.nested_callers.entry(*f).or_default().insert(caller);
                }
                if let Some(&(_, created)) = self.scoped.get(f).filter(|_| self.lambda_depth == 0) {
                    if self.in_defer {
                        self.deferred_callees.insert(*f);
                    }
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
                }
                self.expr(receiver);
                for a in args {
                    self.expr(a);
                }
            }
            // The capture list and parameter slots are not uses of a buffer;
            // the body's mentions are classified like the parent's.
            HirExprKind::Lambda { body, .. } => {
                if self.lambda_depth == 0 {
                    let key = &**body as *const HirExpr as usize;
                    self.outer_caller = self.scoped_let.take();
                    match self.outer_caller {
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
                if self.lambda_depth == 0 {
                    self.outer_caller = None;
                }
            }
            HirExprKind::GeneratorCreate { body } | HirExprKind::FutureCreate { body } => {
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
