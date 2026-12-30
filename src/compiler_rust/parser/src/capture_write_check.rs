//! Static check: a nested `fn` or lambda must not assign to a local of an
//! enclosing function, lambda or colon-block.
//!
//! Language rule (`.claude/rules/language.md:22`, owner ruling 2026-09-27):
//! nested closures capture by value and are READ-ONLY. Before this check such
//! a write was silently lost: the nested body wrote a copy (or minted a fresh
//! local) and the enclosing binding kept its old value. The ruling makes that
//! a loud compile error. Module-level globals are not captures and stay
//! writable from any nested body.
//!
//! Scope model: one frame per function body, lambda body, colon-block and
//! `DoBlock`. Function and lambda frames (`fn` declarations, `\x:`, `fn():`)
//! are capture BOUNDARIES. Colon-blocks (`describe "x":`, `it "y":`,
//! `after_each:`, marked `MoveMode::ColonBlock`) and bare `DoBlock`s are
//! scopes but NOT boundaries yet: a write from one to an enclosing local is a
//! warning (decision 15, 2026-12-23) until every site has moved to a field of a
//! class object, and then an error like the others. `context obj:` is a
//! statement of its own, not a colon-block, and may write.
//! A local declared inside a colon-block is still a local, so a nested `fn`
//! in an `it` block writing an `it`-block `var` is reported.
//! `if`/`for`/`while`/`match` bodies share
//! their enclosing frame, which can only widen what counts as "local to the
//! current function" and therefore never manufactures an error.
//!
//! The walk covers statements and the expression forms that can carry a
//! nested body (calls, method calls, lambdas, colon-blocks, `if`/`match`
//! expressions, operators, literals). Other expression forms are not
//! descended into, so the check can miss a write but never invents one.

use std::collections::HashSet;

use crate::ast::{
    Argument, AssignOp, Block, Expr, FunctionDef, MatchArm, Module, MoveMode, Node, Parameter, Pattern, PointerKind,
    ReferenceCapability, Type,
};

/// `CaptureWrite::in_fn` of a second assignment to a module-level `val`.
const MODULE_VAL: &str = "<module val>";

/// One rejected write: the captured name and the nested body's name
/// (`"<closure>"` for lambdas and colon-blocks, `MODULE_VAL` for a write to a
/// module-level `val`, which is no capture but never legal either).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureWrite {
    pub name: String,
    pub in_fn: String,
    pub line: usize,
    pub column: usize,
}

impl CaptureWrite {
    /// `message` with the file; a write to a module `val` has the
    /// `file:line:column` form of every other const assignment error.
    pub fn located_message(&self, path: &str) -> String {
        if self.in_fn == MODULE_VAL {
            return format!("{path}:{}:{}: {}", self.line, self.column, self.message());
        }
        format!("in {path}: {}", self.message())
    }

    /// The diagnostic text shared by every engine that reports this error.
    pub fn message(&self) -> String {
        if self.in_fn == MODULE_VAL {
            return format!("cannot assign to const '{}'", self.name);
        }
        let site = if self.in_fn == "<closure>" {
            "a closure".to_string()
        } else if self.in_fn == "<colon block>" {
            "a colon block".to_string()
        } else {
            format!("nested fn `{}`", self.in_fn)
        };
        format!(
            "cannot assign to captured variable `{}` inside {} (line {}): closures capture enclosing locals by value and are read-only; return the new value or write to a field of a class object instead",
            self.name, site, self.line
        )
    }
}

/// Receiver-mutating builtin methods whose effect a by-value capture drops.
const MUTATING_METHODS: &[&str] = &[
    "push", "insert", "remove", "pop", "clear", "set", "sort", "sort_by", "reverse", "extend", "append", "fill",
];

/// One dropped mutation: `name.method(...)` on a captured local, or, with
/// `method` `=`, an assignment in a colon-block to an enclosing local.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureMutation {
    pub name: String,
    pub method: String,
    pub in_fn: String,
    /// Line of the assignment; 0 for a method call.
    pub line: usize,
}

impl CaptureMutation {
    /// Warning text shared with the pure-Simple twin.
    pub fn message(&self) -> String {
        if self.method == "=" {
            return format!(
                "warning[W-CAPTURED-WRITE]: cannot assign to captured variable `{}` inside a colon block (line {}): closures capture enclosing locals by value and are read-only; return the new value or write to a field of a class object instead",
                self.name, self.line
            );
        }
        let site = if self.in_fn == "<closure>" {
            "a closure".to_string()
        } else if self.in_fn == "<colon block>" {
            "a colon block".to_string()
        } else {
            format!("nested fn `{}`", self.in_fn)
        };
        format!(
            "warning[W-CAPTURE-MUTATION]: `{}.{}(...)` mutates captured variable `{}` inside {}: closures capture enclosing locals by value, so the mutation is dropped; return the new value or write to a field of a class object instead",
            self.name, self.method, self.name, site
        )
    }
}

/// `mut r: T`, `r: mut T` or `r: &mut T` of a type whose replacement `r = v` the
/// self-hosted compiler does not hand to the caller. The same types as
/// `MutParamKindV1.Lost` in src/compiler/20.hir/hir_lowering/mut_param_replace_v1.spl:14:
/// a list, a dictionary and a struct arrive. A name that this module does not
/// declare may be a struct and is silent. `r: mut i64` (also floats, bool,
/// char) passes an address and `self` has its own rules.
fn loses_replacement(p: &Parameter, classes_and_enums: &HashSet<String>) -> bool {
    if p.name == "self" {
        return false;
    }
    let (ty, scalar_address) = match &p.ty {
        Some(
            Type::Capability {
                capability: ReferenceCapability::Exclusive,
                inner,
            }
            | Type::Pointer {
                kind: PointerKind::BorrowMut,
                inner,
            },
        ) => (Some(inner.as_ref()), true),
        ty if p.mutability.is_mutable() => (ty.as_ref(), false),
        _ => return false,
    };
    match ty {
        Some(Type::Array { .. }) => false,
        Some(Type::Generic { name, .. }) if name == "Dict" => false,
        Some(Type::Simple(name) | Type::Generic { name, .. }) => match name.as_str() {
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "bool" | "char" => {
                !scalar_address
            }
            "text" | "any" | "Option" | "Result" => true,
            _ => classes_and_enums.contains(name),
        },
        _ => true,
    }
}

/// Names of the classes and enums `module` declares.
fn class_and_enum_names(module: &Module) -> HashSet<String> {
    module
        .items
        .iter()
        .filter_map(|item| match item {
            Node::Class(def) => Some(def.name.clone()),
            Node::Enum(def) => Some(def.name.clone()),
            _ => None,
        })
        .collect()
}

struct Frame {
    names: HashSet<String>,
    /// The `mut` parameters among `names` that `loses_replacement`; a local
    /// that hides one takes it out until the end of its block.
    mut_params: HashSet<String>,
    boundary: bool,
    module: bool,
    colon_block: bool,
}

struct Checker {
    frames: Vec<Frame>,
    fn_names: Vec<String>,
    pending_fn: Option<String>,
    found: Vec<CaptureWrite>,
    mutations: Vec<CaptureMutation>,
    replaced_mut_params: Vec<(String, usize)>,
    module_vals: HashSet<String>,
    classes_and_enums: HashSet<String>,
}

/// Module-level `val` names with a value. A name that is also declared some
/// other way at module level is left out.
fn module_val_names(module: &Module) -> HashSet<String> {
    let mut vals = HashSet::new();
    let mut others = HashSet::new();
    for item in &module.items {
        let Node::Let(l) = item else { continue };
        let mut names = Vec::new();
        pattern_names(&l.pattern, &mut names);
        let is_val = l.value.is_some() && !l.mutability.is_mutable() && !matches!(l.pattern, Pattern::MutIdentifier(_));
        if is_val {
            vals.extend(names);
        } else {
            others.extend(names);
        }
    }
    vals.retain(|name| !others.contains(name));
    vals
}

/// Returns every assignment in `module` that writes a captured enclosing
/// local from a nested `fn` or lambda, or a module-level `val` that has a
/// value, in source order. Checked on the parsed tree: later passes turn
/// module initializers into assignments of the same shape.
pub fn find_captured_local_writes(module: &Module) -> Vec<CaptureWrite> {
    run(module).found
}

/// Returns every assignment in a colon-block to an enclosing local (staged as
/// warning W-CAPTURED-WRITE) and every receiver-mutating method call (`push`, `insert`, `remove`,
/// `pop`, `clear`, `set`, `sort`, `extend`, `append`) on a captured enclosing
/// local from a nested `fn` or lambda. The mutation lands on the by-value
/// snapshot and is dropped. Staged as warning W-CAPTURE-MUTATION (census
/// 2026-11-10: 0 in src lambdas, 15 in test specs incl. a policy pin);
/// user `me` methods are not resolved at parse level and are not covered.
pub fn find_captured_local_mutations(module: &Module) -> Vec<CaptureMutation> {
    run(module).mutations
}

/// Every whole replacement of a `mut` parameter (`r = v`, `n += 1`) that the
/// caller does not see in code of the self-hosted compiler, with its line, in
/// source order.
pub fn find_replaced_mut_parameters(module: &Module) -> Vec<(String, usize)> {
    run(module).replaced_mut_params
}

/// The warnings of `module`, one per line of output. The replaced `mut`
/// parameters share one line: a paint file has over sixty of them.
pub fn warnings(module: &Module) -> Vec<String> {
    let checker = run(module);
    let mut lines: Vec<String> = checker.mutations.iter().map(CaptureMutation::message).collect();
    if let Some((name, line)) = checker.replaced_mut_params.first() {
        let more = match checker.replaced_mut_params.len() - 1 {
            0 => String::new(),
            n => format!("; {n} more in this file"),
        };
        lines.push(format!(
            "warning[W-MUT-PARAM-REPLACE]: `{name} = ...` replaces a `mut` parameter, and the caller does not see it in code of the self-hosted compiler: return the value and assign it at the call (line {line}{more})"
        ));
    }
    lines
}

fn run(module: &Module) -> Checker {
    let mut checker = Checker {
        frames: vec![Frame {
            names: HashSet::new(),
            mut_params: HashSet::new(),
            boundary: false,
            module: true,
            colon_block: false,
        }],
        fn_names: Vec::new(),
        pending_fn: None,
        found: Vec::new(),
        mutations: Vec::new(),
        replaced_mut_params: Vec::new(),
        module_vals: module_val_names(module),
        classes_and_enums: class_and_enum_names(module),
    };
    for item in &module.items {
        checker.node(item);
    }
    checker
}

fn pattern_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => out.push(n.clone()),
        Pattern::Tuple(ps) | Pattern::Array(ps) | Pattern::Or(ps) => ps.iter().for_each(|p| pattern_names(p, out)),
        Pattern::Struct { fields, .. } => fields.iter().for_each(|(_, p)| pattern_names(p, out)),
        Pattern::Enum { payload: Some(ps), .. } => ps.iter().for_each(|p| pattern_names(p, out)),
        Pattern::Typed { pattern, .. } => pattern_names(pattern, out),
        _ => {}
    }
}

impl Checker {
    fn declare(&mut self, name: &str) {
        if let Some(frame) = self.frames.last_mut() {
            frame.names.insert(name.to_string());
        }
    }

    fn declare_pattern(&mut self, pattern: &Pattern) {
        let mut names = Vec::new();
        pattern_names(pattern, &mut names);
        for n in names {
            self.declare(&n);
            if let Some(frame) = self.frames.last_mut() {
                frame.mut_params.remove(&n);
            }
        }
    }

    /// `None` = not bound anywhere; `Some(true)` = a captured enclosing local.
    fn is_captured_local(&self, name: &str) -> Option<bool> {
        let mut crossed = false;
        for frame in self.frames.iter().rev() {
            if frame.names.contains(name) {
                return Some(crossed && !frame.module);
            }
            if frame.boundary {
                crossed = true;
            }
        }
        None
    }

    /// `name` means a module-level `val` here: no enclosing body binds it.
    fn is_module_val(&self, name: &str) -> bool {
        self.module_vals.contains(name)
            && !self.frames.iter().any(|frame| !frame.module && frame.names.contains(name))
    }

    /// `name` is a local of a body around the innermost colon-block.
    fn is_outside_colon_block(&self, name: &str) -> bool {
        let mut crossed = false;
        for frame in self.frames.iter().rev() {
            if frame.names.contains(name) {
                return crossed && !frame.module;
            }
            crossed |= frame.colon_block;
        }
        false
    }

    /// `name = v` in this place is lost for the caller.
    fn is_lost_mut_parameter(&self, name: &str) -> bool {
        let frame = self.frames.iter().rev().find(|frame| frame.names.contains(name));
        frame.is_some_and(|frame| frame.mut_params.contains(name))
    }

    /// Names declared by `f` hide a `mut` parameter only until it ends.
    fn with_block_locals(&mut self, f: impl FnOnce(&mut Self)) {
        let saved = self.frames.last().map(|frame| frame.mut_params.clone());
        f(self);
        if let (Some(frame), Some(saved)) = (self.frames.last_mut(), saved) {
            frame.mut_params = saved;
        }
    }

    fn with_frame(&mut self, boundary: bool, fn_name: Option<String>, f: impl FnOnce(&mut Self)) {
        self.frames.push(Frame {
            names: HashSet::new(),
            mut_params: HashSet::new(),
            boundary,
            module: false,
            colon_block: false,
        });
        let pushed_name = fn_name.is_some();
        if let Some(n) = fn_name {
            self.fn_names.push(n);
        }
        f(self);
        if pushed_name {
            self.fn_names.pop();
        }
        self.frames.pop();
    }

    fn function(&mut self, def: &FunctionDef) {
        self.with_frame(true, Some(def.name.clone()), |c| {
            for p in &def.params {
                c.declare(&p.name);
                if loses_replacement(p, &c.classes_and_enums) {
                    if let Some(frame) = c.frames.last_mut() {
                        frame.mut_params.insert(p.name.clone());
                    }
                }
                if let Some(d) = &p.default {
                    c.expr(d);
                }
            }
            c.block(&def.body);
        });
    }

    fn block(&mut self, block: &Block) {
        self.with_block_locals(|c| c.nodes(&block.statements));
    }

    fn nodes(&mut self, nodes: &[Node]) {
        for s in nodes {
            self.node(s);
        }
    }

    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            self.with_block_locals(|c| {
                c.declare_pattern(&arm.pattern);
                if let Some(g) = &arm.guard {
                    c.expr(g);
                }
                c.block(&arm.body);
            });
        }
    }

    fn node(&mut self, node: &Node) {
        match node {
            Node::Function(def) => {
                self.declare(&def.name);
                self.function(def);
            }
            Node::Class(c) => c.methods.iter().for_each(|m| self.function(m)),
            Node::Struct(s) => s.methods.iter().for_each(|m| self.function(m)),
            Node::Impl(i) => i.methods.iter().for_each(|m| self.function(m)),
            Node::Trait(t) => t.methods.iter().for_each(|m| self.function(m)),
            Node::Mixin(m) => m.methods.iter().for_each(|f| self.function(f)),
            Node::Actor(a) => a.methods.iter().for_each(|m| self.function(m)),
            Node::Let(l) => {
                if let Some(v) = &l.value {
                    // `val f = \x: ...` names the closure `f`, matching the
                    // pure-Simple twin (which desugars `fn f(...)` the same way).
                    if let (Pattern::Identifier(n) | Pattern::MutIdentifier(n), Expr::Lambda { move_mode, .. }) =
                        (&l.pattern, v)
                    {
                        if *move_mode != MoveMode::ColonBlock {
                            self.pending_fn = Some(n.clone());
                        }
                    }
                    self.expr(v);
                    self.pending_fn = None;
                }
                self.declare_pattern(&l.pattern);
            }
            Node::Assignment(a) => {
                self.expr(&a.value);
                if let Expr::Identifier(name) = &a.target {
                    match self.is_captured_local(name) {
                        _ if self.is_module_val(name) => self.found.push(CaptureWrite {
                            name: name.clone(),
                            in_fn: MODULE_VAL.to_string(),
                            line: a.span.line,
                            column: a.span.column,
                        }),
                        Some(true) => {
                            let in_fn = self.fn_names.last().cloned().unwrap_or_else(|| "<closure>".to_string());
                            self.found.push(CaptureWrite {
                                name: name.clone(),
                                in_fn,
                                line: a.span.line,
                                column: a.span.column,
                            });
                        }
                        // Staged: a warning until every such site has moved.
                        Some(false) => {
                            if self.is_outside_colon_block(name) {
                                self.mutations.push(CaptureMutation {
                                    name: name.clone(),
                                    method: "=".to_string(),
                                    in_fn: "<closure>".to_string(),
                                    line: a.span.line,
                                });
                            }
                            if self.is_lost_mut_parameter(name) {
                                self.replaced_mut_params.push((name.clone(), a.span.line));
                            }
                        }
                        // First assignment declares a local (implicit declaration).
                        None => self.declare(name),
                    }
                } else if matches!(&a.target, Expr::Index { .. }) {
                    // Indexed write (`xs[0] = 7`, `d["k"] = 2`): peel nested
                    // index targets to check if the root is an enclosing local
                    // outside a colon block. Class field writes (`c.xs[0] = 9`)
                    // peel to `Expr::FieldAccess`, so they stay silent.
                    let mut cur = &a.target;
                    let mut depth = 0usize;
                    while let Expr::Index { receiver, .. } = cur {
                        if depth >= 32 {
                            break;
                        }
                        cur = receiver.as_ref();
                        depth += 1;
                    }
                    if let Expr::Identifier(name) = cur {
                        if self.is_captured_local(name) == Some(false) && self.is_outside_colon_block(name) {
                            self.mutations.push(CaptureMutation {
                                name: name.clone(),
                                method: "=".to_string(),
                                in_fn: "<colon block>".to_string(),
                                line: a.span.line,
                            });
                        }
                    }
                    self.expr(&a.target);
                } else {
                    self.expr(&a.target);
                }
            }
            Node::Return(r) => {
                if let Some(v) = &r.value {
                    self.expr(v);
                }
            }
            Node::If(i) => {
                if let Some(p) = &i.let_pattern {
                    self.declare_pattern(p);
                }
                self.expr(&i.condition);
                self.block(&i.then_block);
                for (p, cond, b) in &i.elif_branches {
                    if let Some(p) = p {
                        self.declare_pattern(p);
                    }
                    self.expr(cond);
                    self.block(b);
                }
                if let Some(b) = &i.else_block {
                    self.block(b);
                }
            }
            Node::Match(m) => {
                self.expr(&m.subject);
                self.arms(&m.arms);
            }
            Node::For(f) => {
                self.expr(&f.iterable);
                self.with_block_locals(|c| {
                    c.declare_pattern(&f.pattern);
                    c.block(&f.body);
                });
            }
            Node::While(w) => {
                if let Some(p) = &w.let_pattern {
                    self.declare_pattern(p);
                }
                self.expr(&w.condition);
                self.block(&w.body);
            }
            Node::Loop(l) => self.block(&l.body),
            Node::Expression(e) => self.expr(e),
            _ => {}
        }
    }

    fn args(&mut self, args: &[Argument]) {
        for a in args {
            self.expr(&a.value);
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match expr {
            // A colon-block is a scope, not a capture boundary (see module doc).
            Expr::Lambda {
                body,
                move_mode: MoveMode::ColonBlock,
                ..
            } => self.with_frame(false, None, |c| {
                if let Some(frame) = c.frames.last_mut() {
                    frame.colon_block = true;
                }
                c.expr(body)
            }),
            Expr::Lambda { params, body, .. } => {
                let name = self.pending_fn.take().unwrap_or_else(|| "<closure>".to_string());
                self.with_frame(true, Some(name), |c| {
                    for p in params {
                        c.declare(&p.name);
                    }
                    c.expr(body);
                })
            }
            Expr::DoBlock(nodes) => self.with_frame(false, None, |c| c.nodes(nodes)),
            Expr::UnsafeBlock(nodes, _) => self.nodes(nodes),
            Expr::Call { callee, args } => {
                self.expr(callee);
                self.args(args);
            }
            Expr::MethodCall { receiver, method, args, .. } => {
                if let Expr::Identifier(name) = receiver.as_ref() {
                    if MUTATING_METHODS.contains(&method.as_str()) {
                        match self.is_captured_local(name) {
                            Some(true) => {
                                let in_fn = self.fn_names.last().cloned().unwrap_or_else(|| "<closure>".to_string());
                                self.mutations.push(CaptureMutation {
                                    name: name.clone(),
                                    method: method.clone(),
                                    in_fn,
                                    line: 0,
                                });
                            }
                            Some(false) if self.is_outside_colon_block(name) => {
                                self.mutations.push(CaptureMutation {
                                    name: name.clone(),
                                    method: method.clone(),
                                    in_fn: "<colon block>".to_string(),
                                    line: 0,
                                });
                            }
                            _ => {}
                        }
                    }
                }
                self.expr(receiver);
                self.args(args);
            }
            Expr::If {
                let_pattern,
                condition,
                then_branch,
                else_branch,
            } => {
                if let Some(p) = let_pattern {
                    self.declare_pattern(p);
                }
                self.expr(condition);
                self.expr(then_branch);
                if let Some(e) = else_branch {
                    self.expr(e);
                }
            }
            Expr::Match { subject, arms } => {
                self.expr(subject);
                self.arms(arms);
            }
            Expr::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            Expr::Unary { operand, .. } => self.expr(operand),
            Expr::Array(items) | Expr::Tuple(items) => items.iter().for_each(|e| self.expr(e)),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{find_captured_local_mutations, find_captured_local_writes, find_replaced_mut_parameters, warnings};
    use crate::Parser;

    fn writes(src: &str) -> Vec<(String, String)> {
        let module = Parser::new(src).parse().expect("parse");
        find_captured_local_writes(&module)
            .into_iter()
            .map(|w| (w.name, w.in_fn))
            .collect()
    }

    #[test]
    fn nested_fn_write_to_enclosing_local_is_reported() {
        let src = "fn outer() -> i64:\n    var n = 0\n    fn bump():\n        n = n + 1\n    bump()\n    n\n";
        assert_eq!(writes(src), vec![("n".to_string(), "bump".to_string())]);
    }

    #[test]
    fn nested_fn_write_to_enclosing_param_is_reported() {
        let src = "fn outer(total: i64) -> i64:\n    fn reset():\n        total = 0\n    reset()\n    total\n";
        assert_eq!(writes(src), vec![("total".to_string(), "reset".to_string())]);
    }

    #[test]
    fn block_lambda_write_to_enclosing_local_is_reported() {
        let src = "fn outer() -> i64:\n    var n = 0\n    val f = \\x:\n        n = n + x\n    f(2)\n    n\n";
        assert_eq!(writes(src), vec![("n".to_string(), "f".to_string())]);
    }

    #[test]
    fn it_block_local_written_by_nested_fn_is_reported() {
        let src = "describe \"g\":\n    it \"x\":\n        var total = 0\n        fn bump(k: i64):\n            total = total + k\n        bump(5)\n";
        assert_eq!(writes(src), vec![("total".to_string(), "bump".to_string())]);
    }

    #[test]
    fn module_global_write_from_nested_fn_is_allowed() {
        let src = "var g = 0\nfn outer():\n    fn setg():\n        g = 5\n    setg()\n";
        assert!(writes(src).is_empty());
    }

    #[test]
    fn nested_fn_own_locals_and_params_are_allowed() {
        let src = "fn outer() -> i64:\n    var n = 1\n    fn inner(k: i64) -> i64:\n        var m = k\n        m = m + 1\n        k = k * 2\n        fresh = 3\n        fresh = fresh + 1\n        m + k + fresh\n    n = inner(n)\n    n\n";
        assert!(writes(src).is_empty());
    }

    #[test]
    fn same_function_loops_and_blocks_are_allowed() {
        let src = "fn outer() -> i64:\n    var n = 0\n    for x in [1, 2]:\n        n = n + x\n    if n > 0:\n        n = n * 2\n    n\n";
        assert!(writes(src).is_empty());
    }

    #[test]
    fn colon_block_write_to_enclosing_local_only_warns() {
        let src = "describe \"g\":\n    var count = 0\n    after_each:\n        count = count + 1\n    it \"x\":\n        count = count + 1\n";
        assert!(writes(src).is_empty());
        let module = Parser::new(src).parse().expect("parse");
        let warned = find_captured_local_mutations(&module);
        assert_eq!(warned.iter().map(|m| m.line).collect::<Vec<_>>(), vec![4, 6]);
        assert_eq!(
            warned[0].message(),
            "warning[W-CAPTURED-WRITE]: cannot assign to captured variable `count` inside a colon block (line 4): closures capture enclosing locals by value and are read-only; return the new value or write to a field of a class object instead"
        );
    }

    #[test]
    fn context_object_block_may_write_an_enclosing_local() {
        let src = "fn main():\n    var res = 0\n    context calc:\n        res = double(21)\n";
        let module = Parser::new(src).parse().expect("parse");
        assert!(find_captured_local_writes(&module).is_empty());
        assert!(find_captured_local_mutations(&module).is_empty());
    }

    #[test]
    fn anonymous_closure_argument_is_reported_as_a_closure() {
        let src = "fn outer() -> i64:\n    var total = 0\n    [1, 2].each(\\x:\n        total = total + x\n    )\n    total\n";
        let module = Parser::new(src).parse().expect("parse");
        let found = find_captured_local_writes(&module);
        assert_eq!(found.len(), 1);
        assert_eq!(
            found[0].message(),
            "cannot assign to captured variable `total` inside a closure (line 4): closures capture enclosing locals by value and are read-only; return the new value or write to a field of a class object instead"
        );
    }

    #[test]
    fn paramless_backslash_lambda_is_still_a_boundary() {
        let src = "fn outer() -> i64:\n    var n = 0\n    val f = \\:\n        n = n + 9\n    f()\n    n\n";
        assert_eq!(writes(src), vec![("n".to_string(), "f".to_string())]);
    }

    #[test]
    fn module_global_write_from_colon_block_is_allowed() {
        let src = "var hits = 0\ndescribe \"g\":\n    it \"x\":\n        hits = hits + 1\n";
        assert!(writes(src).is_empty());
        let module = Parser::new(src).parse().expect("parse");
        assert!(find_captured_local_mutations(&module).is_empty());
    }

    #[test]
    fn second_assignment_to_a_module_val_is_rejected() {
        let src = "val a = 1\na = 2\nfn f():\n    a += 1\n    b = 3\nval b = 1\n";
        let module = Parser::new(src).parse().expect("parse");
        let found = find_captured_local_writes(&module);
        assert_eq!(
            found
                .iter()
                .map(|w| (w.line, w.column, w.message()))
                .collect::<Vec<_>>(),
            vec![
                (2, 3, "cannot assign to const 'a'".to_string()),
                (4, 7, "cannot assign to const 'a'".to_string()),
                (5, 7, "cannot assign to const 'b'".to_string()),
            ]
        );
    }

    #[test]
    fn module_var_deferred_val_and_shadowing_local_stay_assignable() {
        let src = "val a = 1\nvar n = 1\nval late: i64\nn = 2\nlate = 3\nfn f(a: i64):\n    a = 4\nfn g():\n    var a = 1\n    a = 5\n";
        assert!(writes(src).is_empty());
    }

    #[test]
    fn colon_block_own_locals_are_allowed() {
        let src = "describe \"g\":\n    it \"x\":\n        var n = 0\n        n = n + 1\n        for x in [1]:\n            n = n + x\n";
        assert!(writes(src).is_empty());
    }

    fn mutations(src: &str) -> Vec<String> {
        let module = Parser::new(src).parse().expect("parse");
        find_captured_local_mutations(&module)
            .into_iter()
            .map(|m| format!("{}.{}@{}", m.name, m.method, m.in_fn))
            .collect()
    }

    #[test]
    fn closure_push_on_captured_local_is_a_mutation() {
        let src = "fn outer() -> i64:\n    var seen: [i64] = []\n    [1, 2].each(\\x:\n        seen.push(x)\n    )\n    seen.len()\n";
        assert_eq!(mutations(src), vec!["seen.push@<closure>"]);
        assert!(writes(src).is_empty());
    }

    #[test]
    fn nested_fn_mutating_calls_on_captured_local_are_mutations() {
        let src = "fn outer():\n    var xs: [i64] = []\n    var d = {}\n    fn fill():\n        xs.insert(0, 1)\n        xs.sort()\n        d.set(\"k\", 1)\n        xs.clear()\n    fill()\n";
        assert_eq!(mutations(src), vec!["xs.insert@fill", "xs.sort@fill", "d.set@fill", "xs.clear@fill"]);
    }

    #[test]
    fn own_local_global_and_read_only_calls_are_not_mutations() {
        let src = "var g: [i64] = []\nfn outer():\n    var xs: [i64] = []\n    xs.push(1)\n    [1].each(\\x:\n        var mine: [i64] = []\n        mine.push(x)\n        g.push(x)\n        val n = xs.len()\n    )\n";
        assert!(mutations(src).is_empty());
    }

    #[test]
    fn colon_block_push_on_enclosing_local_is_not_a_mutation() {
        let src = "describe \"g\":\n    it \"x\":\n        var xs: [i64] = []\n        xs.push(1)\n";
        assert!(mutations(src).is_empty());
    }

    #[test]
    fn colon_block_mutation_and_indexed_write_warn_while_class_field_and_globals_stay_silent() {
        let src = "\
class C:
    x: i64
    xs: [i64]
fn block(name: text, body: fn()):
    body()
var g_xs = [1]
fn main():
    var n = 1
    var xs = [1]
    var d = {}
    val c = C(x: 1, xs: [1])
    block \"b\":
        n = n + 1
        xs.push(2)
        xs[0] = 7
        d[\"k\"] = 2
        c.x = 9
        c.xs[0] = 9
        var mine = [1]
        mine.push(3)
        mine[0] = 4
        g_xs.push(5)
        g_xs[0] = 6
";
        let module = Parser::new(src).parse().expect("parse");
        assert!(find_captured_local_writes(&module).is_empty());
        let msgs = warnings(&module);
        assert_eq!(msgs.len(), 4, "got: {msgs:?}");
        assert!(msgs[0].contains("W-CAPTURED-WRITE") && msgs[0].contains("`n` inside a colon block"));
        assert!(msgs[1].contains("W-CAPTURE-MUTATION") && msgs[1].contains("`xs.push(...)`") && msgs[1].contains("inside a colon block"));
        assert!(msgs[2].contains("W-CAPTURED-WRITE") && msgs[2].contains("`xs` inside a colon block"));
        assert!(msgs[3].contains("W-CAPTURED-WRITE") && msgs[3].contains("`d` inside a colon block"));
    }

    fn replaced(src: &str) -> Vec<(String, usize)> {
        find_replaced_mut_parameters(&Parser::new(src).parse().expect("parse"))
    }

    // The types of mut_parameter_replace_warning_spec.spl.
    #[test]
    fn a_replaced_mut_parameter_is_reported_for_a_type_that_does_not_arrive() {
        for ty in ["Box", "Shade", "text", "i64", "bool", "i64?", "Row?", "Option<Row>", "f64", "(i64, i64)"] {
            let src = format!("class Box:\n    n: i64\nenum Shade:\n    Dark\nfn put(mut r: {ty}, v: {ty}):\n    r = v\n");
            assert_eq!(replaced(&src), vec![("r".to_string(), 6)], "{ty}");
        }
        for src in ["fn put(mut r: text):\n    r += \"9\"\n", "fn put(r: &mut text):\n    r = \"9\"\n"] {
            assert_eq!(replaced(src), vec![("r".to_string(), 2)], "{src}");
        }
    }

    #[test]
    fn no_replacement_is_reported_for_a_type_that_arrives() {
        for ty in ["Row", "[i64]", "Dict<text, i64>", "Elsewhere"] {
            for parameter in [format!("mut r: {ty}"), format!("r: mut {ty}"), format!("r: &mut {ty}")] {
                let src = format!("struct Row:\n    n: i64\nfn put({parameter}, v: {ty}):\n    r = v\n");
                assert!(replaced(&src).is_empty(), "{src}");
            }
        }
    }

    #[test]
    fn a_replaced_mut_parameter_is_reported_at_each_place() {
        let src = "fn put(mut r: i64, c: bool) -> i64:\n    if c:\n        r = 2\n    r += 1\n    r\n";
        assert_eq!(replaced(src), vec![("r".to_string(), 3), ("r".to_string(), 4)]);
        let src = "struct Row:\n    n: i64\nimpl Row:\n    fn put(self, mut r: text):\n        r = \"9\"\n";
        assert_eq!(replaced(src), vec![("r".to_string(), 5)]);
    }

    #[test]
    fn no_replacement_is_reported_where_none_is_lost() {
        for src in [
            "fn change(mut r: Row):\n    r.n = 9\n",
            "fn change(mut r: [i64]):\n    r[0] = 9\n    r.push(9)\n",
            "fn put(r: mut i64):\n    r = 9\n",
            "fn put(r: i64):\n    r = 9\n",
            "fn put(mut r: i64) -> i64:\n    var n = r\n    n = 9\n    n\n",
            "fn put(mut r: i64, c: bool):\n    if c:\n        var r = 1\n        r = 9\n",
            "fn put(mut r: i64):\n    for r in [1]:\n        r = 9\n",
        ] {
            assert!(replaced(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn a_local_hides_a_mut_parameter_only_in_its_block() {
        let src = "fn put(mut r: i64, c: bool):\n    if c:\n        var r = 1\n        r = 9\n    r = 2\n";
        assert_eq!(replaced(src), vec![("r".to_string(), 5)]);
    }

    #[test]
    fn replaced_mut_parameters_share_one_line_per_file() {
        let src = "fn put(mut a: i64, mut b: i64):\n    a = 1\n    b = 2\n    b = 3\n";
        let lines = warnings(&Parser::new(src).parse().expect("parse"));
        assert_eq!(lines, vec!["warning[W-MUT-PARAM-REPLACE]: `a = ...` replaces a `mut` parameter, and the caller does not see it in code of the self-hosted compiler: return the value and assign it at the call (line 2; 2 more in this file)".to_string()]);
    }
}
