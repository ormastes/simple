//! Report lossy integer literal conversion where a float array is constructed.
//! The interpreter evaluates the same AST repeatedly, so report at module load.
use super::native_project::{walk_ast_nodes, AstVisitor};
use crate::interpreter::numeric_array::{static_kind_resolved, NumericKind};
use regex::Regex;
use simple_parser::ast::{Expr, Field, FunctionDef, Module, Node, Pattern, Type, UnaryOp};
use simple_parser::{Lexer, NumericSuffix, Span, TokenKind};
use std::{collections::HashMap, path::Path, sync::OnceLock};

fn integer_literal(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Integer(n) => Some(*n as i128),
        Expr::TypedInteger(_, NumericSuffix::Unit(_)) => None,
        Expr::TypedInteger(n, NumericSuffix::U64) => Some(*n as u64 as i128),
        Expr::TypedInteger(n, _) => Some(*n as i128),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => integer_literal(operand)?.checked_neg(),
        _ => None,
    }
}

#[derive(Default)]
struct Check<'a> {
    scopes: Vec<Option<HashMap<String, (Option<NumericKind>, Option<String>)>>>,
    functions: HashMap<&'a str, Option<&'a FunctionDef>>,
    fields: HashMap<&'a str, &'a [Field]>,
    method_results: HashMap<(&'a str, &'a str), Option<&'a Type>>,
    // An explicitly erased destination suppresses inference for this literal.
    expected: HashMap<*const Expr, Option<NumericKind>>,
    return_kinds: Vec<Option<Option<NumericKind>>>,
    spans: Vec<Option<Span>>,
    warnings: Vec<(Option<Span>, i128, f64, &'static str)>,
}

impl<'a> Check<'a> {
    fn for_module(module: &'a Module) -> Self {
        let mut check = Self::default();
        for node in &module.items {
            match node {
                Node::Function(f) => {
                    check
                        .functions
                        .entry(&f.name)
                        .and_modify(|slot| *slot = None)
                        .or_insert(Some(f));
                }
                Node::Struct(s) => {
                    check.fields.insert(&s.name, &s.fields);
                    check.register_methods(&s.name, &s.methods);
                }
                Node::Class(c) => {
                    check.fields.insert(&c.name, &c.fields);
                    check.register_methods(&c.name, &c.methods);
                }
                Node::Impl(imp) => {
                    if let Type::Simple(owner) = &imp.target_type {
                        check.register_methods(owner, &imp.methods);
                    }
                }
                Node::Extend(ext) => check.register_methods(&ext.target_type, &ext.methods),
                _ => {}
            }
        }
        check
    }

    fn register_methods(&mut self, owner: &'a str, methods: &'a [FunctionDef]) {
        for method in methods {
            let result = method.return_type.as_ref();
            self.method_results
                .entry((owner, &method.name))
                .and_modify(|previous| {
                    if *previous != result {
                        *previous = None;
                    }
                })
                .or_insert(result);
        }
    }

    fn lookup(&self, name: &str) -> Option<&(Option<NumericKind>, Option<String>)> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.as_ref().and_then(|map| map.get(name)))
    }

    fn callable(&self, callee: &Expr) -> Option<&'a FunctionDef> {
        let Expr::Identifier(name) = callee else { return None };
        if self.lookup(name).is_some() {
            return None;
        }
        self.functions.get(name.as_str()).copied().flatten()
    }

    fn declared_type(&self, expr: &Expr) -> Option<&'a Type> {
        match expr {
            Expr::Call { callee, .. } => self.callable(callee)?.return_type.as_ref(),
            Expr::MethodCall { receiver, method, .. } => self
                .method_results
                .get(&(self.class_name(receiver)?, method.as_str()))
                .copied()
                .flatten(),
            Expr::FieldAccess { receiver, field } => self
                .fields
                .get(self.class_name(receiver)?)
                .copied()?
                .iter()
                .find(|f| &f.name == field)
                .map(|f| &f.ty),
            _ => None,
        }
    }

    fn class_name<'b>(&'b self, expr: &'b Expr) -> Option<&'b str> {
        match expr {
            Expr::Identifier(name) => self.lookup(name)?.1.as_deref(),
            Expr::StructInit { name, .. } => Some(name),
            Expr::Cast {
                target_type: Type::Simple(name),
                ..
            } => Some(name),
            Expr::Call { callee, .. } => {
                let Expr::Identifier(name) = callee.as_ref() else {
                    return None;
                };
                if self.lookup(name).is_none() && self.fields.contains_key(name.as_str()) {
                    return Some(name);
                }
                match self.declared_type(expr)? {
                    Type::Simple(name) => Some(name),
                    _ => None,
                }
            }
            Expr::FieldAccess { .. } | Expr::MethodCall { .. } => match self.declared_type(expr)? {
                Type::Simple(name) => Some(name),
                _ => None,
            },
            _ => None,
        }
    }

    fn inferred(&self, expr: &Expr) -> Option<NumericKind> {
        static_kind_resolved(expr, &|name| self.lookup(name)?.0, &|expr| {
            self.declared_type(expr).and_then(NumericKind::from_type)
        })
    }

    fn declare(&mut self, name: &str, ty: Option<&Type>, value: Option<&Expr>) {
        let kind = match ty {
            Some(ty) => NumericKind::from_type(ty),
            None => value.and_then(|v| self.inferred(v)),
        };
        let class = match ty {
            Some(Type::Simple(owner)) if self.fields.contains_key(owner.as_str()) => Some(owner.clone()),
            None => value.and_then(|v| self.class_name(v)).map(str::to_owned),
            _ => None,
        };
        if let Some(slot) = self.scopes.last_mut() {
            slot.get_or_insert_with(HashMap::new).insert(name.to_owned(), (kind, class));
        }
    }

    fn bind_pattern(&mut self, pat: &Pattern, ty: Option<&Type>, value: Option<&Expr>) {
        match pat {
            Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
                self.declare(name, ty, value)
            }
            Pattern::Typed { pattern, ty } => self.bind_pattern(pattern, Some(ty), value),
            Pattern::Array(items) | Pattern::Tuple(items) | Pattern::Or(items) => {
                items.iter().for_each(|p| self.bind_pattern(p, None, None))
            }
            Pattern::Struct { fields, .. } => fields.iter().for_each(|(_, p)| self.bind_pattern(p, None, None)),
            Pattern::Enum {
                payload: Some(items), ..
            } => items.iter().for_each(|p| self.bind_pattern(p, None, None)),
            _ => {}
        }
    }
}

impl AstVisitor for Check<'_> {
    fn enter_block(&mut self) {
        self.scopes.push(None);
    }
    fn leave_block(&mut self) {
        self.scopes.pop();
    }

    fn pattern_binding(&mut self, pattern: &Pattern) {
        self.bind_pattern(pattern, None, None);
    }

    fn enter_function(&mut self, def: &FunctionDef) {
        self.enter_block();
        self.return_kinds
            .push(def.return_type.as_ref().map(NumericKind::from_type));
        self.spans.push(Some(def.span));
        for p in &def.params {
            self.declare(&p.name, p.ty.as_ref(), None);
        }
    }

    fn leave_function(&mut self) {
        self.spans.pop();
        self.return_kinds.pop();
        self.leave_block();
    }

    fn enter_node(&mut self, node: &Node) {
        self.spans
            .push(node.span().or_else(|| self.spans.last().copied().flatten()));
        let explicit = match node {
            Node::Let(s) => s.value.as_ref().zip(s.ty.as_ref().or_else(|| match &s.pattern {
                Pattern::Typed { ty, .. } => Some(ty),
                _ => None,
            })),
            Node::Const(s) => s.ty.as_ref().map(|ty| (&s.value, ty)),
            Node::Static(s) => s.ty.as_ref().map(|ty| (&s.value, ty)),
            _ => None,
        };
        if let Some((value, ty)) = explicit {
            self.expected.insert(value, NumericKind::from_type(ty));
        }
        match node {
            Node::Assignment(s) => {
                if let Expr::Identifier(name) = &s.target {
                    if let Some(kind) = self.lookup(name).map(|b| b.0) {
                        self.expected.insert(&s.value, kind);
                    }
                }
            }
            Node::Return(s) => {
                if let (Some(expr), Some(Some(kind))) = (&s.value, self.return_kinds.last()) {
                    self.expected.insert(expr, *kind);
                }
            }
            _ => {}
        }
    }

    fn leave_node(&mut self, node: &Node) {
        match node {
            Node::Let(s) => self.bind_pattern(&s.pattern, s.ty.as_ref(), s.value.as_ref()),
            Node::Const(s) => self.declare(&s.name, s.ty.as_ref(), Some(&s.value)),
            Node::Static(s) => self.declare(&s.name, s.ty.as_ref(), Some(&s.value)),
            _ => {}
        }
        self.spans.pop();
    }

    fn enter_expr(&mut self, expr: &Expr) {
        if let Expr::Lambda { params, .. } = expr {
            self.enter_block();
            self.return_kinds.push(None);
            for p in params {
                self.declare(&p.name, p.ty.as_ref(), None);
            }
        }
        let expected = self.expected.remove(&(expr as *const Expr));
        match expr {
            Expr::Call { callee, args } => {
                if let Some(function) = self.callable(callee) {
                    for (index, arg) in args.iter().enumerate() {
                        let param = match arg.name.as_deref() {
                            Some(label) => function
                                .params
                                .iter()
                                .find(|p| p.name == label || p.call_site_label.as_deref() == Some(label)),
                            None => function.params.get(index),
                        };
                        if let Some(ty) = param.and_then(|p| p.ty.as_ref()) {
                            self.expected.insert(&arg.value, NumericKind::from_type(ty));
                        }
                    }
                }
            }
            Expr::Cast {
                expr,
                target_type: Type::Array { .. },
            } => {
                self.expected.insert(expr.as_ref(), None);
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(kind) = expected {
                    self.expected.insert(then_branch.as_ref(), kind);
                    if let Some(other) = else_branch {
                        self.expected.insert(other.as_ref(), kind);
                    }
                }
            }
            _ => {}
        }
        let items = match expr {
            Expr::Array(items) => items.as_slice(),
            Expr::ArrayRepeat { value, .. } => std::slice::from_ref(value.as_ref()),
            _ => return,
        };
        let array = expected.unwrap_or_else(|| self.inferred(expr));
        if let Some(declared) = expected {
            for item in items {
                if matches!(item, Expr::Array(_) | Expr::ArrayRepeat { .. }) {
                    self.expected.insert(item, declared.and_then(NumericKind::element));
                }
            }
        }
        let ty = match array.and_then(NumericKind::element) {
            Some(NumericKind::F32) => "f32",
            Some(NumericKind::F64) => "f64",
            _ => return,
        };
        for n in items.iter().filter_map(integer_literal) {
            let converted = if ty == "f32" { (n as f32) as f64 } else { n as f64 };
            if converted as i128 != n {
                self.warnings
                    .push((self.spans.last().copied().flatten(), n, converted, ty));
            }
        }
    }

    fn leave_expr(&mut self, expr: &Expr) {
        if matches!(expr, Expr::Lambda { .. }) {
            self.return_kinds.pop();
            self.leave_block();
        }
    }
}

/// Expressions in the seed AST borrow their location from the surrounding
/// statement. Resolve an unambiguous integer token within that statement for
/// a multiline literal; repeated identical tokens keep the statement location.
fn literal_locations(source: &str, wanted: impl Iterator<Item = i128>) -> HashMap<i128, Vec<Span>> {
    let mut locations: HashMap<_, Vec<_>> = wanted.map(|n| (n.abs(), Vec::new())).collect();
    if locations.is_empty() {
        return locations;
    }
    let mut lexer = Lexer::new(source);
    loop {
        let token = lexer.next_token();
        let number = match token.kind {
            TokenKind::Integer(n)
            | TokenKind::TypedInteger(
                n,
                NumericSuffix::I8
                | NumericSuffix::I16
                | NumericSuffix::I32
                | NumericSuffix::I64
                | NumericSuffix::U8
                | NumericSuffix::U16
                | NumericSuffix::U32,
            ) => n as i128,
            TokenKind::TypedInteger(n, NumericSuffix::U64) => n as u64 as i128,
            TokenKind::Eof => break,
            _ => continue,
        };
        if let Some(spans) = locations.get_mut(&number.abs()) {
            spans.push(token.span);
        }
    }
    locations
}

fn literal_span(candidates: &[Span], statement: Option<Span>) -> Option<Span> {
    let first = statement.map_or(0, |s| candidates.partition_point(|c| c.start < s.start));
    let end = statement.map_or(candidates.len(), |s| candidates.partition_point(|c| c.end <= s.end));
    if end == first + 1 {
        Some(candidates[first])
    } else {
        statement
    }
}

#[cfg(test)]
mod wave2_prefilter_tests {
    use super::*;

    #[test]
    fn long_integer_prefilter_matches_long_decimals_and_hex_only() {
        assert!(!has_long_integer_token("val a = [1, 2, 1_234_567]"));
        assert!(!has_long_integer_token("val a = [_1234567, 0x123456]"));
        assert!(has_long_integer_token("val a = [16777216]"));
        assert!(has_long_integer_token("val a = [16_777_217]"));
        assert!(has_long_integer_token("val a = [0x1000000]"));
        assert!(has_long_integer_token("val a = [0X1_000_000]"));
        assert!(has_long_integer_token("val a = [0o100000000]"));
        assert!(has_long_integer_token("val a = [0b1_0000_0000_0000_0000_0000_0000]"));
    }

    #[test]
    fn lazy_scopes_defer_hashmap_allocation_until_declare() {
        let mut check = Check::default();
        check.enter_block();
        check.enter_block();
        assert_eq!(check.scopes.len(), 2);
        assert!(check.scopes[0].is_none());
        assert!(check.scopes[1].is_none());
        check.declare("x", Some(&Type::Simple("i64".into())), None);
        assert!(check.scopes[0].is_none());
        assert!(check.scopes[1].is_some());
        check.enter_block();
        assert!(check.scopes[2].is_none());
        assert!(check.lookup("x").is_some());
        check.leave_block();
        check.leave_block();
        check.leave_block();
        assert!(check.scopes.is_empty());
    }
}

fn has_long_integer_token(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut i = 0;
    let mut digits = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_digit() {
            if b == b'0' && digits == 0 && matches!(bytes.get(i + 1), Some(b'x' | b'X')) {
                i += 2;
                let mut hex = 0usize;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    hex += 1;
                    if hex >= 7 {
                        return true;
                    }
                    i += 1;
                }
                digits = 0;
                continue;
            }
            digits += 1;
            if digits >= 8 {
                return true;
            }
        } else if b == b'_' && digits > 0 {
            // Underscores inside numeric literals do not add digits.
        } else {
            digits = 0;
        }
        i += 1;
    }
    false
}

pub(super) fn report(module: &Module, source: &str, path: &Path) {
    // Even f32 represents every integer through 2^24. Avoid visiting modules
    // without an array and a sufficiently long decimal, hex, binary or octal token.
    static CANDIDATE: OnceLock<Regex> = OnceLock::new();
    if !source.contains('[')
        || !has_long_integer_token(source)
        || !CANDIDATE
            .get_or_init(|| Regex::new(r"(?i)[0-9][0-9_]{7}|0x[0-9a-f_]{7}").unwrap())
            .is_match(source)
    {
        return;
    }
    let mut check = Check::for_module(module);
    walk_ast_nodes(&module.items, &mut check);
    let locations = literal_locations(source, check.warnings.iter().map(|w| w.1));
    for (span, n, rounded, ty) in check.warnings {
        let location = literal_span(&locations[&n.abs()], span)
            .map(|s| format!(":{}:{}", s.line, s.column))
            .unwrap_or_default();
        eprintln!(
            "{}{location}: warning[W-INEXACT-ARRAY-LITERAL]: integer {n} rounds to {rounded} in [{ty}]",
            path.display()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn inexact_conversion_uses_lexical_types_and_reports_once_per_literal() {
        let source = r#"
fn plan(k: f64):
    for i in 0..1000:
        val inferred = [9007199254740993, k]
        val narrow: [f32] = [-16777217]
        val exact = [9007199254740994, 0.0]
        val erased: [any] = [9007199254740993, k]
        val cast = [9007199254740993 as f64, 0.0]
        val k: any = 3
        val unknown = [9007199254740993, k]

fn erased_arg(x: [any]): 0
fn narrow_arg(x: [f32]): 0
fn returns_float() -> f64: 0.0
fn calls():
    erased_arg([9007199254740993, 0.5])
    val call_result = narrow_arg([0x1000003])
    val via_call = [9007199254740993, returns_float()]
    val nested: [[f32]] = [[16777217]]

struct Pixel:
    alpha: f32
fn field_context(p: Pixel):
    val from_field = [16777217, p.alpha]

class Meter:
    fn scalar() -> f32: 0.0f32
fn method_context(m: Meter, unknown):
    val from_method = [16777217, m.scalar()]
    val erased_method = [16777217, unknown.scalar()]
"#;
        let module = simple_parser::Parser::new(source).parse().unwrap();
        let mut check = Check::for_module(&module);
        walk_ast_nodes(&module.items, &mut check);
        let locations = literal_locations(source, check.warnings.iter().map(|w| w.1));
        let result: Vec<_> = check
            .warnings
            .iter()
            .map(|(span, n, rounded, ty)| {
                let loc = literal_span(&locations[&n.abs()], *span).unwrap();
                (loc.line, *n, *rounded as i128, *ty)
            })
            .collect();
        assert_eq!(
            result,
            vec![
                (4, 9007199254740993, 9007199254740992, "f64"),
                (5, -16777217, -16777216, "f32"),
                (17, 16777219, 16777220, "f32"),
                (18, 9007199254740993, 9007199254740992, "f64"),
                (19, 16777217, 16777216, "f32"),
                (24, 16777217, 16777216, "f32"),
                (29, 16777217, 16777216, "f32")
            ]
        );
    }
}
