//! Duplicate `impl` method detection shared by the interpreter and the HIR/JIT
//! lowering (bug: compiler_interpreter_integration_real_gaps_found_2026-09-06,
//! gap 1). Two `impl T:` blocks that both define the same method with the same
//! signature used to compile and run silently, the call binding to whichever
//! definition registered last.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use simple_parser::ast::{FunctionDef, Node, Type};

thread_local! {
    static DUPLICATE_FN_CHECK_LEVEL_OVERRIDE: RefCell<Option<String>> = const { RefCell::new(None) };
}

struct DuplicateFnCheckLevelGuard {
    prev: Option<String>,
}

impl Drop for DuplicateFnCheckLevelGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        DUPLICATE_FN_CHECK_LEVEL_OVERRIDE.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

/// Temporarily override `SIMPLE_DUPLICATE_FUNCTION_CHECK` on the current thread.
/// Panic-safe and thread-local so parallel tests never race on process env vars.
pub fn with_duplicate_function_check_level<R>(level: &str, f: impl FnOnce() -> R) -> R {
    let prev = DUPLICATE_FN_CHECK_LEVEL_OVERRIDE.with(|cell| cell.borrow_mut().replace(level.to_string()));
    let _guard = DuplicateFnCheckLevelGuard { prev };
    f()
}

fn signature_key(owner: &str, trait_name: &Option<String>, m: &FunctionDef) -> String {
    let params: Vec<String> = m.params.iter().map(|p| format!("{:?}", p.ty)).collect();
    format!("{owner}|{trait_name:?}|{}|{}|{}", m.name, m.is_static, params.join(","))
}

/// First duplicate method among the `impl` blocks of `items`, rendered as a
/// diagnostic. Methods carrying attributes (`@cfg(..)` variants, drivers) are
/// exempt: they can legitimately coexist under mutually exclusive conditions.
/// Blanket (`#[default]` generic) impls are exempt too.
pub fn find_duplicate_impl_method(items: &[Node]) -> Option<String> {
    let mut seen: HashSet<String> = HashSet::new();
    for item in items {
        let Node::Impl(block) = item else { continue };
        let is_blanket = !block.generic_params.is_empty() && block.attributes.iter().any(|a| a.name == "default");
        if is_blanket {
            continue;
        }
        let owner = format!("{:?}", block.target_type);
        for m in &block.methods {
            if !m.attributes.is_empty() {
                continue;
            }
            if !seen.insert(signature_key(&owner, &block.trait_name, m)) {
                return Some(format!(
                    "duplicate method `{}` in `impl` blocks of the same type (the same signature is defined twice)",
                    m.name
                ));
            }
        }
    }
    None
}

fn canonical_type_str(ty: &Type, generic_map: &HashMap<&str, String>) -> String {
    match ty {
        Type::Simple(name) => generic_map
            .get(name.as_str())
            .cloned()
            .unwrap_or_else(|| name.clone()),
        Type::Generic { name, args } => {
            let head = generic_map
                .get(name.as_str())
                .cloned()
                .unwrap_or_else(|| name.clone());
            let inner: Vec<String> = args.iter().map(|a| canonical_type_str(a, generic_map)).collect();
            format!("{head}<{}>", inner.join(","))
        }
        Type::Optional(inner) => format!("{}?", canonical_type_str(inner, generic_map)),
        Type::Array { element, size } => match size {
            Some(_) => format!("[{};_]", canonical_type_str(element, generic_map)),
            None => format!("[{}]", canonical_type_str(element, generic_map)),
        },
        Type::Tuple(items) => {
            let inner: Vec<String> = items.iter().map(|a| canonical_type_str(a, generic_map)).collect();
            format!("({})", inner.join(","))
        }
        Type::Function { params, ret } => {
            let ps: Vec<String> = params.iter().map(|p| canonical_type_str(p, generic_map)).collect();
            let r = ret
                .as_deref()
                .map(|t| canonical_type_str(t, generic_map))
                .unwrap_or_default();
            format!("fn({})->{r}", ps.join(","))
        }
        Type::Capability { capability, inner } => {
            format!("{capability:?}:{}", canonical_type_str(inner, generic_map))
        }
        other => format!("{other:?}"),
    }
}

fn top_level_fn_param_sig(f: &FunctionDef) -> String {
    let mut generic_map: HashMap<&str, String> = HashMap::new();
    for (idx, gp) in f.generic_params.iter().enumerate() {
        generic_map.insert(gp.as_str(), format!("$T{idx}"));
    }
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| match &p.ty {
            Some(ty) => canonical_type_str(ty, &generic_map),
            None => "_".to_string(),
        })
        .collect();
    params.join(",")
}

/// First duplicate or overloaded top-level `fn` in `items` within the same owner module.
///
/// Mirrors the pure-Simple frontend (`module_assembly.spl`):
/// - `SIMPLE_DUPLICATE_FUNCTION_CHECK=error|warning|off` (default: error for both
///   same-signature duplicates and different-signature overloads).
/// - Bodyless forward declarations (`is_abstract || body.statements.is_empty()`) are skipped.
/// - `extern fn` is `Node::Extern`, not `Node::Function`, so it is skipped.
/// - Inactive host `@cfg(...)` arch variants and functions carrying `@cfg`/`@when` attributes
///   are skipped so platform-conditional variants never false-positive.
/// - Flattened modules carry `FLATTEN_MODULE_OWNER_ATTR_PREFIX`; functions from distinct owners
///   stay isolated (entry items default to `"<entry>"`).
/// - Generic type parameters are alpha-normalized by declaration order (`$T0`, `$T1`, ...).
pub fn find_duplicate_top_level_function(items: &[Node]) -> Option<String> {
    let level = DUPLICATE_FN_CHECK_LEVEL_OVERRIDE
        .with(|cell| cell.borrow().clone())
        .unwrap_or_else(|| std::env::var("SIMPLE_DUPLICATE_FUNCTION_CHECK").unwrap_or_default());
    find_duplicate_top_level_function_with_level(items, &level)
}

/// Level-explicit variant of [`find_duplicate_top_level_function`] for deterministic testing.
pub fn find_duplicate_top_level_function_with_level(items: &[Node], level: &str) -> Option<String> {
    if level == "off" {
        return None;
    }
    let warn_only = level == "warning";
    let mut seen: HashMap<(String, String), Vec<(usize, String)>> = HashMap::new();
    for item in items {
        let Node::Function(f) = item else { continue };
        if f.is_abstract || f.body.statements.is_empty() {
            continue;
        }
        if crate::pipeline::cfg_strip::fn_inactive_cfg_arch_for_host(&f.attributes) {
            continue;
        }
        if f.attributes.iter().any(|a| a.name == "cfg" || a.name == "when") {
            continue;
        }
        let owner = f
            .attributes
            .iter()
            .find_map(|a| {
                a.name
                    .strip_prefix(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX)
                    .map(|raw| raw.to_string())
            })
            .unwrap_or_else(|| "<entry>".to_string());
        let sig = top_level_fn_param_sig(f);
        let entry = seen.entry((owner, f.name.clone())).or_default();
        if !entry.is_empty() {
            let twin_line = entry
                .iter()
                .find(|(_, prev_sig)| prev_sig == &sig)
                .map(|(line, _)| *line);
            let msg = if let Some(first_line) = twin_line {
                format!(
                    "function `{}` is defined twice with the same parameter types: line {} and line {}; remove or rename one",
                    f.name, first_line, f.span.line
                )
            } else {
                let first_line = entry[0].0;
                format!(
                    "function `{}` is overloaded: line {} and line {} have other parameters; a module has one function per name, so give each its own name",
                    f.name, first_line, f.span.line
                )
            };
            if warn_only {
                eprintln!("warning: {msg}");
            } else {
                return Some(msg);
            }
        }
        entry.push((f.span.line, sig));
    }
    None
}

fn impl_target_base_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Simple(name) | Type::Generic { name, .. } => Some(name.as_str()),
        _ => None,
    }
}

/// Reject `me` methods declared on a `unit`, `newtype`, or `unit family`
/// (Decision 2026-12-25 Option A: units/newtypes are never mutated in place).
pub fn find_unit_me_method(items: &[Node]) -> Option<String> {
    let mut unit_names: HashSet<String> = HashSet::new();
    for item in items {
        match item {
            Node::Unit(u) => {
                unit_names.insert(u.name.clone());
            }
            Node::Newtype(nt) => {
                unit_names.insert(nt.name.clone());
            }
            Node::UnitFamily(uf) => {
                unit_names.insert(uf.name.clone());
            }
            _ => {}
        }
    }
    if unit_names.is_empty() {
        return None;
    }
    for item in items {
        match item {
            Node::Impl(block) => {
                let Some(owner) = impl_target_base_name(&block.target_type) else {
                    continue;
                };
                if !unit_names.contains(owner) {
                    continue;
                }
                for m in &block.methods {
                    if !m.is_static
                        && (m.is_me_method || m.params.first().is_some_and(|p| p.name == "me"))
                    {
                        return Some(format!(
                            "[W-UNIT-WRITE] cannot declare `me` method `{}` on unit/newtype `{}` (a write in place skips constraint checks); store a new value, `p = {}(...)`",
                            m.name, owner, owner
                        ));
                    }
                }
            }
            Node::Extend(ext) => {
                if !unit_names.contains(&ext.target_type) {
                    continue;
                }
                for m in &ext.methods {
                    if !m.is_static
                        && (m.is_me_method || m.params.first().is_some_and(|p| p.name == "me"))
                    {
                        return Some(format!(
                            "[W-UNIT-WRITE] cannot declare `me` method `{}` on unit/newtype `{}` (a write in place skips constraint checks); store a new value, `p = {}(...)`",
                            m.name, ext.target_type, ext.target_type
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::let_literal_mismatch;
    use super::{
        find_duplicate_impl_method, find_duplicate_top_level_function_with_level, find_unit_me_method,
    };
    use simple_parser::Parser;

    fn check(src: &str) -> Option<String> {
        let parsed = Parser::new(src).parse().expect("fixture");
        find_duplicate_impl_method(&parsed.items)
    }

    #[test]
    fn same_signature_in_two_impl_blocks_is_reported() {
        let src = "class Box:\n    v: i64\nimpl Box:\n    fn get() -> i64:\n        self.v\nimpl Box:\n    fn get() -> i64:\n        self.v + 1\n";
        assert!(check(src).unwrap().contains("`get`"));
    }

    #[test]
    fn different_methods_and_types_are_not_duplicates() {
        let src = "class A:\n    v: i64\nclass B:\n    v: i64\nimpl A:\n    fn get() -> i64:\n        1\nimpl B:\n    fn get() -> i64:\n        2\nimpl A:\n    fn other() -> i64:\n        3\n";
        assert!(check(src).is_none());
    }

    fn let_of(src: &str) -> Option<String> {
        let parsed = Parser::new(src).parse().expect("fixture");
        for item in &parsed.items {
            if let simple_parser::ast::Node::Let(l) = item {
                return let_literal_mismatch(l);
            }
        }
        None
    }

    #[test]
    fn text_literal_for_numeric_binding_is_a_mismatch() {
        assert!(let_of("val x: i64 = \"not a number\"
").unwrap().contains("i64"));
        assert!(let_of("val x: i64 = 5
").is_none());
        assert!(let_of("val s: text = \"ok\"
").is_none());
    }

    #[test]
    fn differently_typed_overloads_are_not_duplicates() {
        let src = "class A:\n    v: i64\nimpl A:\n    fn put(x: i64) -> i64:\n        x\nimpl A:\n    fn put(x: text) -> i64:\n        1\n";
        assert!(check(src).is_none());
    }

    #[test]
    fn duplicate_top_level_functions_detected_with_generic_alpha_equivalence() {
        let dup = Parser::new("pub fn pick(code: i64) -> i64:\n    100 + code\npub fn pick(code: i64) -> i64:\n    200 + code\n")
            .parse()
            .expect("parse dup");
        let dup_msg = find_duplicate_top_level_function_with_level(&dup.items, "").unwrap();
        assert!(dup_msg.contains("function `pick` is defined twice"), "got: {dup_msg}");
        assert!(dup_msg.contains("line 1 and line 3"), "got: {dup_msg}");

        let alpha = Parser::new("fn id<T>(x: T) -> T:\n    x\nfn id<U>(x: U) -> U:\n    x\n")
            .parse()
            .expect("parse alpha");
        let alpha_msg = find_duplicate_top_level_function_with_level(&alpha.items, "").unwrap();
        assert!(alpha_msg.contains("function `id` is defined twice"), "got: {alpha_msg}");

        let swapped = Parser::new("fn pair<T, U>(a: T, b: U) -> i64:\n    1\nfn pair<A, B>(a: B, b: A) -> i64:\n    2\n")
            .parse()
            .expect("parse swapped");
        let swapped_msg = find_duplicate_top_level_function_with_level(&swapped.items, "").unwrap();
        assert!(swapped_msg.contains("function `pair` is overloaded"), "got: {swapped_msg}");

        let overload = Parser::new("fn pick(x: i64) -> i64:\n    x\nfn pick(x: text) -> i64:\n    1\n")
            .parse()
            .expect("parse overload");
        let overload_msg = find_duplicate_top_level_function_with_level(&overload.items, "").unwrap();
        assert!(overload_msg.contains("function `pick` is overloaded"), "got: {overload_msg}");
        assert!(overload_msg.contains("line 1 and line 3"), "got: {overload_msg}");
        assert!(find_duplicate_top_level_function_with_level(&overload.items, "warning").is_none());
        assert!(find_duplicate_top_level_function_with_level(&overload.items, "off").is_none());

        let arity = Parser::new("fn pick(x: i64) -> i64:\n    x\nfn pick(x: i64, y: i64) -> i64:\n    x + y\n")
            .parse()
            .expect("parse arity");
        let arity_msg = find_duplicate_top_level_function_with_level(&arity.items, "").unwrap();
        assert!(arity_msg.contains("function `pick` is overloaded"), "got: {arity_msg}");

        let fwd = Parser::new("fn pick(code: i64) -> i64:\n    100 + code\npub fn pick(code: i64) -> i64\n")
            .parse()
            .expect("parse fwd");
        assert!(find_duplicate_top_level_function_with_level(&fwd.items, "").is_none());

        let ext = Parser::new("extern fn e(a: i64) -> i64\nfn e(a: i64) -> i64:\n    a\n")
            .parse()
            .expect("parse extern");
        assert!(find_duplicate_top_level_function_with_level(&ext.items, "").is_none());

        let cfg_pair = Parser::new("@cfg(os = \"linux\")\nfn w() -> i64:\n    1\n@cfg(not(os = \"linux\"))\nfn w() -> i64:\n    2\n")
            .parse()
            .expect("parse cfg");
        assert!(find_duplicate_top_level_function_with_level(&cfg_pair.items, "").is_none());

        let nested = Parser::new("fn a() -> i64:\n    fn n() -> i64:\n        1\n    n()\nfn b() -> i64:\n    fn n() -> i64:\n        2\n    n()\n")
            .parse()
            .expect("parse nested");
        assert!(find_duplicate_top_level_function_with_level(&nested.items, "").is_none());

        let method_and_fn = Parser::new("class Q:\n    v: i64\n    fn get() -> i64:\n        1\nfn get() -> i64:\n    2\n")
            .parse()
            .expect("parse method_and_fn");
        assert!(find_duplicate_top_level_function_with_level(&method_and_fn.items, "").is_none());
    }

    #[test]
    fn unit_and_newtype_me_methods_are_rejected() {
        let bad_unit = Parser::new("unit Dist: i64 as dd\nimpl Dist:\n    me bump():\n        self.value = self.value + 1\n")
            .parse()
            .expect("parse bad unit");
        let msg = find_unit_me_method(&bad_unit.items).unwrap();
        assert!(msg.contains("W-UNIT-WRITE") && msg.contains("p = Dist(...)"), "msg={msg}");

        let ok_unit = Parser::new("unit Dist: i64 as dd\nimpl Dist:\n    fn read() -> i64:\n        self.value\n")
            .parse()
            .expect("parse ok unit");
        assert!(find_unit_me_method(&ok_unit.items).is_none());

        let bad_nt = Parser::new("newtype Tag = i64\nimpl Tag:\n    me reset():\n        self.value = 0\n")
            .parse()
            .expect("parse bad newtype");
        assert!(find_unit_me_method(&bad_nt.items).unwrap().contains("Tag"));

        let ok_struct = Parser::new("struct Box:\n    value: i64\nimpl Box:\n    me bump():\n        self.value = self.value + 1\n")
            .parse()
            .expect("parse ok struct");
        assert!(find_unit_me_method(&ok_struct.items).is_none());
    }
}

pub(crate) fn unwrap_optional_type(declared: &simple_parser::ast::Type) -> Option<&simple_parser::ast::Type> {
    use simple_parser::ast::Type;
    match declared {
        Type::Optional(inner) => Some(inner),
        Type::Generic { name, args } if name == "Option" && args.len() == 1 => Some(&args[0]),
        Type::Capability { inner, .. } => unwrap_optional_type(inner),
        _ => None,
    }
}

pub(crate) fn unwrap_some_literal_arg(expr: &simple_parser::ast::Expr) -> Option<&simple_parser::ast::Expr> {
    use simple_parser::ast::Expr;
    match expr {
        Expr::Call { callee, args }
            if args.len() == 1
                && args[0].name.as_deref().is_none_or(|n| n == "value")
                && match callee.as_ref() {
                    Expr::Identifier(n) => n == "Some",
                    Expr::Path(segs) => segs.last().is_some_and(|s| s == "Some"),
                    Expr::FieldAccess { receiver, field } => {
                        field == "Some" && matches!(receiver.as_ref(), Expr::Identifier(r) if r == "Option")
                    }
                    _ => false,
                } =>
        {
            Some(&args[0].value)
        }
        Expr::MethodCall {
            receiver, method, args, ..
        } if method == "Some"
            && args.len() == 1
            && args[0].name.as_deref().is_none_or(|n| n == "value")
            && matches!(receiver.as_ref(), Expr::Identifier(r) if r == "Option") =>
        {
            Some(&args[0].value)
        }
        _ => None,
    }
}

pub(crate) fn has_narrow_integer_payload(declared: &simple_parser::ast::Type) -> bool {
    use simple_parser::ast::Type;
    match declared {
        Type::Capability { inner, .. } | Type::Optional(inner) | Type::Array { element: inner, .. } => {
            has_narrow_integer_payload(inner)
        }
        Type::Generic { name, args } if name == "Option" && args.len() == 1 => {
            has_narrow_integer_payload(&args[0])
        }
        Type::Function { ret: Some(ret), .. } => has_narrow_integer_payload(ret),
        Type::Simple(name) => matches!(name.as_str(), "i8" | "i16" | "i32" | "u8" | "u16" | "u32"),
        _ => false,
    }
}

pub(crate) fn block_tail_range_mismatch(
    declared: &simple_parser::ast::Type,
    block: &simple_parser::ast::Block,
) -> Option<String> {
    block
        .statements
        .last()
        .and_then(|stmt| stmt_tail_range_mismatch(declared, stmt))
}

fn block_return_stmts_range_mismatch(declared: &simple_parser::ast::Type, nodes: &[Node]) -> Option<String> {
    for node in nodes {
        match node {
            Node::Return(ret) => {
                if let Some(expr) = &ret.value {
                    if let Some(msg) = integer_literal_range_mismatch(declared, expr) {
                        return Some(msg);
                    }
                }
            }
            Node::If(if_stmt) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &if_stmt.then_block.statements) {
                    return Some(msg);
                }
                for (_, _, elif_block) in &if_stmt.elif_branches {
                    if let Some(msg) = block_return_stmts_range_mismatch(declared, &elif_block.statements) {
                        return Some(msg);
                    }
                }
                if let Some(else_block) = &if_stmt.else_block {
                    if let Some(msg) = block_return_stmts_range_mismatch(declared, &else_block.statements) {
                        return Some(msg);
                    }
                }
            }
            Node::Match(match_stmt) => {
                for arm in &match_stmt.arms {
                    if let Some(msg) = block_return_stmts_range_mismatch(declared, &arm.body.statements) {
                        return Some(msg);
                    }
                }
            }
            Node::While(w) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &w.body.statements) {
                    return Some(msg);
                }
            }
            Node::For(f) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &f.body.statements) {
                    return Some(msg);
                }
            }
            Node::Loop(l) => {
                if let Some(msg) = block_return_stmts_range_mismatch(declared, &l.body.statements) {
                    return Some(msg);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn stmt_tail_range_mismatch(declared: &simple_parser::ast::Type, stmt: &Node) -> Option<String> {
    match stmt {
        Node::Expression(expr) => integer_literal_range_mismatch(declared, expr),
        Node::If(if_stmt) => block_tail_range_mismatch(declared, &if_stmt.then_block)
            .or_else(|| {
                if_stmt
                    .elif_branches
                    .iter()
                    .find_map(|(_, _, blk)| block_tail_range_mismatch(declared, blk))
            })
            .or_else(|| {
                if_stmt
                    .else_block
                    .as_ref()
                    .and_then(|blk| block_tail_range_mismatch(declared, blk))
            }),
        Node::Match(match_stmt) => match_stmt
            .arms
            .iter()
            .find_map(|arm| block_tail_range_mismatch(declared, &arm.body)),
        _ => None,
    }
}

/// Check the literal before coercion erases its value. An explicit cast or
/// computed expression owns its conversion and is outside this rule.
pub(crate) fn integer_literal_range_mismatch(declared: &simple_parser::ast::Type, value: &simple_parser::ast::Expr) -> Option<String> {
    use simple_parser::ast::{Expr, Type, UnaryOp};
    use simple_parser::NumericSuffix;
    if let Type::Capability { inner, .. } = declared {
        return integer_literal_range_mismatch(inner, value);
    }
    match (declared, value) {
        (_, Expr::If { then_branch, else_branch, .. }) => {
            integer_literal_range_mismatch(declared, then_branch)
                .or_else(|| else_branch.as_deref().and_then(|e| integer_literal_range_mismatch(declared, e)))
        }
        (_, Expr::Match { arms, .. }) => arms
            .iter()
            .find_map(|arm| block_tail_range_mismatch(declared, &arm.body)),
        (_, Expr::DoBlock(nodes)) | (_, Expr::UnsafeBlock(nodes, _)) => {
            nodes.last().and_then(|stmt| stmt_tail_range_mismatch(declared, stmt))
        }
        (Type::Function { ret: Some(ret), .. }, Expr::Lambda { body, .. }) => {
            if let Expr::DoBlock(nodes) = body.as_ref() {
                if let Some(msg) = block_return_stmts_range_mismatch(ret, nodes) {
                    return Some(msg);
                }
            }
            integer_literal_range_mismatch(ret, body)
        }
        _ => {
            if let Some(inner) = unwrap_optional_type(declared) {
                let target = unwrap_some_literal_arg(value).unwrap_or(value);
                return integer_literal_range_mismatch(inner, target);
            }
            match (declared, value) {
                (Type::Array { element, .. }, Expr::Array(values) | Expr::VecLiteral(values))
                    if has_narrow_integer_payload(element) =>
                {
                    values.iter().find_map(|v| integer_literal_range_mismatch(element, v))
                }
                (Type::Array { element, .. }, Expr::ArrayRepeat { value, .. }) => {
                    integer_literal_range_mismatch(element, value)
                }
                (Type::Simple(name), _) => {
                    let (negative, atom) = match value {
                        Expr::Unary { op: UnaryOp::Neg, operand } => (true, operand.as_ref()),
                        other => (false, other),
                    };
                    let n = match atom {
                        Expr::Integer(n) => i128::from(*n),
                        Expr::TypedInteger(n, NumericSuffix::U64) => i128::from(*n as u64),
                        Expr::TypedInteger(_, NumericSuffix::Unit(_) | NumericSuffix::F32 | NumericSuffix::F64) => {
                            return None
                        }
                        Expr::TypedInteger(n, _) => i128::from(*n),
                        _ => return None,
                    };
                    let n = if negative { -n } else { n };
                    let fits = match name.as_str() {
                        "i8" => i8::try_from(n).is_ok(),
                        "i16" => i16::try_from(n).is_ok(),
                        "i32" => i32::try_from(n).is_ok(),
                        "u8" => u8::try_from(n).is_ok(),
                        "u16" => u16::try_from(n).is_ok(),
                        "u32" => u32::try_from(n).is_ok(),
                        _ => return None,
                    };
                    (!fits).then(|| {
                        format!(
                            "{} type mismatch: literal {n} is out of range for {name}",
                            crate::hir::LOWERING_TYPE_ERROR_TAG
                        )
                    })
                }
                _ => None,
            }
        }
    }
}

fn annotated_initializer(let_stmt: &simple_parser::ast::LetStmt) -> Option<(&simple_parser::ast::Type, &simple_parser::ast::Expr)> {
    use simple_parser::ast::Pattern;
    let ty = match (&let_stmt.ty, &let_stmt.pattern) {
        (Some(ty), _) => ty,
        (None, Pattern::Typed { ty, .. }) => ty,
        _ => return None,
    };
    Some((ty, let_stmt.value.as_ref()?))
}

pub(crate) fn check_declared_integer_literal(
    declared: Option<&simple_parser::ast::Type>,
    value: &simple_parser::ast::Expr,
) -> Result<(), String> {
    match declared.and_then(|ty| integer_literal_range_mismatch(ty, value)) {
        Some(message) => Err(message),
        None => Ok(()),
    }
}

pub(crate) fn let_integer_literal_range_mismatch(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    let (ty, value) = annotated_initializer(let_stmt)?;
    integer_literal_range_mismatch(ty, value)
}

pub(crate) fn interpreted_let_literal_mismatch(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    let_integer_literal_range_mismatch(let_stmt).or_else(|| let_literal_mismatch(let_stmt))
}

/// Static check shared by the interpreter and the HIR/JIT lowering (bug:
/// compiler_interpreter_integration_real_gaps_found_2026-09-06, gap 2):
/// a string literal initializer for a numeric or `bool` annotated binding
/// (`val x: i64 = "s"`) is a type error, not a value to be coerced.
pub fn let_literal_mismatch(let_stmt: &simple_parser::ast::LetStmt) -> Option<String> {
    use simple_parser::ast::{Expr, Type};
    let (Type::Simple(name), value) = annotated_initializer(let_stmt)? else { return None };
    let numeric_or_bool = matches!(
        name.as_str(),
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "bool"
    );
    match value {
        Expr::String(_) | Expr::FString { .. } | Expr::TypedString(..) if numeric_or_bool => Some(format!(
            "type mismatch: cannot initialize `{name}` binding with a text literal"
        )),
        _ => None,
    }
}
