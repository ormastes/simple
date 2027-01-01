//! Duplicate `impl` method detection shared by the interpreter and the HIR/JIT
//! lowering (bug: compiler_interpreter_integration_real_gaps_found_2026-09-06,
//! gap 1). Two `impl T:` blocks that both define the same method with the same
//! signature used to compile and run silently, the call binding to whichever
//! definition registered last.

use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};

use simple_parser::ast::{Attribute, Expr, FunctionDef, Mutability, Node, Pattern, Type};
use simple_parser::token::Span;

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

fn flatten_owner_of(attributes: &[Attribute]) -> Option<&str> {
    attributes
        .iter()
        .find_map(|a| a.name.strip_prefix(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX))
}

fn is_conditional(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|a| a.name == "cfg" || a.name == "when")
}

/// `true` when both items are immutable values with one type and one literal.
fn is_same_literal_value(first: &Node, second: &Node) -> bool {
    let literal = |item: &Node| -> Option<String> {
        let (ty, value) = match item {
            Node::Let(d) if d.mutability == Mutability::Immutable => {
                let ty = match &d.pattern {
                    Pattern::Typed { ty, .. } => Some(ty),
                    _ => d.ty.as_ref(),
                };
                (ty, d.value.as_ref()?)
            }
            Node::Const(d) => (d.ty.as_ref(), &d.value),
            _ => return None,
        };
        matches!(
            value,
            Expr::Integer(_) | Expr::TypedInteger(..) | Expr::Float(_) | Expr::TypedFloat(..) | Expr::Bool(_) | Expr::String(_)
        )
        .then(|| format!("{ty:?} {value:?}"))
    };
    literal(first).is_some_and(|value| literal(second) == Some(value))
}

fn single_binding_name(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => Some(name.as_str()),
        Pattern::Typed { pattern, .. } => single_binding_name(pattern),
        _ => None,
    }
}

const SESSION_SOURCE_NAME: &str = "__simple_session_source";

/// The last line of a source that the REPL or a doctest puts together from the
/// inputs of one session: there a later input may declare a name again.
pub const SESSION_SOURCE_LINE: &str = "const __simple_session_source = nil\n";

/// Every second top-level struct, class, enum, trait, type alias or module-level
/// value of one name and kind in one module, rendered as one diagnostic.
///
/// Mirrors the pure-Simple frontend (`module_assembly.spl`), including its
/// wording and its rule that only declarations of the same kind collide.
/// - `_` and compiler-made names (`__simple_*` markers, `__generic_*`) are skipped.
/// - Declarations carrying `@cfg`/`@when` are skipped, as for functions.
/// - A REPL or doctest session ([`SESSION_SOURCE_LINE`]) is not checked.
/// - In a flattened unit only declarations of the same owner module are compared.
///   A module flattened twice repeats a declaration at the same span; that is not
///   a second declaration.
/// - An immutable value repeated with the same type and the same literal is a
///   warning here and an error in the pure-Simple frontend: the frozen copy of
///   `src/os/kernel/arch/x86_32/privilege_abi.spl` has one (`X86_32_KMAP_VA`),
///   already removed in simple-os. No program can tell the two apart.
pub fn find_duplicate_top_level_decl(items: &[Node]) -> Option<String> {
    use crate::interpreter::FLATTEN_GLOBAL_OWNER_MARKER_PREFIX;

    if matches!(items.last(), Some(Node::Const(c)) if c.name == SESSION_SOURCE_NAME) {
        return None;
    }
    const ENTRY: &str = "<entry>";
    let is_flattened = items
        .iter()
        .any(|item| matches!(item, Node::Const(c) if c.name.starts_with("__simple_flatten_")));
    let mut seen: HashMap<(&str, &str, &str), (Span, &Node)> = HashMap::new();
    let mut problems: Vec<String> = Vec::new();
    // Owner named by the marker directly before a flattened global.
    let mut global_owner: Option<&str> = None;
    for item in items {
        let marker_owner = global_owner.take();
        let (key_kind, label, name, span, owner) = match item {
            Node::Struct(d) if !is_conditional(&d.attributes) => {
                ("struct", "struct", d.name.as_str(), d.span, flatten_owner_of(&d.attributes))
            }
            Node::Class(d) if !is_conditional(&d.attributes) => {
                ("class", "class", d.name.as_str(), d.span, flatten_owner_of(&d.attributes))
            }
            Node::Enum(d) if !is_conditional(&d.attributes) => {
                ("enum", "enum", d.name.as_str(), d.span, flatten_owner_of(&d.attributes))
            }
            Node::TypeAlias(d) if !is_conditional(&d.attributes) => {
                ("type alias", "type alias", d.name.as_str(), d.span, flatten_owner_of(&d.attributes))
            }
            Node::Trait(d) => {
                // A trait has no attributes: its methods carry the owner, so the
                // module of a trait without methods is unknown once flattened.
                if d.methods.is_empty() && is_flattened {
                    continue;
                }
                let owner = d.methods.iter().find_map(|m| flatten_owner_of(&m.attributes));
                ("trait", "trait", d.name.as_str(), d.span, owner)
            }
            Node::Let(d) => {
                let Some(name) = single_binding_name(&d.pattern) else { continue };
                let label = if d.mutability == Mutability::Mutable {
                    "module-level var"
                } else {
                    "module-level val"
                };
                ("value", label, name, d.span, marker_owner)
            }
            Node::Const(d) => {
                if let Some(owner) = d.name.strip_prefix(FLATTEN_GLOBAL_OWNER_MARKER_PREFIX) {
                    global_owner = Some(owner);
                    continue;
                }
                if is_conditional(&d.attributes) {
                    continue;
                }
                ("value", "module-level const", d.name.as_str(), d.span, marker_owner)
            }
            Node::Static(d) if !is_conditional(&d.attributes) => {
                ("value", "module-level static", d.name.as_str(), d.span, marker_owner)
            }
            _ => continue,
        };
        if name == "_" || name.starts_with("__simple_") || name.starts_with("__generic_") {
            continue;
        }
        match seen.entry((owner.unwrap_or(ENTRY), key_kind, name)) {
            Entry::Vacant(slot) => {
                slot.insert((span, item));
            }
            Entry::Occupied(first) => {
                let (first_span, first_item) = *first.get();
                if first_span == span {
                    continue;
                }
                let message = format!(
                    "duplicate {label} `{name}`: defined at line {} and again at line {}",
                    first_span.line, span.line
                );
                if is_same_literal_value(first_item, item) {
                    eprintln!("warning: {message} with the same value; remove one");
                } else {
                    problems.push(message);
                }
            }
        }
    }
    (!problems.is_empty()).then(|| problems.join("; "))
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
        find_duplicate_impl_method, find_duplicate_top_level_decl, find_duplicate_top_level_function_with_level,
        find_unit_me_method,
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

    fn decl_check(src: &str) -> Option<String> {
        find_duplicate_top_level_decl(&Parser::new(src).parse().expect("fixture").items)
    }

    #[test]
    fn second_top_level_type_or_value_of_one_name_is_reported() {
        for (src, want) in [
            ("struct P:\n    a: i64\nstruct P:\n    a: i64\n    b: i64\n", "duplicate struct `P`: defined at line 1 and again at line 3"),
            ("class C:\n    a: i64\nclass C:\n    b: i64\n", "duplicate class `C`: defined at line 1 and again at line 3"),
            ("enum E:\n    A\nenum E:\n    B\n", "duplicate enum `E`: defined at line 1 and again at line 3"),
            ("trait T:\n    fn x() -> i64\ntrait T:\n    fn y() -> i64\n", "duplicate trait `T`: defined at line 1 and again at line 3"),
            ("type A = i64\ntype A = text\n", "duplicate type alias `A`: defined at line 1 and again at line 2"),
            ("val L: i64 = 1\nval L: i64 = 2\n", "duplicate module-level val `L`: defined at line 1 and again at line 2"),
            ("var N = 1\nvar N = 2\n", "duplicate module-level var `N`: defined at line 1 and again at line 2"),
            ("val M = 1\nvar M = 2\n", "duplicate module-level var `M`: defined at line 1 and again at line 2"),
            ("val W: i64 = 1\nval W: u32 = 1\n", "duplicate module-level val `W`: defined at line 1 and again at line 2"),
            ("var V = 1\nvar V = 1\n", "duplicate module-level var `V`: defined at line 1 and again at line 2"),
            ("const K = 1\nconst K = 2\n", "duplicate module-level const `K`: defined at line 1 and again at line 2"),
        ] {
            assert_eq!(decl_check(src).as_deref(), Some(want), "source: {src}");
        }
        let both = decl_check("struct P:\n    a: i64\nstruct P:\n    b: i64\nval L = 1\nval L = 2\n").unwrap();
        assert!(both.contains("`P`") && both.contains("`L`"), "got: {both}");
    }

    #[test]
    fn distinct_scopes_kinds_and_discards_are_not_duplicate_declarations() {
        for src in [
            "struct A:\n    x: i64\nstruct B:\n    x: i64\nval a = 1\nval b = 2\n",
            "val _ = 1\nval _ = 2\n",
            "val SAME: u32 = 0xFFBFF000\nval SAME: u32 = 0xFFBFF000\n",
            "var n = 1\nn = 2\nn = 3\n",
            "val x = 1\nfn f() -> i64:\n    val x = 2\n    val x = 3\n    x\n",
            "@cfg(x86_64)\nstruct P:\n    a: i64\n@cfg(not(x86_64))\nstruct P:\n    b: i64\n",
        ] {
            assert_eq!(decl_check(src), None, "source: {src}");
        }
    }

    #[test]
    fn flattened_declarations_are_compared_per_owner_module() {
        use crate::interpreter::{FLATTEN_GLOBAL_OWNER_MARKER_PREFIX, FLATTEN_MODULE_OWNER_ATTR_PREFIX};
        use simple_parser::ast::Node;
        let owned = |src: &str, owner: &str| -> Vec<Node> {
            let mut out = Vec::new();
            for mut item in Parser::new(src).parse().expect("fixture").items {
                match &mut item {
                    Node::Struct(d) => {
                        let attribute = simple_parser::ast::Attribute {
                            span: d.span,
                            name: format!("{FLATTEN_MODULE_OWNER_ATTR_PREFIX}{owner}"),
                            value: None,
                            args: None,
                            named_args: None,
                        };
                        d.attributes.push(attribute);
                    }
                    Node::Let(_) => {
                        let mut tag = Parser::new("const MARKER = nil\n").parse().expect("marker");
                        let Node::Const(c) = &mut tag.items[0] else { panic!("const") };
                        c.name = format!("{FLATTEN_GLOBAL_OWNER_MARKER_PREFIX}{owner}");
                        out.push(tag.items.remove(0));
                    }
                    _ => {}
                }
                out.push(item);
            }
            out
        };
        let decls = "struct P:\n    a: i64\nval L = 1\n";
        let shifted = "# moved\nstruct P:\n    a: i64\nval L = 1\n";
        let mut two_modules = owned(decls, "/a.spl");
        two_modules.extend(owned(shifted, "/b.spl"));
        two_modules.extend(Parser::new(shifted).parse().expect("entry").items);
        assert_eq!(find_duplicate_top_level_decl(&two_modules), None);

        let mut flattened_twice = owned(decls, "/a.spl");
        flattened_twice.extend(owned(decls, "/a.spl"));
        assert_eq!(find_duplicate_top_level_decl(&flattened_twice), None);

        let mut one_module = owned(decls, "/a.spl");
        let other_value = shifted.replace("val L = 1", "val L = 2");
        one_module.extend(owned(&other_value, "/a.spl"));
        let message = find_duplicate_top_level_decl(&one_module).expect("duplicate inside one owner");
        assert!(message.contains("struct `P`") && message.contains("val `L`"), "got: {message}");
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
