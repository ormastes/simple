//! An omitted argument whose default is a bare name of a `const` bound to a
//! scalar literal is filled with that literal, resolved in the CALLEE's module
//! scope (local, imported, re-exported, glob). Everything else stays rejected.

use crate::hir::lower::lowerer::Lowerer;
use crate::module_resolver::ModuleResolver;
use crate::test_helpers::create_test_project;
use simple_parser::ast::{ConstStmt, Expr, Node, Visibility};
use simple_parser::token::Span;
use simple_parser::Parser;
use std::fs;

const NOT_CONSTANT: &str = "whose default is not a call-site constant";

fn lower_text(source: &str) -> Result<String, String> {
    let ast = Parser::new(source).parse().expect("parse failed");
    crate::hir::lower(&ast).map(|hir| function_text(&hir, "caller")).map_err(|e| format!("{e}"))
}

fn function_text(hir: &crate::hir::HirModule, name: &str) -> String {
    let function = hir.functions.iter().find(|f| f.name == name).expect("caller function");
    format!("{function:?}")
}

fn marker(name: String) -> Node {
    Node::Const(ConstStmt {
        span: Span::new(0, 0, 0, 0),
        name,
        ty: None,
        value: Expr::Nil,
        visibility: Visibility::Private,
        attributes: vec![],
    })
}

fn binding(importer: &str, local: &str, source_owner: &str, source_name: &str) -> Node {
    marker(format!(
        "{}{}:{importer}{}:{local}{}:{source_owner}{}:{source_name}",
        crate::interpreter::FLATTEN_IMPORT_BINDING_MARKER_PREFIX,
        importer.len(),
        local.len(),
        source_owner.len(),
        source_name.len()
    ))
}

/// `source` as the module loader flattens it: functions carry the owner
/// attribute and every global is preceded by its owner marker.
fn flattened(source: &str, owner: &str) -> Vec<Node> {
    let mut out = Vec::new();
    for mut item in Parser::new(source).parse().expect("parse failed").items {
        match &mut item {
            Node::Function(function) => crate::interpreter::tag_function_module_owner(function, owner),
            Node::Const(_) | Node::Let(_) | Node::Static(_) => out.push(marker(format!(
                "{}{owner}",
                crate::interpreter::FLATTEN_GLOBAL_OWNER_MARKER_PREFIX
            ))),
            _ => {}
        }
        out.push(item);
    }
    out
}

/// Entry module declares its OWN `STATUS` and calls the imported `rejected`
/// with the defaulted argument omitted; `extra` wires the callee's scope.
fn lower_flattened(callee_source: &str, extra: Vec<Node>) -> Result<String, String> {
    let mut module = Parser::new(
        "const STATUS = \"caller_value\"\n\nfn caller() -> text:\n    rejected(\"why\")\n",
    )
    .parse()
    .expect("parse failed");
    module.items.push(binding("<entry>", "rejected", "callee.spl", "rejected"));
    module.items.extend(flattened(callee_source, "callee.spl"));
    module.items.extend(extra);
    crate::hir::lower(&module).map(|hir| function_text(&hir, "caller")).map_err(|e| format!("{e}"))
}

const CALLEE: &str = "fn rejected(reason: text, status: text = STATUS) -> text:\n    status\n";

fn assert_callee_value(result: Result<String, String>, case: &str) {
    let text = result.unwrap_or_else(|e| panic!("{case}: {e}"));
    assert!(text.contains("callee_value"), "{case}: callee's literal must be inlined: {text}");
    assert!(!text.contains("caller_value"), "{case}: caller's same-named const must not be used: {text}");
}

#[test]
fn local_literal_const_default_fills_positional_and_named_calls() {
    let head = "const DFLT = \"blocked\"\nconst COUNT: i64 = 7\n\n\
                fn mk(a: i64, b: i64 = COUNT, c: text = DFLT) -> i64:\n    a + b\n";
    for call in ["mk(1)", "mk(1, 2)", "mk(1, b: 2)", "mk(a: 1)"] {
        let text = lower_text(&format!("{head}fn caller() -> i64:\n    {call}\n")).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert!(text.contains("blocked"), "{call}: literal must be inlined: {text}");
    }
}

#[test]
fn non_constant_identifier_defaults_stay_rejected() {
    let cases = [
        // sibling parameter shadows the const
        "const SIB = \"x\"\nfn mk(SIB: text, c: text = SIB) -> text:\n    c\n",
        // const bound to a call
        "fn f() -> text:\n    \"v\"\nconst NONLIT = f()\nfn mk(a: text, c: text = NONLIT) -> text:\n    c\n",
        // mutable module global
        "var MUT = \"x\"\nfn mk(a: text, c: text = MUT) -> text:\n    c\n",
        // annotation disagrees with the literal's natural type
        "const WIDE: f64 = 1\nfn mk(a: text, c: f64 = WIDE) -> text:\n    a\n",
        // container const
        "const LIST = [1, 2]\nfn mk(a: text, c: [i64] = LIST) -> text:\n    a\n",
        // call default
        "fn f() -> text:\n    \"v\"\nfn mk(a: text, c: text = f()) -> text:\n    c\n",
        // undeclared name
        "fn mk(a: text, c: text = NOWHERE) -> text:\n    c\n",
    ];
    for head in cases {
        let err = lower_text(&format!("{head}fn caller() -> text:\n    mk(\"a\")\n")).expect_err(head);
        assert!(err.contains(NOT_CONSTANT), "{head}: {err}");
    }
}

#[test]
fn imported_const_default_resolves_in_callee_scope() {
    let defs = || flattened("const STATUS = \"callee_value\"\n", "defs.spl");

    // callee declares the const itself
    let own = format!("const STATUS = \"callee_value\"\n\n{CALLEE}");
    assert_callee_value(lower_flattened(&own, vec![]), "callee-local");

    // `use defs.{STATUS}`
    let mut extra = vec![binding("callee.spl", "STATUS", "defs.spl", "STATUS")];
    extra.extend(defs());
    assert_callee_value(lower_flattened(CALLEE, extra), "selective import");

    // `use defs.{STATUS as ...}` under another source name
    let mut extra = vec![binding("callee.spl", "STATUS", "defs.spl", "RAW_STATUS")];
    extra.extend(flattened("const RAW_STATUS = \"callee_value\"\n", "defs.spl"));
    assert_callee_value(lower_flattened(CALLEE, extra), "aliased import");

    // `use facade.{STATUS}` where facade does `export use defs.{STATUS}`
    let mut extra = vec![
        binding("callee.spl", "STATUS", "facade.spl", "STATUS"),
        binding("facade.spl", "STATUS", "defs.spl", "STATUS"),
    ];
    extra.extend(defs());
    assert_callee_value(lower_flattened(CALLEE, extra), "re-export");

    // `use defs.*`
    let mut extra = vec![binding("callee.spl", "*", "defs.spl", "*")];
    extra.extend(defs());
    assert_callee_value(lower_flattened(CALLEE, extra), "glob import");
}

#[test]
fn unresolvable_imported_const_default_stays_rejected() {
    // The callee neither declares nor imports STATUS: the caller's own
    // same-named const must NOT be picked up.
    let err = lower_flattened(CALLEE, vec![]).expect_err("no callee-scope const");
    assert!(err.contains(NOT_CONSTANT), "{err}");

    // Two glob sources both provide it: ambiguous.
    let mut extra = vec![
        binding("callee.spl", "*", "defs.spl", "*"),
        binding("callee.spl", "*", "other.spl", "*"),
    ];
    extra.extend(flattened("const STATUS = \"callee_value\"\n", "defs.spl"));
    extra.extend(flattened("const STATUS = \"other_value\"\n", "other.spl"));
    let err = lower_flattened(CALLEE, extra).expect_err("ambiguous glob");
    assert!(err.contains(NOT_CONSTANT), "{err}");

    // The import names a mutable global, not a literal const.
    let mut extra = vec![binding("callee.spl", "STATUS", "defs.spl", "STATUS")];
    extra.extend(flattened("var STATUS = \"callee_value\"\n", "defs.spl"));
    let err = lower_flattened(CALLEE, extra).expect_err("imported var");
    assert!(err.contains(NOT_CONSTANT), "{err}");
}

/// A module-level initializer of an IMPORTED module is lowered under that
/// module's owner, so its own selective import picks the definition among
/// co-compiled same-named functions (it is not the entry file's code).
fn lower_imported_global_initializer(user_imports: bool) -> Result<String, String> {
    let mut module = Parser::new("fn caller() -> i64:\n    get_counter()\n").parse().expect("parse failed");
    module.items.push(binding("<entry>", "get_counter", "user.spl", "get_counter"));
    if user_imports {
        module.items.push(binding("user.spl", "mk_counter", "atom_a.spl", "mk_counter"));
    }
    module.items.extend(flattened(
        "val COUNTER = mk_counter(0)\n\nfn get_counter() -> i64:\n    COUNTER\n",
        "user.spl",
    ));
    module.items.extend(flattened("fn mk_counter(v: i64) -> i64:\n    v + 100\n", "atom_a.spl"));
    module.items.extend(flattened("fn mk_counter(v: i64) -> i64:\n    v + 200\n", "atom_b.spl"));
    crate::hir::lower(&module)
        .map(|hir| function_text(&hir, "__module_init_dynamic"))
        .map_err(|e| format!("{e}"))
}

#[test]
fn imported_module_global_initializer_resolves_calls_through_its_owner() {
    let init = lower_imported_global_initializer(true).unwrap_or_else(|e| panic!("{e}"));
    let other = crate::interpreter::flatten_owner_mangled_name("atom_b.spl", "mk_counter");
    assert!(init.contains("mk_counter"), "initializer must call mk_counter: {init}");
    assert!(!init.contains(&other), "initializer must not call atom_b's definition: {init}");

    // Without the owner's import the call is genuinely ambiguous, and the
    // diagnostic names the owning module, not the entry file.
    let err = lower_imported_global_initializer(false).expect_err("no import");
    assert!(err.contains("ambiguous call to `mk_counter`"), "{err}");
    assert!(err.contains("`user.spl` neither"), "{err}");
}

#[test]
fn glob_import_does_not_collide_public_fn_with_cross_dir_private_helper() {
    let tmp = tempfile::tempdir().unwrap();
    let shared_dir = tmp.path().join("shared");
    let contract_dir = tmp.path().join("contracts");
    std::fs::create_dir_all(&shared_dir).unwrap();
    std::fs::create_dir_all(&contract_dir).unwrap();

    let pub_path = shared_dir.join("cfg_pub.spl");
    let priv_path = contract_dir.join("cfg_priv.spl");
    let caller_path = shared_dir.join("query.spl");
    let pub_src = "pub fn cfg_text(x: i64) -> i64:\n    x + 1\n";
    let priv_src = "fn cfg_text(x: i64) -> i64:\n    x + 2\n";
    let caller_src = "pub fn run_query(x: i64) -> i64:\n    cfg_text(x)\n";

    let pub_ast = Parser::new(pub_src).parse().unwrap();
    let priv_ast = Parser::new(priv_src).parse().unwrap();
    crate::interpreter::interpreter_module::register_module_private_fns(&pub_path, &pub_ast.items);
    crate::interpreter::interpreter_module::register_module_private_fns(&priv_path, &priv_ast.items);

    let pub_owner = crate::interpreter::normalize_path_key(&pub_path).to_string_lossy().into_owned();
    let priv_owner = crate::interpreter::normalize_path_key(&priv_path).to_string_lossy().into_owned();
    let caller_owner = crate::interpreter::normalize_path_key(&caller_path).to_string_lossy().into_owned();

    let mut module = Parser::new("fn main() -> i64:\n    run_query(1)\n").parse().unwrap();
    module.items.push(binding("<entry>", "run_query", &caller_owner, "run_query"));
    module.items.push(binding(&caller_owner, "*", &pub_owner, "*"));
    module.items.push(binding(&caller_owner, "*", &priv_owner, "*"));
    module.items.extend(flattened(caller_src, &caller_owner));
    module.items.extend(flattened(pub_src, &pub_owner));
    module.items.extend(flattened(priv_src, &priv_owner));

    let hir = crate::hir::lower(&module).expect("cross-dir private fn must not collide with pub glob export");
    let run_query = hir
        .functions
        .iter()
        .find(|f| f.name.ends_with("run_query"))
        .expect("run_query lowered");
    let priv_mangled = crate::interpreter::flatten_owner_mangled_name(&priv_owner, "cfg_text");
    assert!(!format!("{run_query:?}").contains(&priv_mangled));
}

/// An omitted parameter whose default is a unit enum variant (`Kind.On` or
/// `Kind::On`) is a call-site constant: positional, named, and method calls
/// fill it with the variant. (seed_native_build_per_file_compile_minutes_windows_2026-11-23:
/// `test_db_compat.spl` omitting `baseline_eligible: TestBaselineEligibility = TestBaselineEligibility.Eligible`.)
#[test]
fn unit_enum_variant_default_fills_omitted_argument() {
    let head = "enum Kind:\n    On\n    Off\n\n\
                fn mk(a: i64, k: Kind = Kind.Off, p: Kind = Kind::On) -> i64:\n    a\n";
    for call in ["mk(1)", "mk(1, Kind.On)", "mk(1, p: Kind.Off)", "mk(a: 1)"] {
        let text = lower_text(&format!("{head}fn caller() -> i64:\n    {call}\n")).unwrap_or_else(|e| panic!("{call}: {e}"));
        assert!(text.contains("Kind::"), "{call}: variant must be filled: {text}");
    }
    let method = "enum Kind:\n    On\n    Off\n\nclass Db:\n    n: i64\n    me add(a: i64, k: Kind = Kind.Off):\n        self.n = a\n\n\
                  fn caller() -> i64:\n    var d = Db(n: 0)\n    d.add(1)\n    d.n\n";
    let text = lower_text(method).unwrap_or_else(|e| panic!("method: {e}"));
    assert!(text.contains("Kind::Off"), "method: variant must be filled: {text}");
}

#[test]
fn unknown_or_payload_enum_variant_default_stays_rejected() {
    let cases = [
        "enum Kind:\n    On\n    Off\n\nfn mk(a: text, k: Kind = Kind.Missing) -> text:\n    a\n",
        "enum Kind:\n    On\n    Wrap(i64)\n\nfn mk(a: text, k: Kind = Kind.Wrap) -> text:\n    a\n",
        "fn mk(a: text, k: text = Nowhere.Thing) -> text:\n    a\n",
    ];
    for head in cases {
        let err = lower_text(&format!("{head}fn caller() -> text:\n    mk(\"a\")\n")).expect_err(head);
        assert!(err.contains(NOT_CONSTANT), "{head}: {err}");
    }
}

/// Caller body HIR for `call` (spans excluded), with `head` declaring `mk`.
fn caller_body(head: &str, ret: &str, call: &str) -> String {
    let text = lower_text(&format!("{head}fn caller() -> {ret}:\n    {call}\n")).unwrap_or_else(|e| panic!("{call}: {e}"));
    let start = text.find("body:").expect("body field");
    let end = text[start..].find(", visibility:").expect("visibility field") + start;
    text[start..end].to_string()
}

/// A module-level `val` bound to a scalar literal is as constant as a
/// `const`: an omitting call is filled exactly as if the literal had been
/// passed explicitly. An integer annotation other than `i64` keeps its type:
/// the slot is filled like the typed literal `268435456u64`
/// (`read_only_file_view_open_v1`'s `address_space_budget: u64 =
/// FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1`, with
/// `val FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1: u64 = 268435456`).
#[test]
fn typed_and_untyped_val_literal_defaults_fill_like_explicit_argument() {
    let cases = [
        ("val B: u64 = 268435456\n", "u64", "268435456u64"),
        ("val B = 7\n", "i64", "7"),
        ("val B: i64 = 7\n", "i64", "7"),
        ("val B: i32 = 7\n", "i32", "7i32"),
        ("val B: u8 = 255\n", "u8", "255u8"),
        ("val B: text = \"blocked\"\n", "text", "\"blocked\""),
        ("const B: u64 = 5\n", "u64", "5u64"),
    ];
    for (decl, ty, literal) in cases {
        let head = format!("{decl}\nfn mk(a: i64, b: {ty} = B) -> {ty}:\n    b\n");
        let explicit = caller_body(&head, ty, &format!("mk(1, {literal})"));
        for call in ["mk(1)", "mk(a: 1)"] {
            let filled = caller_body(&head, ty, call);
            assert_eq!(filled, explicit, "{decl} {call}: filled default must lower like the explicit argument");
        }
    }
}

#[test]
fn imported_val_literal_default_resolves_in_callee_scope() {
    for decl in ["val STATUS = \"callee_value\"\n", "val STATUS: text = \"callee_value\"\n"] {
        let own = format!("{decl}\n{CALLEE}");
        assert_callee_value(lower_flattened(&own, vec![]), decl);

        let mut extra = vec![binding("callee.spl", "STATUS", "defs.spl", "STATUS")];
        extra.extend(flattened(decl, "defs.spl"));
        assert_callee_value(lower_flattened(CALLEE, extra), decl);
    }
}

#[test]
fn non_literal_or_ill_typed_val_defaults_stay_rejected() {
    // Out of range for the annotation: since 786339ffa65 (PR #16373, todo 1147)
    // the module `val` declaration itself is an E1003 range error, so the
    // program is rejected before the call site is reached.
    let out_of_range = "val B: u8 = 300\nfn mk(a: text, c: u8 = B) -> text:\n    a\n";
    let err = lower_text(&format!("{out_of_range}fn caller() -> text:\n    mk(\"a\")\n")).expect_err(out_of_range);
    assert!(err.contains("E1003") && err.contains("literal 300 is out of range for u8"), "{out_of_range}: {err}");
    let cases = [
        // a negative literal under any annotation (unary minus is not inlined)
        "val B: u64 = -1\nfn mk(a: text, c: u64 = B) -> text:\n    a\n",
        "val B: i32 = -5\nfn mk(a: text, c: i32 = B) -> text:\n    a\n",
        // annotation disagrees with the literal's kind
        "val B: f64 = 1\nfn mk(a: text, c: f64 = B) -> text:\n    a\n",
        // bound to a call
        "fn f() -> i64:\n    1\nval B = f()\nfn mk(a: text, c: i64 = B) -> text:\n    a\n",
        // declared twice by the same module
        "val B = 1\nval B = 2\nfn mk(a: text, c: i64 = B) -> text:\n    a\n",
        // mutable, typed
        "var B: u64 = 1\nfn mk(a: text, c: u64 = B) -> text:\n    a\n",
    ];
    for head in cases {
        let err = lower_text(&format!("{head}fn caller() -> text:\n    mk(\"a\")\n")).expect_err(head);
        assert!(err.contains(NOT_CONSTANT), "{head}: {err}");
    }
}

#[test]
fn module_resolver_imported_val_default_resolves_across_modules() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::create_dir_all(src.join("lib")).unwrap();
    fs::write(
        src.join("lib/consts.spl"),
        "val FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1: u64 = 268435456\nexport FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1\n",
    )
    .unwrap();
    fs::write(
        src.join("lib/facade.spl"),
        "export use lib.consts.{FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1}\n",
    )
    .unwrap();
    fs::write(
        src.join("lib/provider.spl"),
        "use lib.facade.{FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1}\n\
         fn open_view(x: i64, address_space_budget: u64 = FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1) -> u64:\n    address_space_budget\n",
    )
    .unwrap();
    let source = "use lib.provider.{open_view}\nfn caller_pos() -> u64:\n    open_view(1)\nfn caller_named() -> u64:\n    open_view(x: 1)\n";
    let ast = Parser::new(source).parse().expect("parse caller");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let hir = Lowerer::with_module_resolver(resolver, src.join("main.spl"))
        .lower_module(&ast)
        .expect("imported val default must resolve through ModuleResolver import_loader lane");
    let pos_text = function_text(&hir, "caller_pos");
    let named_text = function_text(&hir, "caller_named");
    assert!(pos_text.contains("268435456"), "positional call must inline u64 default: {pos_text}");
    assert!(named_text.contains("268435456"), "named call must inline u64 default: {named_text}");
}

#[test]
fn module_resolver_imported_val_default_rejects_ambiguous_glob_and_non_literal() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::create_dir_all(src.join("lib")).unwrap();
    fs::write(src.join("lib/a.spl"), "val SHARED_B: u64 = 11\nexport SHARED_B\n").unwrap();
    fs::write(src.join("lib/b.spl"), "val SHARED_B: u64 = 22\nexport SHARED_B\n").unwrap();
    fs::write(
        src.join("lib/nonlit.spl"),
        "fn mk() -> u64:\n    9\nval BAD_B: u64 = mk()\nexport mk, BAD_B\n",
    )
    .unwrap();
    fs::write(
        src.join("lib/ambig_provider.spl"),
        "use lib.a.*\nuse lib.b.*\nfn open_view(x: i64, b: u64 = SHARED_B) -> u64:\n    b\n",
    )
    .unwrap();
    fs::write(
        src.join("lib/nonlit_provider.spl"),
        "use lib.nonlit.{BAD_B}\nfn open_bad(x: i64, b: u64 = BAD_B) -> u64:\n    b\n",
    )
    .unwrap();
    for (label, source) in [
        ("ambiguous glob const", "use lib.ambig_provider.{open_view}\nfn caller() -> u64:\n    open_view(1)\n"),
        ("imported non-literal val", "use lib.nonlit_provider.{open_bad}\nfn caller() -> u64:\n    open_bad(1)\n"),
    ] {
        let ast = Parser::new(source).parse().expect("parse");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let err = Lowerer::with_module_resolver(resolver, src.join("main.spl"))
            .lower_module(&ast)
            .expect_err(label);
        let msg = format!("{err}");
        assert!(msg.contains(NOT_CONSTANT), "{label}: {msg}");
    }
}
