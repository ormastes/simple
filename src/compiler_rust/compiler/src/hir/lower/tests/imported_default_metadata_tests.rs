use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::{HirExprKind, HirStmt, TypeId};
use crate::module_resolver::ModuleResolver;
use crate::test_helpers::create_test_project;
use simple_parser::Parser;
use std::fs;

#[test]
fn coverage_metadata_imported_defaults_and_aliases_keep_literals() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::create_dir_all(src.join("owner")).unwrap();
    fs::write(src.join("owner/defaults.spl"),
        "fn filters(enabled: bool, include: text = \"\", exclude: text = \"blocked\") -> text:\n    include + exclude\n").unwrap();
    fs::write(src.join("owner/shim.spl"), "export use owner.defaults.{filters}\n").unwrap();
    fs::write(src.join("owner/renamed.spl"), "export use owner.defaults.{filters as exposed_filters}\n").unwrap();
    for (import, called, local) in [
        ("use owner.defaults.{filters}", "filters", ""),
        ("use owner.defaults.{filters as imported_filters}", "imported_filters", "fn filters(enabled: bool, include: text = \"local\", exclude: text = \"only\") -> text:\n    include + exclude\n"),
        ("use owner.shim.{filters}", "filters", ""),
        ("use owner.shim.{filters as imported_filters}", "imported_filters", "fn filters(enabled: bool, include: text = \"local\", exclude: text = \"only\") -> text:\n    include + exclude\n"),
        ("use owner.renamed.{exposed_filters as imported_filters}", "imported_filters", "fn filters(enabled: bool, include: text = \"local\", exclude: text = \"only\") -> text:\n    include + exclude\nfn exposed_filters(enabled: bool, include: text = \"local\", exclude: text = \"only\") -> text:\n    include + exclude\n"),
    ] {
        let mut source = format!("{import}\n{local}\nfn omitted() -> text:\n    {called}(true)\nfn partial() -> text:\n    {called}(false, \"supplied\")\nfn explicit() -> text:\n    {called}(true, \"a\", \"b\")\n");
        let mut cases = vec![("omitted", ["", "blocked"]), ("partial", ["supplied", "blocked"]), ("explicit", ["a", "b"])];
        if !local.is_empty() {
            source.push_str("fn local_call() -> text:\n    filters(true)\n");
            cases.push(("local_call", ["local", "only"]));
        }
        let ast = Parser::new(&source).parse().expect("parse defaults fixture");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let lowerer = Lowerer::with_module_resolver(resolver, src.join("main.spl"));
        let module = lowerer.lower_module(&ast).expect("lower imported defaults");
        for (name, expected) in cases {
            let function = module.functions.iter().find(|f| f.name == name).unwrap();
            let call = function.body.iter().find_map(|stmt| match stmt {
                HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr),
                _ => None,
            }).unwrap();
            let HirExprKind::Call { args, .. } = &call.kind else { panic!("expected call: {call:?}") };
            assert_eq!(args.len(), 3, "{import}: {name}");
            for (arg, text) in args[1..].iter().zip(expected) {
                assert_eq!(arg.ty, TypeId::STRING);
                assert!(matches!(&arg.kind, HirExprKind::String(value) if value == text), "{import}: {name}: {arg:?}");
            }
        }
    }
}

fn call_args<'a>(module: &'a crate::hir::HirModule, name: &str) -> &'a [crate::hir::HirExpr] {
    let function = module.functions.iter().find(|f| f.name == name).expect(name);
    let expr = function.body.iter().find_map(|stmt| match stmt {
        HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr),
        _ => None,
    }).expect("call statement");
    let HirExprKind::Call { args, .. } = &expr.kind else { panic!("expected call: {expr:?}"); };
    args
}

#[test]
fn imported_defaults_literal_fstring_is_constant_but_interpolation_is_not() {
    let source = "fn fixed(x: text = \"plain\") -> text:\n    x\nfn dynamic(x: text = \"{caller}\") -> text:\n    x\nfn literal_call() -> text:\n    fixed()\nfn dynamic_call(caller: text) -> text:\n    dynamic()\n";
    let ast = Parser::new(source).parse().unwrap();
    let simple_parser::Node::Function(fixed) = &ast.items[0] else { panic!("function"); };
    assert!(matches!(&fixed.params[0].default,
        Some(simple_parser::Expr::FString { parts, .. })
        if parts.iter().all(|part| matches!(part, simple_parser::ast::FStringPart::Literal(_)))));
    // An interpolated default must never be lowered in the caller (it would
    // capture caller locals); omitting it is a compile error, never an
    // unfilled slot that native codegen pads with tagged nil.
    let err = crate::hir::lower(&ast).expect_err("non-constant omitted default must not lower");
    assert!(format!("{err}").contains("`dynamic` omits argument 1"), "{err}");
    let literal_only = Parser::new("fn fixed(x: text = \"plain\") -> text:\n    x\nfn literal_call() -> text:\n    fixed()\n").parse().unwrap();
    let module = crate::hir::lower(&literal_only).unwrap();
    let args = call_args(&module, "literal_call");
    assert_eq!(args.len(), 1);
    assert!(matches!(&args[0].kind, HirExprKind::String(s) if s == "plain"));
}

#[test]
fn imported_defaults_cached_facade_keeps_owner_identity() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("a.spl"), "fn f(x: text = \"owner-a\") -> text:\n    x\n").unwrap();
    fs::write(src.join("b.spl"), "fn f(x: text = \"owner-b\") -> text:\n    x\n").unwrap();
    fs::write(src.join("facade.spl"), "export use a.{f}\n").unwrap();
    let source = "use a.{f}\nuse b.{f as b_f}\nuse facade.{f as via}\nfn from_a() -> text:\n    f()\nfn from_b() -> text:\n    b_f()\nfn from_facade() -> text:\n    via()\n";
    let ast = Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let module = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).unwrap();
    for (name, expected) in [("from_a", "owner-a"), ("from_b", "owner-b"), ("from_facade", "owner-a")] {
        let args = call_args(&module, name);
        assert_eq!(args.len(), 1, "{name}");
        assert!(matches!(&args[0].kind, HirExprKind::String(s) if s == expected), "{name}: {args:?}");
    }
}

#[test]
fn imported_defaults_alias_in_consumer_does_not_overwrite_source_declaration() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("a.spl"), "fn f(x: text = \"F\") -> text:\n    x\nfn g(x: text = \"G\") -> text:\n    x\n").unwrap();
    fs::write(src.join("consumer.spl"), "use a.{f as g}\nfn h() -> text:\n    g()\n").unwrap();
    fs::write(src.join("facade.spl"), "export use a.{g}\n").unwrap();
    let source = "use a.{g}\nuse consumer.{h}\nuse facade.{g as via}\nfn probe() -> text:\n    via()\n";
    let ast = Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let module = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).unwrap();
    let args = call_args(&module, "probe");
    assert_eq!(args.len(), 1);
    assert!(matches!(&args[0].kind, HirExprKind::String(s) if s == "G"));
}

#[test]
fn imported_defaults_required_local_parameter_does_not_acquire_import_default() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("owner.spl"), "fn f(x: text = \"imported\") -> text:\n    x\n").unwrap();
    let source = "use owner.{f as imported_f}\nfn f(x: text) -> text:\n    x\nfn probe() -> text:\n    f()\nfn imported_probe() -> text:\n    imported_f()\n";
    let ast = Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let module = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).unwrap();
    assert!(call_args(&module, "probe").is_empty());
    let args = call_args(&module, "imported_probe");
    assert_eq!(args.len(), 1);
    assert!(matches!(&args[0].kind, HirExprKind::String(s) if s == "imported"));
}

#[test]
fn imported_defaults_do_not_attach_to_local_callable_or_named_call() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("owner.spl"), "fn f(x: bool, extra: text = \"owner\") -> text:\n    extra\n").unwrap();
    let source = "use owner.{f}\nfn local_call(f: fn(bool) -> text) -> text:\n    f(true)\nfn named_call() -> text:\n    f(x: true)\n";
    let ast = Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let module = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).unwrap();
    assert_eq!(call_args(&module, "local_call").len(), 1);
    // Named call to the imported fn: slot-mapped and its omitted default filled
    // (formerly left unfilled -> nil slot, bug jit_layout_run_full_with_ports_nil_receiver).
    let named = call_args(&module, "named_call");
    assert_eq!(named.len(), 2);
    assert!(matches!(&named[1].kind, HirExprKind::String(s) if s == "owner"));
}

#[test]
fn imported_defaults_flattened_functions_use_resolved_owner_symbol() {
    let mut ast = Parser::new("fn f(x: text = \"owner-a\") -> text:\n    x\nfn call_a() -> text:\n    f()\nfn f(x: text = \"owner-b\") -> text:\n    x\nfn call_b() -> text:\n    f()\n").parse().unwrap();
    for (index, node) in ast.items.iter_mut().enumerate() {
        if let simple_parser::Node::Function(function) = node {
            crate::interpreter::tag_function_module_owner(function, if index < 2 { "owner-a" } else { "owner-b" });
        }
    }
    let module = crate::hir::lower(&ast).unwrap();
    for (name, expected) in [("call_a", "owner-a"), ("call_b", "owner-b")] {
        let args = call_args(&module, name);
        assert_eq!(args.len(), 1, "{name}");
        assert!(matches!(&args[0].kind, HirExprKind::String(s) if s == expected), "{name}: {args:?}");
    }
}

fn method_call_args<'a>(module: &'a crate::hir::HirModule, name: &str) -> &'a [crate::hir::HirExpr] {
    let function = module.functions.iter().find(|f| f.name == name).expect(name);
    let expr = function.body.iter().find_map(|stmt| match stmt {
        HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr),
        _ => None,
    }).expect("call statement");
    let HirExprKind::MethodCall { args, .. } = &expr.kind else { panic!("expected method call: {expr:?}"); };
    args
}

#[test]
fn imported_method_defaults_fill_cross_module_method_calls() {
    // A method with a defaulted parameter declared in ANOTHER module (on the
    // class body and in a separate impl block) must have its omitted trailing
    // argument filled at the call site. Before, only same-module methods were
    // filled and the callee read an unset argument slot on the native lane.
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("owner.spl"),
        "class Table:\n    pub n: i64\n\n    fn body(x: i64, flag: bool = true) -> bool:\n        flag\n\nimpl Table:\n    fn split(x: i64, tag: text = \"dflt\") -> text:\n        tag\n").unwrap();
    Parser::new(&fs::read_to_string(src.join("owner.spl")).unwrap()).parse().expect("owner parses");
    let source = "use owner.{Table}\nfn from_class() -> bool:\n    Table(n: 1).body(1)\nfn from_impl() -> text:\n    Table(n: 1).split(1)\nfn explicit() -> bool:\n    Table(n: 1).body(1, false)\n";
    let ast = Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let module = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).unwrap();
    let body = method_call_args(&module, "from_class");
    assert_eq!(body.len(), 2, "{body:?}");
    assert!(matches!(&body[1].kind, HirExprKind::Bool(true)), "{body:?}");
    let split = method_call_args(&module, "from_impl");
    assert_eq!(split.len(), 2, "{split:?}");
    assert!(matches!(&split[1].kind, HirExprKind::String(s) if s == "dflt"), "{split:?}");
    let explicit = method_call_args(&module, "explicit");
    assert_eq!(explicit.len(), 2);
    assert!(matches!(&explicit[1].kind, HirExprKind::Bool(false)));
}

/// Cross-module omitted defaults of container / typed-literal shape are filled
/// at the call site for free functions AND imported class methods; a default
/// that cannot be materialised there is a compile error. Regression for the
/// stage3 `MirLowering.lower_module(hir, [], false)` SIGSEGV, whose omitted
/// `archive_trait_thunks: [MirFunction] = []` was padded with tagged nil.
#[test]
fn imported_container_and_typed_defaults_fill_and_non_constant_default_errors() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("owner.spl"), concat!(
        "class Lowering:\n    base: i64\n",
        "    me lower(x: i64, providers: [i64] = [], is_entry: bool = true, syms: [i64]? = nil, thunks: [i64] = [], k: i64 = 7) -> i64:\n        x\n",
        "fn fold(x: i64, items: [i64] = [], k: i64 = 7, flag: bool = true, limit: u64 = 16u64, seen: {text: bool} = {}, pair: (i64, i64) = (1, 2)) -> i64:\n    x\n",
        // A literal `val` is a call-site constant (const_default_callsite_tests);
        // one bound to a call is not.
        "fn base_limit() -> i64:\n    3\n",
        "val LIMIT = base_limit()\n",
        "fn needs_global(x: i64, limit: i64 = LIMIT) -> i64:\n    x\n",
    )).unwrap();
    let source = "use owner.{Lowering, fold}\nfn free_call() -> i64:\n    fold(1)\nfn method_call(low: Lowering) -> i64:\n    low.lower(2, [], false)\n";
    let ast = Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let module = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).unwrap();
    let args = call_args(&module, "free_call");
    assert_eq!(args.len(), 7, "{args:?}");
    assert!(matches!(&args[1].kind, HirExprKind::Array(items) if items.is_empty()), "{:?}", args[1]);
    assert!(matches!(&args[2].kind, HirExprKind::Integer(7)), "{:?}", args[2]);
    assert!(matches!(&args[3].kind, HirExprKind::Bool(true)), "{:?}", args[3]);

    let function = module.functions.iter().find(|f| f.name == "method_call").unwrap();
    let call = function.body.iter().find_map(|stmt| match stmt {
        HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr),
        _ => None,
    }).unwrap();
    let HirExprKind::MethodCall { args, .. } = &call.kind else { panic!("expected method call: {call:?}") };
    assert_eq!(args.len(), 6, "receiver excluded; every omitted default filled: {args:?}");
    assert!(matches!(&args[3].kind, HirExprKind::Nil), "{:?}", args[3]);
    assert!(matches!(&args[4].kind, HirExprKind::Array(items) if items.is_empty()), "{:?}", args[4]);
    assert!(matches!(&args[5].kind, HirExprKind::Integer(7)), "{:?}", args[5]);

    let bad = Parser::new("use owner.{needs_global}\nfn probe() -> i64:\n    needs_global(1)\n").parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let err = Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&bad)
        .expect_err("callee-module global default cannot be materialised in the caller");
    assert!(format!("{err}").contains("`needs_global` omits argument 2"), "{err}");
}

fn int_of(e: &crate::hir::HirExpr) -> i64 {
    match &e.kind { HirExprKind::Integer(v) => *v, other => panic!("expected int literal, got {other:?}") }
}

#[test]
fn named_call_maps_slots_and_fills_defaults() {
    // jit_layout_run_full_with_ports_nil_receiver: a call with named args used
    // to skip the default fill and pass source-order args, leaving omitted
    // slots as tagged nil (rc=139). Every slot must now be filled in
    // declared order.
    let head = "fn mk(a: i64, b: i64 = 1, c: i64 = 2, d: i64 = 3) -> i64:\n    a + b + c + d\n";
    let cases = [
        ("mk(10, c: 5)", [10, 1, 5, 3]),
        ("mk(10, d: 9, b: 7)", [10, 7, 2, 9]),
        ("mk(a: 4)", [4, 1, 2, 3]),
        ("mk(10, 20, d: 30)", [10, 20, 2, 30]),
        ("mk(1, b: 2, c: 3, d: 4)", [1, 2, 3, 4]),
    ];
    for (call, expected) in cases {
        let ast = Parser::new(&format!("{head}fn caller() -> i64:\n    {call}\n")).parse().unwrap();
        let module = crate::hir::lower(&ast).unwrap_or_else(|e| panic!("{call}: {e}"));
        let got: Vec<i64> = call_args(&module, "caller").iter().map(int_of).collect();
        assert_eq!(got, expected, "{call}");
    }
}

#[test]
fn named_call_to_variadic_fn_keeps_legacy_path() {
    let ast = Parser::new("fn tot(base: i64, rest: i64...) -> i64:
    base
fn caller() -> i64:
    tot(1, base: 2)
").parse().unwrap();
    // Must not be rejected with an arity error by named-arg binding.
    if let Err(e) = crate::hir::lower(&ast) {
        assert!(!format!("{e}").contains("beyond its arity"), "{e}");
    }
}

#[test]
fn named_call_errors_instead_of_nil_padding() {
    let head = "fn mk(a: i64, b: i64 = 1, c: text = \"{x}\") -> i64:\n    a + b\n";
    for (call, needle) in [
        ("mk(b: 2)", "omits required argument 1"),
        ("mk(1, zz: 2)", "unknown parameter `zz`"),
        ("mk(a: 1, a: 2)", "more than once"),
        ("mk(1, b: 2)", "omits argument 3 whose default is not a call-site constant"),
    ] {
        let ast = Parser::new(&format!("{head}fn caller() -> i64:\n    {call}\n")).parse().unwrap();
        let err = crate::hir::lower(&ast).expect_err(call);
        assert!(format!("{err}").contains(needle), "{call}: {err}");
    }
}

// lean_native_constructor_default_argument_2026_10_21: an imported callee
// whose default is a constructor call on an imported struct
// (`lim: Limits = Limits()`) used to be rejected at every omitting call site
// ("omits argument 2 whose default is not a call-site constant"). The caller
// may lower such a default only when the constructor name resolves, in the
// CALLER, to the very type the callee's parameter is declared with, and every
// constructor argument is itself a constant.
fn ctor_default_project(owner: &str, caller: &str) -> Result<crate::hir::HirModule, String> {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::create_dir_all(src.join("owner")).unwrap();
    fs::write(src.join("owner/limits.spl"), owner).unwrap();
    let ast = Parser::new(caller).parse().expect("parse caller");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let lowerer = Lowerer::with_module_resolver(resolver, src.join("main.spl"));
    lowerer.lower_module(&ast).map_err(|e| format!("{e}"))
}

const CTOR_OWNER: &str = "struct Limits:\n    depth: i64 = 128\n    nodes: i64 = 65536\n\nfn plan(name: text, lim: Limits = Limits()) -> i64:\n    lim.depth\n\nfn plan_named(name: text, lim: Limits = Limits(depth: 7)) -> i64:\n    lim.depth\n\nfn plan_dynamic(name: text, lim: Limits = Limits(depth: name.len())) -> i64:\n    lim.depth\n";

#[test]
fn imported_constructor_default_lowers_in_caller() {
    for caller in [
        "use owner.limits.{Limits, plan, plan_named}\nfn caller() -> i64:\n    plan(\"m\")\n".to_string(),
        "use owner.limits.{Limits, plan, plan_named}\nfn caller() -> i64:\n    plan_named(\"m\")\n".to_string(),
        "use owner.limits.{Limits, plan, plan_named}\nfn caller() -> i64:\n    plan(name: \"m\")\n".to_string(),
        // Unimported constructor type (`omitted.spl` / pre-workaround `lean_backend.spl`):
        // caller only imports `plan`, does not declare or import a conflicting `Limits`.
        "use owner.limits.{plan}\nfn caller() -> i64:\n    plan(\"m\")\n".to_string(),
        "use owner.limits.{plan_named}\nfn caller() -> i64:\n    plan_named(\"m\")\n".to_string(),
        "use owner.limits.{plan as p}\nfn caller() -> i64:\n    p(\"m\")\n".to_string(),
    ] {
        let module = ctor_default_project(CTOR_OWNER, &caller).unwrap_or_else(|e| panic!("{caller}: {e}"));
        let args = call_args(&module, "caller");
        assert_eq!(args.len(), 2, "{caller}");
        assert!(!matches!(args[1].kind, HirExprKind::Nil), "{caller}: {:?}", args[1]);
    }
}

/// A callee's default is judged as the CALLEE's module, not as a blanket
/// pass: a third module that may not construct `Vault` cannot launder a
/// forged instance through its parameter default.
#[test]
fn imported_default_cannot_launder_a_sealed_constructor_from_a_third_module() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::create_dir_all(src.join("vault")).unwrap();
    fs::create_dir_all(src.join("owner")).unwrap();
    fs::write(src.join("vault/provider.spl"), "pub struct Vault:\n    secret: i64\n").unwrap();
    fs::write(
        src.join("owner/limits.spl"),
        "use vault.provider.{Vault}\n\nfn launder(name: text, v: Vault = Vault(secret: 42)) -> i64:\n    1\n",
    )
    .unwrap();
    for caller in [
        "use vault.provider.{Vault}\nuse owner.limits.{launder}\nfn caller() -> i64:\n    launder(\"m\")\n",
        "use owner.limits.{launder}\nfn caller() -> i64:\n    launder(\"m\")\n",
    ] {
        let ast = Parser::new(caller).parse().expect("parse caller");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let err = Lowerer::with_module_resolver(resolver, src.join("main.spl"))
            .lower_module(&ast)
            .map(|_| ())
            .expect_err("laundered construction lowered");
        let err = format!("{err}");
        assert!(
            err.contains("aggregate constructor `Vault` is not visible from this module") || err.contains("omits argument 2"),
            "{caller}: {err}"
        );
    }
}

#[test]
fn constructor_default_with_nonconstant_args_or_unresolved_type_still_errors() {
    // Non-constant constructor argument: would capture callee parameters.
    let caller = "use owner.limits.{Limits, plan_dynamic}\nfn caller() -> i64:\n    plan_dynamic(\"m\")\n";
    let err = ctor_default_project(CTOR_OWNER, caller).expect_err("dynamic ctor arg");
    assert!(err.contains("omits argument 2"), "{err}");
    // Missing/unknown constructor type stays rejected.
    let owner_missing = "fn plan_missing(name: text, lim: i64 = MissingCtor()) -> i64:\n    lim\n";
    let caller = "use owner.limits.{plan_missing}\nfn caller() -> i64:\n    plan_missing(\"m\")\n";
    let err = ctor_default_project(owner_missing, caller).expect_err("missing ctor");
    assert!(err.contains("omits argument 2"), "{err}");
    // Caller's `Limits` is a DIFFERENT type than the callee's parameter type.
    let caller = "use owner.limits.{plan}\nstruct Limits:\n    depth: i64 = 1\nfn caller() -> i64:\n    plan(\"m\")\n";
    let err = ctor_default_project(CTOR_OWNER, caller).expect_err("shadowed ctor");
    assert!(err.contains("omits argument 2"), "{err}");
}

#[test]
fn constructor_default_with_same_named_unrelated_type_still_errors() {
    // The caller imports an UNRELATED `Limits` (directly, then via glob) next to
    // the callee's own `Limits`-typed default: not the same type, so the loud
    // diagnostic must stay (red before the module-identity check).
    for other_use in ["use other.types.{Limits}", "use other.types.*"] {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::create_dir_all(src.join("owner")).unwrap();
        fs::create_dir_all(src.join("other")).unwrap();
        fs::write(src.join("owner/limits.spl"), "struct Limits:\n    depth: i64 = 128\n\nfn plan(name: text, lim: Limits = Limits()) -> i64:\n    lim.depth\n").unwrap();
        fs::write(src.join("other/types.spl"), "struct Limits:\n    depth: i64 = 1\n").unwrap();
        let caller = format!("use owner.limits.{{plan}}\n{other_use}\nfn caller() -> i64:\n    plan(\"m\")\n");
        let ast = Parser::new(&caller).parse().expect("parse caller");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let lowerer = Lowerer::with_module_resolver(resolver, src.join("main.spl"));
        let err = lowerer.lower_module(&ast).expect_err(other_use);
        assert!(format!("{err}").contains("omits argument 2"), "{other_use}: {err}");
    }
}

fn flatten_binding_marker(importer: &str, local: &str, source_owner: &str, source_name: &str) -> simple_parser::ast::Node {
    use simple_parser::ast::{ConstStmt, Expr, Node, Visibility};
    use simple_parser::token::Span;
    Node::Const(ConstStmt {
        span: Span::new(0, 0, 0, 0),
        name: format!(
            "{}{}:{importer}{}:{local}{}:{source_owner}{}:{source_name}",
            crate::interpreter::FLATTEN_IMPORT_BINDING_MARKER_PREFIX,
            importer.len(),
            local.len(),
            source_owner.len(),
            source_name.len()
        ),
        ty: None,
        value: Expr::Nil,
        visibility: Visibility::Private,
        attributes: vec![],
    })
}

fn flatten_owned_items(source: &str, owner: &str) -> Vec<simple_parser::ast::Node> {
    use simple_parser::ast::{Attribute, Node};
    let mut items = Vec::new();
    for mut item in Parser::new(source).parse().expect("parse flattened").items {
        let attr = |span| Attribute {
            span,
            name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
            value: None,
            args: None,
            named_args: None,
        };
        match &mut item {
            Node::Function(f) => crate::interpreter::tag_function_module_owner(f, owner),
            Node::Struct(s) => {
                s.attributes.push(attr(s.span));
                for m in &mut s.methods {
                    crate::interpreter::tag_function_module_owner(m, owner);
                }
            }
            Node::Class(c) => {
                c.attributes.push(attr(c.span));
                for m in &mut c.methods {
                    crate::interpreter::tag_function_module_owner(m, owner);
                }
            }
            _ => {}
        }
        items.push(item);
    }
    items
}

#[test]
fn flattened_jit_constructor_default_lowers_with_imported_or_unimported_ctor_type() {
    for (case, extra_bindings) in [
        (
            "imported_ctor",
            vec![
                flatten_binding_marker("<entry>", "Limits", "policy.spl", "Limits"),
                flatten_binding_marker("<entry>", "plan", "policy.spl", "plan"),
            ],
        ),
        (
            "unimported_ctor_omitted_shape",
            vec![flatten_binding_marker("<entry>", "plan", "policy.spl", "plan")],
        ),
        (
            "glob_import",
            vec![flatten_binding_marker("<entry>", "*", "policy.spl", "*")],
        ),
    ] {
        let mut module = Parser::new("fn caller() -> i64:\n    plan(\"m\")\n")
            .parse()
            .expect("parse caller");
        module.items.extend(extra_bindings);
        module.items.extend(flatten_owned_items(CTOR_OWNER, "policy.spl"));
        let lowered = crate::hir::lower(&module).unwrap_or_else(|e| panic!("{case}: {e}"));
        let args = call_args(&lowered, "caller");
        assert_eq!(args.len(), 2, "{case}");
        assert!(!matches!(args[1].kind, HirExprKind::Nil), "{case}: {:?}", args[1]);
    }
}

#[test]
fn flattened_jit_constructor_default_isolates_colliding_and_rejects_shadowed_ctor() {
    // Same-named colliding `Limits` in an unrelated module that the caller does
    // NOT import must NOT block or mis-bind `policy.spl`'s `Limits()`.
    let unrelated = "struct Limits:\n    weight: i64 = 9\n";
    let mut module = Parser::new("fn caller() -> i64:\n    plan(\"m\")\n")
        .parse()
        .expect("parse caller");
    module.items.push(flatten_binding_marker("<entry>", "plan", "policy.spl", "plan"));
    module.items.extend(flatten_owned_items(unrelated, "unrelated.spl"));
    module.items.extend(flatten_owned_items(CTOR_OWNER, "policy.spl"));
    let lowered = crate::hir::lower(&module).expect("colliding unimported unrelated Limits must not poison callee default");
    let args = call_args(&lowered, "caller");
    assert_eq!(args.len(), 2);
    assert!(!matches!(args[1].kind, HirExprKind::Nil), "{:?}", args[1]);

    // Caller-local `struct Limits` must stay rejected.
    let mut shadowed = Parser::new("struct Limits:\n    depth: i64 = 1\n\nfn caller() -> i64:\n    plan(\"m\")\n")
        .parse()
        .expect("parse shadowed");
    shadowed.items.push(flatten_binding_marker("<entry>", "plan", "policy.spl", "plan"));
    shadowed.items.extend(flatten_owned_items(CTOR_OWNER, "policy.spl"));
    let err = crate::hir::lower(&shadowed).expect_err("flattened local Limits shadows callee");
    assert!(format!("{err}").contains("omits argument 2"), "{err}");

    // Caller selectively or glob-importing unrelated `Limits` must stay rejected.
    for other_binding in [
        flatten_binding_marker("<entry>", "Limits", "unrelated.spl", "Limits"),
        flatten_binding_marker("<entry>", "*", "unrelated.spl", "*"),
    ] {
        let mut conflicting = Parser::new("fn caller() -> i64:\n    plan(\"m\")\n")
            .parse()
            .expect("parse conflicting");
        conflicting.items.push(flatten_binding_marker("<entry>", "plan", "policy.spl", "plan"));
        conflicting.items.push(other_binding);
        conflicting.items.extend(flatten_owned_items(unrelated, "unrelated.spl"));
        conflicting.items.extend(flatten_owned_items(CTOR_OWNER, "policy.spl"));
        let err = crate::hir::lower(&conflicting).expect_err("flattened unrelated imported Limits must fail");
        assert!(format!("{err}").contains("omits argument 2"), "{err}");
    }
}

// seed_imported_method_const_default_rejected_2026-12-07: an imported METHOD
// whose default is a bare name of a scalar-literal `const` of its own module
// (`me finish(now_us: i64 = -1, max_bps: i64 = DEFAULT_BPS)`) was rejected at
// every omitting call site, while the same default on an imported free
// function was filled with the literal. Both now take the callee's literal.
const METHOD_CONST_OWNER: &str = "const DEFAULT_BPS: i64 = 500\nconst COMPUTED: i64 = 1 + 2\n\nfn summarize(total: i64, max_bps: i64 = DEFAULT_BPS) -> i64:\n    total + max_bps\n\nclass Tracker:\n    pub total: i64\n\n    me finish(now_us: i64 = -1, max_bps: i64 = DEFAULT_BPS) -> i64:\n        self.total + now_us + max_bps\n\n    fn computed(x: i64 = COMPUTED) -> i64:\n        x\n\n    fn shadowed(DEFAULT_BPS: i64 = 1, y: i64 = DEFAULT_BPS) -> i64:\n        y\n\nimpl Tracker:\n    fn from_impl(x: i64, max_bps: i64 = DEFAULT_BPS) -> i64:\n        max_bps\n";

fn method_const_project(caller: &str) -> Result<crate::hir::HirModule, String> {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(src.join("owner.spl"), METHOD_CONST_OWNER).unwrap();
    let ast = Parser::new(caller).parse().expect("parse caller");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).map_err(|e| format!("{e}"))
}

#[test]
fn imported_method_const_default_fills_callee_literal() {
    let module = method_const_project(
        "use owner.{Tracker, summarize}\nfn from_fn() -> i64:\n    summarize(1)\nfn from_class() -> i64:\n    Tracker(total: 1).finish()\nfn from_impl() -> i64:\n    Tracker(total: 1).from_impl(1)\nfn explicit() -> i64:\n    Tracker(total: 1).finish(7, 9)\n",
    )
    .unwrap();
    // The free-function lane already did this; it pins the expected value.
    assert_eq!(int_of(&call_args(&module, "from_fn")[1]), 500);
    let finish = method_call_args(&module, "from_class");
    assert_eq!(finish.len(), 2, "{finish:?}");
    assert_eq!(int_of(&finish[1]), 500);
    let from_impl = method_call_args(&module, "from_impl");
    assert_eq!(from_impl.len(), 2, "{from_impl:?}");
    assert_eq!(int_of(&from_impl[1]), 500);
    let explicit = method_call_args(&module, "explicit");
    assert_eq!((int_of(&explicit[0]), int_of(&explicit[1])), (7, 9));
}

#[test]
fn imported_method_non_literal_or_shadowed_const_default_still_errors() {
    for call in ["Tracker(total: 1).computed()", "Tracker(total: 1).shadowed(1)"] {
        let err = method_const_project(&format!("use owner.{{Tracker}}\nfn caller() -> i64:\n    {call}\n"))
            .expect_err(call);
        assert!(err.contains("whose default is not a call-site constant"), "{call}: {err}");
    }
}

fn const_default_project(files: &[(&str, &str)], caller: &str) -> Result<crate::hir::HirModule, String> {
    let dir = create_test_project();
    let src = dir.path().join("src");
    for (name, source) in files {
        Parser::new(source).parse().unwrap_or_else(|e| panic!("{name}: {e:?}"));
        fs::write(src.join(name), source).unwrap();
    }
    let ast = Parser::new(caller).parse().expect("parse caller");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    Lowerer::with_module_resolver(resolver, src.join("main.spl")).lower_module(&ast).map_err(|e| format!("{e}"))
}

/// Arguments of the first call statement of `name`, method or direct.
fn any_call_args<'a>(module: &'a crate::hir::HirModule, name: &str) -> &'a [crate::hir::HirExpr] {
    let function = module.functions.iter().find(|f| f.name == name).expect(name);
    let expr = function.body.iter().find_map(|stmt| match stmt {
        HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr),
        _ => None,
    }).expect("call statement");
    match &expr.kind {
        HirExprKind::MethodCall { args, .. } | HirExprKind::Call { args, .. } => args,
        other => panic!("expected a call: {other:?}"),
    }
}

fn tracker_owner(bps: i64) -> String {
    format!("const DEFAULT_BPS: i64 = {bps}\n\nclass Tracker:\n    pub total: i64\n\n    me finish(now_us: i64 = -1, max_bps: i64 = DEFAULT_BPS) -> i64:\n        self.total + now_us + max_bps\n\n    static fn make(total: i64 = DEFAULT_BPS) -> i64:\n        total\n")
}

#[test]
fn imported_method_const_default_takes_callee_literal_not_callers_const() {
    // The caller's own `DEFAULT_BPS` must not leak into the callee's default.
    let owner = tracker_owner(500);
    let module = const_default_project(
        &[("owner.spl", &owner)],
        "use owner.{Tracker}\nconst DEFAULT_BPS: i64 = 7\nfn caller() -> i64:\n    Tracker(total: 1).finish()\n",
    )
    .unwrap();
    let args = method_call_args(&module, "caller");
    assert_eq!(args.len(), 2, "{args:?}");
    assert_eq!(int_of(&args[1]), 500);
}

#[test]
fn imported_static_method_const_default_fills_callee_literal() {
    let owner = tracker_owner(500);
    let module = const_default_project(
        &[("owner.spl", &owner)],
        "use owner.{Tracker}\nfn caller() -> i64:\n    Tracker.make()\n",
    )
    .unwrap();
    let args = any_call_args(&module, "caller");
    assert_eq!(int_of(args.last().expect("filled default")), 500, "{args:?}");
}

#[test]
fn imported_method_default_shadowed_by_function_or_naming_imported_const_still_errors() {
    // A function of the const's name shadows it; a const the callee merely
    // imports is not resolved on this lane. Neither may be filled.
    let shadowed = "const LIMIT: i64 = 5\n\nfn LIMIT() -> i64:\n    9\n\nclass Tracker:\n    pub total: i64\n\n    fn capped(x: i64 = LIMIT) -> i64:\n        x\n";
    let imported = "use consts.{DEFAULT_BPS}\n\nclass Tracker:\n    pub total: i64\n\n    fn capped(x: i64 = DEFAULT_BPS) -> i64:\n        x\n";
    for (label, files) in [
        ("function shadows const", vec![("owner.spl", shadowed)]),
        ("callee imports const", vec![("consts.spl", "const DEFAULT_BPS: i64 = 500\n"), ("owner.spl", imported)]),
    ] {
        let err = const_default_project(&files, "use owner.{Tracker}\nfn caller() -> i64:\n    Tracker(total: 1).capped()\n")
            .expect_err(label);
        assert!(err.contains("whose default is not a call-site constant"), "{label}: {err}");
    }
}

#[test]
fn same_named_imported_types_with_different_const_defaults_fail_closed() {
    // Two files declare `Tracker.finish(.., max_bps = DEFAULT_BPS)` with
    // different consts. The row is keyed `Tracker.finish`, so there is no
    // single literal: an omitting call must be rejected, never filled with
    // whichever owner registered first.
    let (a, b, same) = (tracker_owner(500), tracker_owner(900), tracker_owner(500));
    let caller = "use a.{Tracker}\nuse b.{Tracker}\nfn caller() -> i64:\n    Tracker(total: 1).finish()\n";
    let err = const_default_project(&[("a.spl", &a), ("b.spl", &b)], caller).expect_err("ambiguous default");
    assert!(err.contains("`Tracker.finish` omits argument 2 whose default is not a call-site constant"), "{err}");
    // Explicit arguments are unaffected, and agreeing owners still fill.
    const_default_project(
        &[("a.spl", &a), ("b.spl", &b)],
        "use a.{Tracker}\nuse b.{Tracker}\nfn caller() -> i64:\n    Tracker(total: 1).finish(1, 2)\n",
    )
    .unwrap();
    let module = const_default_project(&[("a.spl", &a), ("b.spl", &same)], caller).unwrap();
    assert_eq!(int_of(&method_call_args(&module, "caller")[1]), 500);
}
