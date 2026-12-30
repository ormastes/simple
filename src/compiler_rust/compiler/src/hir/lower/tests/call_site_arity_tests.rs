use super::parse_and_lower_lenient;

#[test]
fn free_fn_rejects_too_few_and_too_many_args() {
    let err_few = parse_and_lower_lenient(
        "fn add(a: i64, b: i64) -> i64:\n    a + b\nfn main() -> i64:\n    add(1)\n",
    )
    .expect_err("expected too-few error");
    assert!(
        err_few.to_string().contains("requires argument(s) b"),
        "unexpected error: {err_few}"
    );

    let err_many = parse_and_lower_lenient(
        "fn add(a: i64, b: i64) -> i64:\n    a + b\nfn main() -> i64:\n    add(1, 2, 3)\n",
    )
    .expect_err("expected too-many error");
    assert!(
        err_many
            .to_string()
            .contains("accepts at most 2 argument(s), but 3 were provided"),
        "unexpected error: {err_many}"
    );
}

#[test]
fn free_fn_accepts_default_and_zero_param_calls() {
    parse_and_lower_lenient(
        "fn zero() -> i64:\n    42\nfn pair(a: i64, b: i64 = 10) -> i64:\n    a + b\nfn main() -> i64:\n    zero() + pair(1) + pair(1, 2)\n",
    )
    .expect("valid default and zero-param calls should lower");

    let err_zero = parse_and_lower_lenient(
        "fn zero() -> i64:\n    42\nfn main() -> i64:\n    zero(1)\n",
    )
    .expect_err("expected excess arg on zero-param fn");
    assert!(
        err_zero
            .to_string()
            .contains("accepts at most 0 argument(s), but 1 were provided"),
        "unexpected error: {err_zero}"
    );
}

#[test]
fn instance_method_checks_arity_and_respects_defaults_and_self() {
    let err_few = parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn m3(a: i64, b: i64, c: i64) -> i64:\n        self.base + c * 1000 + a * 10 + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    bx.m3(7, 8)\n",
    )
    .expect_err("expected method too-few error");
    assert!(
        err_few.to_string().contains("requires argument(s) c"),
        "unexpected error: {err_few}"
    );

    let err_many = parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn m3(a: i64, b: i64, c: i64) -> i64:\n        self.base + c * 1000 + a * 10 + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    bx.m3(7, 8, 9, 11)\n",
    )
    .expect_err("expected method too-many error");
    assert!(
        err_many
            .to_string()
            .contains("accepts at most 3 argument(s), but 4 were provided"),
        "unexpected error: {err_many}"
    );

    parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn add(a: i64, b: i64 = 5) -> i64:\n        self.base + a + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    bx.add(1) + bx.add(1, 2)\n",
    )
    .expect("valid method default calls should lower");

    parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn add(a: i64, b: i64 = 5) -> i64:\n        self.base + a + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    Box.add(bx, 1, 2)\n",
    )
    .expect("unbound instance method call with explicit self should lower");

    let err_unbound_many = parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn add(a: i64, b: i64 = 5) -> i64:\n        self.base + a + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    Box.add(bx, 1, 2, 3)\n",
    )
    .expect_err("unbound instance method call with too many args must fail");
    assert!(
        err_unbound_many
            .to_string()
            .contains("accepts at most 2 argument(s), but 3 were provided"),
        "unexpected error: {err_unbound_many}"
    );
}

#[test]
fn static_method_checks_arity_and_respects_defaults() {
    let err_few = parse_and_lower_lenient(
        "struct Util:\n    dummy: i64\nimpl Util:\n    static fn s3(a: i64, b: i64, c: i64) -> i64:\n        c * 1000 + a * 10 + b\nfn main() -> i64:\n    Util.s3(7, 8)\n",
    )
    .expect_err("expected static method too-few error");
    assert!(
        err_few.to_string().contains("requires argument(s) c"),
        "unexpected error: {err_few}"
    );

    let err_many = parse_and_lower_lenient(
        "struct Util:\n    dummy: i64\nimpl Util:\n    static fn s3(a: i64, b: i64, c: i64) -> i64:\n        c * 1000 + a * 10 + b\nfn main() -> i64:\n    Util.s3(7, 8, 9, 10)\n",
    )
    .expect_err("expected static method too-many error");
    assert!(
        err_many
            .to_string()
            .contains("accepts at most 3 argument(s), but 4 were provided"),
        "unexpected error: {err_many}"
    );

    parse_and_lower_lenient(
        "struct Util:\n    dummy: i64\nimpl Util:\n    static fn s2(a: i64, b: i64 = 10) -> i64:\n        a + b\nfn main() -> i64:\n    Util.s2(1) + Util.s2(1, 2)\n",
    )
    .expect("valid static method default calls should lower");
}

/// `use shared.{Shared as Core}` while another import reaches a class really
/// named `Core`: the importing file's `Core` must stay `Shared`
/// (bug=seed_import_alias_rebound_by_same_named_class_2026-12-22).
fn lower_with_aliased_core(main_body: &str, other_first: bool) -> Result<crate::hir::HirModule, String> {
    use crate::hir::lower::lowerer::Lowerer;
    use crate::module_resolver::ModuleResolver;

    // Several fixture trees are built on one thread; the probe cache would
    // answer for the previous one.
    crate::fs_probe::clear_fs_probe_cache();
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("core.spl"),
        "class Core:\n    blocks: i64\n\nimpl Core:\n    fn open(path: text) -> i64:\n        self.blocks\n\nfn core_limit() -> i64:\n    8\n",
    )
    .unwrap();
    std::fs::write(
        src.join("shared.spl"),
        "use core.{Core}\n\nclass Shared:\n    inner: Core\n    mounted: bool\n    next: i64\n\nimpl Shared:\n    fn open(path: text, flags: i64) -> i64:\n        self.next + flags\n",
    )
    .unwrap();
    std::fs::write(
        src.join("other.spl"),
        // A different import list than shared.spl's, so `Core` is loaded again.
        "use core.{Core, core_limit}\n\nfn blocks_of(c: Core) -> i64:\n    c.blocks\n",
    )
    .unwrap();
    let alias = "use shared.{Shared as Core}\n";
    let other = "use other.{blocks_of}\n";
    let source = if other_first {
        format!("{other}{alias}\n{main_body}")
    } else {
        format!("{alias}{other}\n{main_body}")
    };
    let main_path = src.join("main.spl");
    std::fs::write(&main_path, &source).unwrap();
    let ast = simple_parser::Parser::new(&source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
    Lowerer::with_module_resolver(resolver, main_path)
        .lower_module(&ast)
        .map_err(|e| e.to_string())
}

#[test]
fn aliased_import_keeps_its_class_when_a_same_named_class_is_also_imported() {
    for other_first in [false, true] {
        let module = lower_with_aliased_core("fn probe(d: Core) -> i64:\n    d.open(\"x\", 2) + d.next\n", other_first)
            .unwrap_or_else(|e| panic!("other_first={other_first}: {e}"));
        let probe = module.functions.iter().find(|f| f.name == "probe").unwrap();
        assert_eq!(
            module.types.get_type_name(probe.params[0].ty),
            Some("Shared"),
            "other_first={other_first}"
        );
        // `next` is the third field of Shared; Core has only one.
        let body = format!("{:?}", probe.body);
        assert!(body.contains("field_index: 2"), "other_first={other_first}: {body}");
    }
}

#[test]
fn aliased_import_still_checks_arity_against_its_own_class() {
    for other_first in [false, true] {
        let err = lower_with_aliased_core("fn probe(d: Core) -> i64:\n    d.open(\"x\")\n", other_first)
            .err()
            .expect("one argument is too few for Shared.open");
        assert!(err.contains("Shared.open") && err.contains("flags"), "other_first={other_first}: {err}");
    }
}

#[test]
fn inject_function_allows_omitting_injected_parameters_while_plain_fn_still_refuses() {
    parse_and_lower_lenient(
        "@inject\nfn create_service(config: i64) -> i64:\n    config\nfn main() -> i64:\n    create_service()\n",
    )
    .expect("@inject function call omitting injected parameter must pass HIR arity check");

    let err = parse_and_lower_lenient(
        "fn plain_service(config: i64) -> i64:\n    config\nfn main() -> i64:\n    plain_service()\n",
    )
    .expect_err("plain function omitting required parameter must still be refused");
    assert!(err.to_string().contains("requires argument(s) config"), "unexpected error: {err}");
}
