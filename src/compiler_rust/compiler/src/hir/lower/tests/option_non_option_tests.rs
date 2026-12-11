use simple_parser::Parser;

use super::parse_and_lower;

fn eval_source(source: &str) -> Result<i32, String> {
    let mut parser = Parser::new(source);
    let ast = parser.parse().map_err(|e| format!("parse error: {e:?}"))?;
    crate::interpreter::evaluate_module(&ast.items).map_err(|e| e.to_string())
}

fn lower_err(source: &str) -> String {
    match parse_and_lower(source) {
        Ok(_) => panic!("expected HIR lowering error, succeeded for:\n{source}"),
        Err(e) => e.to_string(),
    }
}

fn eval_err(source: &str) -> String {
    match eval_source(source) {
        Ok(code) => panic!("expected interpreter error, succeeded ({code}) for:\n{source}"),
        Err(e) => e,
    }
}

#[test]
fn hir_rejects_some_none_nil_patterns_on_non_option_scrutinees() {
    let cases = [
        "fn main() -> i64:\n    val x: i64 = 6\n    match x:\n        case Some(v): v\n        case _: 0\n",
        "fn main() -> i64:\n    val x: i64 = 6\n    match x:\n        case None: 1\n        case _: 0\n",
        "fn main() -> i64:\n    val x: i64 = 6\n    match x:\n        case Option.Some(v): v\n        case _: 0\n",
        "fn main() -> i64:\n    val x: i64 = 6\n    match x:\n        case nil: 1\n        case _: 0\n",
        "fn main() -> i64:\n    val x: i64 = 6\n    if val Some(j) = x:\n        return j\n    0\n",
        "fn main() -> i64:\n    var x: i64 = 6\n    while val Some(j) = x:\n        return j\n    0\n",
        "fn main() -> i64:\n    val s: text = \"hello\"\n    match s:\n        case Some(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val xs = [1, 2]\n    match xs:\n        case Some(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val pair = (1, 2)\n    match pair:\n        case Some(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val d = {\"a\": 1}\n    match d:\n        case Some(_): 1\n        case _: 0\n",
        "struct Pt:\n    x: i64\nfn main() -> i64:\n    val p = Pt(x: 1)\n    match p:\n        case Some(_): 1\n        case _: 0\n",
        "enum Color:\n    Red\n    Blue\nfn main() -> i64:\n    val c = Color.Red\n    match c:\n        case Some(_): 1\n        case _: 0\n",
        "enum Color:\n    Red\n    Blue\nfn main() -> i64:\n    val c = Color.Red\n    match c:\n        case nil: 1\n        case _: 0\n",
        "fn main() -> i64:\n    val r: Result<i64, text> = Ok(1)\n    match r:\n        case Some(v): v\n        case _: 0\n",
    ];
    for src in cases {
        let msg = lower_err(src);
        assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}` for:\n{src}");
    }
}

#[test]
fn hir_rejects_option_methods_and_unwrap_or_mismatches() {
    let cases = [
        "fn main() -> i64:\n    6.unwrap_or(-99)\n",
        "fn main() -> i64:\n    6.unwrap()\n",
        "fn main() -> i64:\n    6.expect(\"nope\")\n",
        "fn main() -> bool:\n    6.is_some()\n",
        "fn main() -> bool:\n    6.is_none()\n",
        "fn main() -> text:\n    \"hi\".unwrap_or(\"fallback\")\n",
        "fn main() -> i64:\n    val xs = [1, 2]\n    xs.unwrap_or([0])[0]\n",
        "struct Pt:\n    x: i64\nfn main() -> i64:\n    val p = Pt(x: 1)\n    p.unwrap_or(p).x\n",
        "fn main() -> bool:\n    val r: Result<i64, text> = Ok(1)\n    r.is_some()\n",
        "fn main() -> bool:\n    val r: Result<i64, text> = Ok(1)\n    r.is_none()\n",
        "fn main() -> i64:\n    val o: i64? = 42\n    o.unwrap_or(\"bad\")\n",
    ];
    for src in cases {
        let msg = lower_err(src);
        assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}` for:\n{src}");
    }
}

#[test]
fn hir_accepts_valid_option_custom_enum_array_and_generic_patterns() {
    let cases = [
        "fn main() -> i64:\n    val o: i64? = 42\n    o.unwrap_or(-99)\n",
        "fn main() -> i64:\n    val o: i64? = nil\n    match o:\n        case Some(v): v\n        case nil: -1\n",
        "fn main() -> i64:\n    val o: i64? = 42\n    if val Some(v) = o:\n        return v\n    0\n",
        "enum CustomOpt:\n    Some(i64)\n    None\nfn main() -> i64:\n    val c = CustomOpt.Some(7)\n    match c:\n        case Some(v): v\n        case None: 0\n",
        "fn main() -> i64:\n    val xs = [10, 20]\n    xs.pop().unwrap_or(0)\n",
        "fn dyn_check(o: Any) -> i64:\n    match o:\n        case Some(v): 1\n        case _: 5\n",
        "fn gen_check<T>(o: T) -> i64:\n    match o:\n        case Some(_): 1\n        case _: 0\n",
        "struct CustomWrap:\n    v: i64\n    fn unwrap_or(self, d: i64) -> i64:\n        self.v + d\nfn main() -> i64:\n    val w = CustomWrap(v: 3)\n    w.unwrap_or(4)\n",
        "fn main() -> i64:\n    val r = Ok(9)\n    r.unwrap_or(0)\n",
    ];
    for src in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("expected HIR pass, got `{e}` for:\n{src}"));
    }
}

#[test]
fn interpreter_rejects_option_patterns_and_methods_on_non_options() {
    let cases = [
        "fn main() -> i64:\n    match 6:\n        case Some(v): v\n        case _: 0\n",
        "fn main() -> i64:\n    6.unwrap_or(-99)\n",
        "fn main() -> i64:\n    if val Some(j) = 6:\n        return j\n    0\n",
        "fn main() -> i64:\n    match [1, 2]:\n        case Some(_): 1\n        case _: 0\n",
        "struct InterpPt:\n    x: i64\nfn main() -> i64:\n    val p = InterpPt(x: 1)\n    match p:\n        case Some(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val o: i64? = 42\n    o.unwrap_or(\"bad\")\n",
        "enum InterpColor:\n    Red\n    Blue\nfn main() -> i64:\n    val c = InterpColor.Red\n    match c:\n        case Some(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val r = Ok(1)\n    match r:\n        case Some(v): v\n        case _: 0\n",
        "fn main() -> bool:\n    val r = Ok(1)\n    r.is_some()\n",
    ];
    for src in cases {
        let msg = eval_err(src);
        assert!(msg.contains("SPL-PAT-001"), "unexpected interpreter error `{msg}` for:\n{src}");
    }
}

#[test]
fn interpreter_preserves_valid_option_custom_enum_and_dynamic_cases() {
    let opt_some = "\
fn main() -> i64:
    val w86_o: i64? = 42
    w86_o.unwrap_or(-99)
";
    assert_eq!(eval_source(opt_some).expect("valid i64? unwrap_or"), 42);

    let opt_nil = "\
fn main() -> i64:
    val w86_o: i64? = nil
    w86_o.unwrap_or(7)
";
    assert_eq!(eval_source(opt_nil).expect("valid nil unwrap_or"), 7);

    let custom_wrap = "\
struct W86Wrap:
    v: i64
    fn unwrap_or(self, d: i64) -> i64:
        self.v + d
fn main() -> i64:
    val w = W86Wrap(v: 5)
    w.unwrap_or(4)
";
    assert_eq!(eval_source(custom_wrap).expect("valid custom unwrap_or"), 9);

    let custom_enum = "\
enum W86Opt:
    Some(i64)
    None
fn main() -> i64:
    val c = W86Opt.Some(11)
    match c:
        case Some(v): v
        case None: 0
";
    assert_eq!(eval_source(custom_enum).expect("valid custom Some/None enum"), 11);

    let dynamic_fn = "\
fn w86_dyn(o) -> i64:
    match o:
        case Some(x): 1
        case _: 5
fn main() -> i64:
    w86_dyn(nil)
";
    assert_eq!(eval_source(dynamic_fn).expect("untyped dynamic fn"), 5);

    let array_pop = "\
fn main() -> i64:
    var xs = [12, 34]
    xs.pop().unwrap_or(0)
";
    assert_eq!(eval_source(array_pop).expect("array pop unwrap_or"), 34);
}

#[test]
fn enum_static_methods_returning_option_remain_allowed_while_variants_reject() {
    let valid_annotated = "\
enum W86Parse:
    IntLit
    StrLit
    static fn parse(s: text) -> W86Parse?:
        if s == \"int\":
            return Some(W86Parse.IntLit)
        if s == \"str\":
            return Some(W86Parse.StrLit)
        None
fn main() -> i64:
    var total = 0
    if val Some(tok) = W86Parse.parse(\"int\"):
        match tok:
            case W86Parse.IntLit: total = total + 1
            case _: total = total + 10
    match W86Parse.parse(\"none\"):
        case Some(_): total = total + 100
        case None: total = total + 2
    val unwrapped = W86Parse.parse(\"str\").unwrap()
    match unwrapped:
        case W86Parse.StrLit: total = total + 4
        case _: total = total + 100
    val defaulted = W86Parse.parse(\"none\").unwrap_or(W86Parse.IntLit)
    match defaulted:
        case W86Parse.IntLit: total = total + 8
        case _: total = total + 100
    if W86Parse.parse(\"int\").is_some():
        total = total + 16
    total
";
    assert!(parse_and_lower(valid_annotated).is_ok(), "annotated enum static Option method should lower");
    assert_eq!(eval_source(valid_annotated).expect("annotated enum static Option method eval"), 31);

    let valid_unannotated = "\
enum W86ParseU:
    IntLit
    StrLit
    static fn try_parse(s: text):
        if s == \"int\":
            return Some(W86ParseU.IntLit)
        None
fn main() -> i64:
    var total = 0
    if W86ParseU.try_parse(\"bad\").is_none():
        total = total + 1
    match W86ParseU.try_parse(\"int\").unwrap():
        case W86ParseU.IntLit: total = total + 2
        case _: total = total + 10
    total
";
    assert!(parse_and_lower(valid_unannotated).is_ok(), "unannotated enum static method returning Option should lower");
    assert_eq!(eval_source(valid_unannotated).expect("unannotated enum static method eval"), 3);

    let invalid_variant_cases = [
        "\
enum W86ParseV:
    IntLit
    StrLit
    static fn parse(s: text) -> W86ParseV?:
        None
fn main() -> i64:
    val v = W86ParseV.IntLit
    match v:
        case Some(_): 1
        case _: 0
",
        "\
enum W86ParseV:
    IntLit
    StrLit
    static fn parse(s: text) -> W86ParseV?:
        None
fn main() -> i64:
    val v = W86ParseV.IntLit.unwrap_or(W86ParseV.StrLit)
    0
",
    ];
    for src in invalid_variant_cases {
        let hir_msg = lower_err(src);
        assert!(hir_msg.contains("SPL-PAT-001"), "unexpected HIR diagnostic `{hir_msg}` for:\n{src}");
        let eval_msg = eval_err(src);
        assert!(eval_msg.contains("SPL-PAT-001"), "unexpected eval diagnostic `{eval_msg}` for:\n{src}");
    }
}

#[test]
fn array_and_dict_optional_accessors_preserve_optional_receiver_semantics() {
    let valid_combined = "\
fn main() -> i64:
    val nums: [i64] = [10, 20, 30]
    val words: [text] = [\"alpha\", \"beta\"]
    val flags: [bool] = [true, false]
    val d: Dict<text, i64> = {\"a\": 17}
    var sum = 0
    sum = sum + nums.at(0).unwrap()
    if words.at(0).unwrap() == \"alpha\":
        sum = sum + 1
    if flags.at(0).unwrap():
        sum = sum + 2
    sum = sum + nums.at(9).unwrap_or(4)
    if nums.at(1).is_some():
        sum = sum + 8
    sum = sum + nums.get(2).unwrap_or(0)
    sum = sum + nums.min().unwrap_or(0)
    sum = sum + nums.max().unwrap_or(0)
    sum = sum + d.get(\"a\").unwrap_or(0)
    sum = sum + d.get(\"missing\").unwrap_or(5)
    sum
";
    assert!(parse_and_lower(valid_combined).is_ok(), "array and dict optional accessors should lower cleanly");
    assert_eq!(eval_source(valid_combined).expect("array and dict optional accessors eval"), 117);

    let individual_hir_and_eval_cases = [
        ("fn main() -> i64:\n    val xs: [i64] = [7]\n    xs.at(0).unwrap()\n", 7),
        ("fn main() -> i64:\n    val ws: [text] = [\"ok\"]\n    if ws.at(0).unwrap() == \"ok\": 1 else: 0\n", 1),
        ("fn main() -> i64:\n    val fs: [bool] = [true]\n    if fs.at(0).unwrap(): 1 else: 0\n", 1),
        ("fn main() -> i64:\n    val xs: [i64] = []\n    xs.at(0).unwrap_or(9)\n", 9),
        ("fn main() -> i64:\n    val xs: [i64] = [5]\n    if xs.at(0).is_some(): 1 else: 0\n", 1),
        ("fn main() -> i64:\n    val xs: [i64] = []\n    if xs.at(0).is_none(): 1 else: 0\n", 1),
        ("fn main() -> i64:\n    val xs: [i64] = [12]\n    xs.get(0).unwrap_or(0)\n", 12),
        ("fn main() -> i64:\n    val xs: [i64] = [4, 9]\n    xs.min().unwrap_or(0)\n", 4),
        ("fn main() -> i64:\n    val xs: [i64] = [4, 9]\n    xs.max().unwrap_or(0)\n", 9),
        ("fn main() -> i64:\n    val d: Dict<text, i64> = {\"k\": 21}\n    d.get(\"k\").unwrap_or(0)\n", 21),
    ];
    for (src, expected) in individual_hir_and_eval_cases {
        assert!(parse_and_lower(src).is_ok(), "expected HIR lowering ok for:\n{src}");
        assert_eq!(eval_source(src).expect("expected eval ok"), expected, "for:\n{src}");
    }

    let non_optional_cases = [
        "fn main() -> i64:\n    val x: i64 = 1\n    x.unwrap_or(0)\n",
        "fn main() -> i64:\n    val xs: [i64] = [1, 2]\n    xs.len().unwrap_or(0)\n",
        "fn main() -> i64:\n    val x: i64 = 1\n    match x:\n        case Some(v): v\n        case _: 0\n",
    ];
    for src in non_optional_cases {
        let hir_msg = lower_err(src);
        assert!(hir_msg.contains("SPL-PAT-001"), "unexpected HIR diagnostic `{hir_msg}` for:\n{src}");
        let eval_msg = eval_err(src);
        assert!(eval_msg.contains("SPL-PAT-001"), "unexpected eval diagnostic `{eval_msg}` for:\n{src}");
    }
}

#[test]
fn array_min_max_option_validation_does_not_route_to_rt_unwrap_or_trap() {
    use crate::hir::{HirExpr, HirExprKind, HirStmt};

    fn body_tail_expr<'a>(module: &'a crate::hir::HirModule, fn_name: &str) -> &'a HirExpr {
        let func = module
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .expect("function in lowered module");
        match func.body.last().expect("tail stmt") {
            HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => expr,
            other => panic!("unexpected tail stmt: {other:?}"),
        }
    }

    let no_trap_cases = [
        "fn probe() -> i64:\n    [3, 9].min().unwrap()\n",
        "fn probe() -> i64:\n    [3, 9].max().unwrap()\n",
        "fn probe() -> f64:\n    [1.5, 2.5].min().unwrap()\n",
        "fn probe() -> text:\n    [\"a\", \"b\"].max().unwrap()\n",
    ];
    for src in no_trap_cases {
        let module = parse_and_lower(src).expect("array min/max unwrap must lower without SPL-PAT-001");
        let tail = body_tail_expr(&module, "probe");
        assert!(
            !matches!(&tail.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_unwrap_or_trap"),
            "min/max unwrap must not lower to rt_unwrap_or_trap for:\n{src}\ngot: {tail:?}"
        );
    }

    let slot_trap_cases = [
        "fn probe() -> text:\n    [\"a\", \"b\"].first().unwrap()\n",
        "fn probe() -> f64:\n    var xs = [1.5, 2.5]\n    xs.pop().unwrap()\n",
    ];
    for src in slot_trap_cases {
        let module = parse_and_lower(src).expect("slot-yielding first/pop unwrap must lower cleanly");
        let tail = body_tail_expr(&module, "probe");
        assert!(
            matches!(&tail.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_unwrap_or_trap"),
            "slot-yielding first/pop unwrap must keep lowering to rt_unwrap_or_trap for:\n{src}\ngot: {tail:?}"
        );
    }

    assert!(parse_and_lower("fn probe() -> i64:\n    [3, 9].first().unwrap()\n").is_ok());
    assert!(parse_and_lower("fn probe() -> i64:\n    var xs = [3, 9]\n    xs.pop().unwrap()\n").is_ok());

    let valid_defaults = [
        ("fn main() -> i64:\n    [3, 9].min().unwrap_or(0)\n", 3),
        ("fn main() -> i64:\n    [3, 9].max().unwrap_or(0)\n", 9),
    ];
    for (src, expected) in valid_defaults {
        assert!(parse_and_lower(src).is_ok(), "min/max unwrap_or(0) should lower:\n{src}");
        assert_eq!(eval_source(src).expect("min/max unwrap_or(0) eval"), expected);
    }

    let mismatch = "fn main() -> i64:\n    [3, 9].min().unwrap_or(\"bad\")\n";
    let hir_msg = lower_err(mismatch);
    assert!(hir_msg.contains("SPL-PAT-001"), "unexpected HIR diagnostic `{hir_msg}`");
}

#[test]
fn hir_option_shape_diagnostic_names_enclosing_function_line() {
    let msg = lower_err("\n\nfn probe() -> i64:\n    val x: i64 = 6\n    match x:\n        case Some(_): 1\n        case _: 0\n\nfn main() -> i64:\n    probe()\n");
    assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}`");
    assert!(msg.contains(":6:9"), "pattern diagnostic must carry line:column, got `{msg}`");
}

#[test]
fn hir_option_method_receiver_diagnostic_names_function_line() {
    let msg = lower_err("fn main() -> i64:\n    val x: i64 = 6\n    if x.is_some():\n        return 1\n    0\n");
    assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}`");
    assert!(msg.contains("in function at line 1"), "diagnostic must locate the function, got `{msg}`");
}

#[test]
fn hir_u8_array_into_i64_slot_diagnostic_is_located() {
    let msg = lower_err("fn take(xs: [i64]) -> i64:\n    0\nfn main() -> i64:\n    val b: [u8] = [1, 2]\n    take(b)\n");
    assert!(msg.contains("type mismatch"), "unexpected diagnostic `{msg}`");
    assert!(msg.contains("in function at line 3"), "diagnostic must locate the function, got `{msg}`");
}

/// The interpreter shape guard scopes bindings with an undo log: a name an
/// inner scope rebinds (for-loop pattern) must show its OUTER shape again
/// once that scope ends, in both directions.
#[test]
fn interpreter_shape_guard_restores_outer_binding_after_inner_scope() {
    let outer_option_restored = "\
fn main() -> i64:
    val o: i64? = 42
    var total = 0
    for o in [1, 2]:
        total = total + o
    total + o.unwrap_or(0)
";
    assert_eq!(eval_source(outer_option_restored).expect("outer Option visible after loop"), 45);

    let outer_scalar_restored = "\
fn main() -> i64:
    val n: i64 = 6
    val os: [i64?] = [Some(1)]
    var total = 0
    for n in os:
        total = total + n.unwrap_or(0)
    total + n.unwrap_or(0)
";
    let msg = eval_err(outer_scalar_restored);
    assert!(msg.contains("SPL-PAT-001"), "outer i64 must be checked again after the loop: `{msg}`");
}

/// Parse `source`, stamp each top-level `fn` with the owner the flattener
/// would give it (`owners[i]` for the i-th function; `None` = entry file),
/// and run the interpreter's SPL-PAT-001 pre-check over the flattened items.
fn flattened_shape_check(source: &str, owners: &[Option<&str>]) -> Option<String> {
    let mut parser = Parser::new(source);
    let mut ast = parser.parse().expect("parse failed");
    let mut owners = owners.iter();
    for item in ast.items.iter_mut() {
        if let simple_parser::ast::Node::Function(f) = item {
            if let Some(Some(owner)) = owners.next() {
                crate::interpreter::tag_function_module_owner(f, owner);
            }
        }
    }
    crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items)
}

// doc/08_tracking/bug/spl_pat001_cocompiled_fn_return_collision_gzip_validate_2026-12-05.md
// Two co-compiled modules both define `dec`; the caller's own `dec` returns
// an Option, a LATER-flattened foreign `dec` returns an array. The caller must
// be checked against its own module's definition, not the last one flattened.
#[test]
fn interp_shape_check_resolves_cocompiled_callee_by_caller_owner() {
    let src = "\
fn dec(x: [i64]) -> [i64]?:
    Some(x)
fn validate(x: [i64]) -> bool:
    dec(x).is_some()
fn dec(x: [i64]) -> [i64]:
    x
";
    let owners = [Some("mod_a.spl"), Some("mod_a.spl"), Some("mod_b.spl")];
    assert_eq!(flattened_shape_check(src, &owners), None);
}

#[test]
fn interp_shape_check_still_rejects_same_owner_non_option_callee() {
    // Negative: the caller's OWN `dec` returns an array, so `.is_some()` is a
    // real SPL-PAT-001 even though a foreign `dec` returns an Option.
    let src = "\
fn dec(x: [i64]) -> [i64]:
    x
fn validate(x: [i64]) -> bool:
    dec(x).is_some()
fn dec(x: [i64]) -> [i64]?:
    Some(x)
";
    let owners = [Some("mod_a.spl"), Some("mod_a.spl"), Some("mod_b.spl")];
    let msg = flattened_shape_check(src, &owners).expect("same-owner array callee must be rejected");
    assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}`");
}

#[test]
fn interp_shape_check_still_rejects_single_non_option_callee() {
    // Negative: one definition only (no collision) keeps the global lookup.
    let src = "\
fn dec(x: [i64]) -> [i64]:
    x
fn validate(x: [i64]) -> bool:
    dec(x).is_some()
";
    let owners = [Some("mod_b.spl"), Some("mod_a.spl")];
    let msg = flattened_shape_check(src, &owners).expect("array callee must be rejected");
    assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}`");
}

#[test]
fn interp_shape_check_agreeing_cocompiled_callees_resolve_globally() {
    // Negative: both co-compiled `dec` agree on `[i64]`, so a third module's
    // caller is still checked against that shape and rejected.
    let src = "\
fn dec(x: [i64]) -> [i64]:
    x
fn dec(x: [i64]) -> [i64]:
    x
fn validate(x: [i64]) -> bool:
    dec(x).is_some()
";
    let owners = [Some("mod_a.spl"), Some("mod_b.spl"), Some("mod_c.spl")];
    let msg = flattened_shape_check(src, &owners).expect("agreeing array callees must be rejected");
    assert!(msg.contains("SPL-PAT-001"), "unexpected diagnostic `{msg}`");
}

#[test]
fn spl_pat_001_location_names_defining_module_not_importer_file() {
    use std::path::PathBuf;

    let entry_path = PathBuf::from("src/app/entry_main.spl");
    let imported_owner = "src/app/imported_helpers.spl";
    let cases = [
        ("stmt Some", "fn bad_stmt_some(x: i64) -> i64:\n    match x:\n        case Some(v): v\n        case _: 0\n"),
        ("stmt nil", "fn bad_stmt_nil(x: i64) -> i64:\n    match x:\n        case nil: 1\n        case _: 0\n"),
        ("expr Some", "fn bad_expr_some(x: i64) -> i64:\n    val r = match x:\n        case Some(v): v\n        case _: 0\n    r\n"),
        ("expr nil", "fn bad_expr_nil(x: i64) -> i64:\n    val r = match x:\n        case nil: 1\n        case _: 0\n    r\n"),
    ];

    for (label, imported_src) in cases {
        let mut entry_ast = Parser::new("fn main() -> i64:\n    0\n").parse().expect("parse entry");
        let imported_ast = Parser::new(imported_src).parse().expect("parse imported");
        for mut item in imported_ast.items {
            if let simple_parser::ast::Node::Function(f) = &mut item {
                crate::interpreter::tag_function_module_owner(f, imported_owner);
            }
            entry_ast.items.push(item);
        }
        let resolver = crate::hir::lower::ModuleResolver::single_file(&entry_path);
        let err = crate::hir::lower::Lowerer::with_module_resolver(resolver, entry_path.clone())
            .lower_module(&entry_ast)
            .expect_err(&format!("{label}: must fail SPL-PAT-001"));
        let msg = err.to_string();
        assert!(msg.contains("SPL-PAT-001"), "{label}: expected SPL-PAT-001, got: {msg}");
        assert!(
            msg.contains(imported_owner),
            "{label}: expected defining module `{imported_owner}` in diagnostic, got: {msg}"
        );
        assert!(
            !msg.contains("entry_main.spl"),
            "{label}: diagnostic must not name importer `entry_main.spl`, got: {msg}"
        );
    }
}

#[test]
fn hir_rejects_unguarded_option_assign_to_non_optional_named_or_trait() {
    let cases = [
        (
            "struct local",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    slot = opt\n    slot.v\n",
        ),
        (
            "struct field",
            "struct Item:\n    v: i64\nclass Holder:\n    slot: Item\n    me put(opt: Item?):\n        self.slot = opt\n",
        ),
        (
            "enum local",
            "enum Kind:\n    A\n    B\nfn f(opt: Kind?) -> i64:\n    var slot = Kind.A\n    slot = opt\n    0\n",
        ),
        (
            "trait local",
            "trait Tag:\n    fn tag() -> i64\nclass Impl:\n    n: i64\n    fn tag() -> i64:\n        self.n\nfn f(opt: Tag?) -> i64:\n    var slot: Tag = Impl(n: 1)\n    slot = opt\n    slot.tag()\n",
        ),
        (
            "trait field from trait optional",
            "trait Tag:\n    fn tag() -> i64\nclass Impl:\n    n: i64\n    fn tag() -> i64:\n        self.n\nclass Box:\n    slot: Tag\n    me put(opt: Tag?):\n        self.slot = opt\n",
        ),
        (
            "trait field from struct optional",
            "trait Tag:\n    fn tag() -> i64\nclass Impl:\n    n: i64\n    fn tag() -> i64:\n        self.n\nclass Box:\n    slot: Tag\n    me put(opt: Impl?):\n        self.slot = opt\n",
        ),
    ];
    for (label, src) in cases {
        let msg = lower_err(src);
        assert!(
            msg.contains("E-OPTION-UNGUARDED-ASSIGN") && msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG),
            "{label}: expected E1003 E-OPTION-UNGUARDED-ASSIGN, got: {msg}"
        );
    }
}

#[test]
fn hir_accepts_guarded_and_optional_target_option_assignments() {
    let cases = [
        (
            "early return is_none struct",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    if opt.is_none():\n        return 0\n    slot = opt\n    slot.v\n",
        ),
        (
            "early return eq nil struct",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    if opt == nil:\n        return 0\n    slot = opt\n    slot.v\n",
        ),
        (
            "early return not exists enum",
            "enum Kind:\n    A\n    B\nfn f(opt: Kind?) -> i64:\n    var slot = Kind.A\n    if not opt.?:\n        return 0\n    slot = opt\n    1\n",
        ),
        (
            "early return is_none trait",
            "trait Tag:\n    fn tag() -> i64\nclass Impl:\n    n: i64\n    fn tag() -> i64:\n        self.n\nclass Box:\n    slot: Tag\n    me put(opt: Tag?) -> i64:\n        if opt.is_none():\n            return 0\n        self.slot = opt\n        self.slot.tag()\n",
        ),
        (
            "positive ne nil then branch",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    if opt != nil:\n        slot = opt\n    slot.v\n",
        ),
        (
            "positive is_some then branch",
            "trait Tag:\n    fn tag() -> i64\nclass Impl:\n    n: i64\n    fn tag() -> i64:\n        self.n\nfn f(opt: Tag?) -> i64:\n    var slot: Tag = Impl(n: 1)\n    if opt.is_some():\n        slot = opt\n    slot.tag()\n",
        ),
        (
            "negative is_none else branch",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    if opt.is_none():\n        return 0\n    else:\n        slot = opt\n    slot.v\n",
        ),
        (
            "optional target slot",
            "struct Item:\n    v: i64\nclass Box:\n    slot: Item?\n    me put(opt: Item?):\n        self.slot = opt\n",
        ),
        (
            "explicit unwrap",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    slot = opt.unwrap()\n    slot.v\n",
        ),
        (
            "if val binding",
            "struct Item:\n    v: i64\nfn f(opt: Item?) -> i64:\n    var slot = Item(v: 1)\n    if val v = opt:\n        slot = v\n    slot.v\n",
        ),
    ];
    for (label, src) in cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{label}: expected HIR pass, got: {e}"));
    }
    let mutable_var_src = "struct Item:\n    v: i64\nfn f(init: Item?) -> i64:\n    var opt = init\n    var slot = Item(v: 1)\n    slot = opt\n    slot.v\n";
    super::parse_and_lower_lenient(mutable_var_src)
        .unwrap_or_else(|e| panic!("mutable var optional source: expected lenient HIR pass, got: {e}"));
}

/// Locals of `function` in `source`, as `(name, is_struct_payload)`.
fn local_payload_views(source: &str, function: &str) -> Vec<(String, bool)> {
    let module = parse_and_lower(source).unwrap_or_else(|e| panic!("expected HIR pass, got: {e}\n{source}"));
    let function = module
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} exists"));
    function
        .locals
        .iter()
        .map(|local| {
            let is_struct = matches!(module.types.get(local.ty), Some(crate::hir::types::HirType::Struct { .. }));
            (local.name.clone(), is_struct)
        })
        .collect()
}

/// A presence guard narrows its Option subject to the payload inside the
/// guarded block. When the block's own value IS the subject (`if l.?: l else:
/// other()` as a match-arm value), narrowing typed the whole join -- and the
/// `val` it initialises -- as the payload struct while the sibling arm still
/// produced `P?`; `if val a = r` then read the Option box as a `P`. This is
/// the shape of `right_element` in the pure-Simple array-concat lowering, and
/// made the seed-built Stage 2 reject every typed `a.concat(b)`.
/// doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md
#[test]
fn presence_guard_keeps_option_view_when_guarded_block_yields_the_subject() {
    const PRELUDE: &str = "struct P:\n    kind: i64\n    span: i64\nfn other() -> P?:\n    Some(P(kind: 7, span: 9))\n";
    let yielding = [
        (
            "then-arm yields the subject",
            "fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.?: l else: other()\n        case _: other()\n    if val a = r:\n        return a.kind\n    0\n",
        ),
        (
            "nested tail if yields the subject",
            "fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.?:\n                if k > 0: l else: other()\n            else:\n                other()\n        case _: other()\n    if val a = r:\n        return a.kind\n    0\n",
        ),
        (
            "else-arm of an absence test yields the subject",
            "fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.is_none(): other() else: l\n        case _: other()\n    if val a = r:\n        return a.kind\n    0\n",
        ),
    ];
    for (label, body) in yielding {
        let locals = local_payload_views(&format!("{PRELUDE}{body}"), "pick");
        assert!(
            !locals.iter().any(|(name, is_struct)| name == "l" && *is_struct),
            "{label}: subject must not be narrowed to the payload: {locals:?}"
        );
        assert!(
            locals.iter().any(|(name, is_struct)| name == "r" && !*is_struct),
            "{label}: the joined value keeps its Option type: {locals:?}"
        );
    }

    // Non-vacuity: a guarded block that only reads through the subject is
    // still narrowed (the behaviour the guard exists for).
    let reading = "fn pick(l: P?, k: i64) -> i64:\n    if l.?:\n        return l.kind\n    0\n";
    let locals = local_payload_views(&format!("{PRELUDE}{reading}"), "pick");
    assert!(
        locals.iter().any(|(name, is_struct)| name == "l" && *is_struct),
        "field read under a presence guard still narrows: {locals:?}"
    );
}
