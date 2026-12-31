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
        "fn main() -> i64:\n    var xs = [10, 20]\n    xs.pop().unwrap_or(0)\n",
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
        ("fn probe() -> text:\n    [\"a\", \"b\"].first().unwrap()\n", false),
        ("fn probe() -> f64:\n    var xs = [1.5, 2.5]\n    xs.pop().unwrap()\n", true),
    ];
    for (src, is_float_inline_unwrap) in slot_trap_cases {
        let module = parse_and_lower(src).expect("slot-yielding first/pop unwrap must lower cleanly");
        let tail = body_tail_expr(&module, "probe");
        let lowered_to_checked_trap = if is_float_inline_unwrap {
            // Float-optional accessors lower `.unwrap()` to a single-evaluated
            // `LetIn` guarding `rt_unwrap_or_self` with `rt_is_some` and
            // trapping on `else` via `rt_unwrap_or_trap(Nil)` so
            // `float_option_inline` eliminates per-call heap boxes.
            matches!(
                &tail.kind,
                HirExprKind::LetIn { body, .. }
                    if matches!(
                        &body.kind,
                        HirExprKind::If {
                            condition,
                            then_branch,
                            else_branch: Some(else_branch),
                        } if matches!(&condition.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_is_some")
                            && matches!(&then_branch.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_unwrap_or_self")
                            && matches!(&else_branch.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_unwrap_or_trap")
                    )
            )
        } else {
            matches!(&tail.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_unwrap_or_trap")
        };
        assert!(
            lowered_to_checked_trap,
            "slot-yielding first/pop unwrap must keep lowering to checked rt_unwrap_or_trap for:\n{src}\ngot: {tail:?}"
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
        (
            "val alias of unguarded local",
            "struct Item:\n    v: i64\nclass Box:\n    slot: Item\n    me put(opt: Item?):\n        val a = opt\n        self.slot = a\n",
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
            "elif-chain else val alias of is_none-guarded local",
            "struct Item:\n    v: i64\nclass Box:\n    slot: Item\n    me put(opt: Item?, k: i64):\n        val active = opt\n        if active.is_none():\n            pass\n        elif k == 1:\n            val a = active\n            self.slot = a\n        elif k == 2:\n            pass\n        else:\n            val b = active\n            self.slot = b\n",
        ),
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

/// Shape of a type for the presence-guard tests: `P`, `Opt(P)`, `[Opt(P)]`,
/// `(Opt(P), i64)`.
fn type_shape(module: &crate::hir::HirModule, ty: crate::hir::TypeId) -> String {
    use crate::hir::types::HirType;
    if let Some(inner) = module.types.optional_inner(ty) {
        return format!("Opt({})", type_shape(module, inner));
    }
    match module.types.get(ty) {
        Some(HirType::Struct { name, .. }) => name.clone(),
        Some(HirType::Enum { name, .. }) if name == "Option" => "Opt(?)".to_string(),
        Some(HirType::Array { element, .. }) => format!("[{}]", type_shape(module, *element)),
        Some(HirType::Tuple(items)) => {
            let items: Vec<String> = items.iter().map(|item| type_shape(module, *item)).collect();
            format!("({})", items.join(", "))
        }
        Some(HirType::Int { .. }) => "i64".to_string(),
        other => format!("{other:?}"),
    }
}

/// `(module, function)` for a lowered source.
fn lowered_function(source: &str, function: &str) -> (crate::hir::HirModule, crate::hir::HirFunction) {
    let module = parse_and_lower(source).unwrap_or_else(|e| panic!("expected HIR pass, got: {e}\n{source}"));
    let found = module
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("function {function} exists"))
        .clone();
    (module, found)
}

/// Type shape of local `name` (the last slot of that name) in `function`.
fn local_shape(source: &str, function: &str, name: &str) -> String {
    let (module, function) = lowered_function(source, function);
    let local = function
        .locals
        .iter()
        .rev()
        .find(|local| local.name == name)
        .unwrap_or_else(|| panic!("local {name} exists"));
    type_shape(&module, local.ty)
}

/// Type shape of the first bare local (`HirExpr { kind: Local(N), .. }`) that
/// follows `marker` in the body's HIR dump.
fn local_shape_after(source: &str, function: &str, marker: &str) -> String {
    let (module, function) = lowered_function(source, function);
    let dump = format!("{:?}", function.body);
    let needle = "HirExpr { kind: Local(";
    let from = dump
        .find(marker)
        .unwrap_or_else(|| panic!("`{marker}` not in HIR of {source}:\n{dump}"))
        + marker.len();
    let start = from
        + dump[from..]
            .find(needle)
            .unwrap_or_else(|| panic!("no local after `{marker}` in HIR of {source}:\n{dump}"))
        + needle.len();
    let digits: String = dump[start..].chars().take_while(|c| c.is_ascii_digit()).collect();
    let index: usize = digits.parse().expect("local index");
    let slots: Vec<_> = function.params.iter().chain(function.locals.iter()).collect();
    type_shape(&module, slots[index].ty)
}

const GUARD_PRELUDE: &str = "struct P:\n    kind: i64\n    span: i64\nfn other() -> P?:\n    Some(P(kind: 7, span: 9))\nfn take(x: P?) -> i64:\n    if val a = x:\n        return a.kind\n    0\nfn use_p(x: P) -> i64:\n    x.kind\n";

/// A presence guard narrows its subject for reads THROUGH it only. Used as a
/// bare value the name is still the Option: an aggregate element, a `Some(..)`
/// payload, a returned value or an argument is typed from it, and typing that
/// slot with the payload disagreed with every sibling still holding `P?`
/// (`if l.?: [l] else: [other()]` joined as `[P]` over a boxed `Some`).
/// doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md
#[test]
fn presence_guard_value_uses_of_the_subject_keep_the_option_type() {
    let joined = |then_value: &str, else_value: &str| {
        format!(
            "{GUARD_PRELUDE}fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.?: {then_value} else: {else_value}\n        case _: {else_value}\n    0\n"
        )
    };
    for (label, then_value, else_value, expected) in [
        ("array element", "[l]", "[other()]", "[Opt(P)]"),
        ("tuple element", "(l, 1)", "(other(), 1)", "(Opt(P), i64)"),
    ] {
        assert_eq!(local_shape(&joined(then_value, else_value), "pick", "r"), expected, "{label}");
    }

    let some = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        val r = Some(l)\n        return 1\n    0\n");
    assert_eq!(local_shape_after(&some, "pick", "Global(\"Some\")"), "Opt(P)", "Some payload");

    // The else arm of an absence test is guarded the same way.
    let absent_else = format!(
        "{GUARD_PRELUDE}fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.is_none(): [other()] else: [l]\n        case _: [other()]\n    0\n"
    );
    assert_eq!(local_shape(&absent_else, "pick", "r"), "[Opt(P)]", "absence else arm");

    // After a diverging absence guard the rest of the block is guarded too.
    let after_guard = format!(
        "{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.is_none():\n        return 0\n    val r = [l]\n    val k = l.kind\n    k\n"
    );
    assert_eq!(local_shape(&after_guard, "pick", "r"), "[Opt(P)]", "after a diverging absence guard");

    // A read through the subject and a yield of it in one block.
    let mixed = format!(
        "{GUARD_PRELUDE}fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.?:\n                val z = l.kind\n                l\n            else:\n                other()\n        case _: other()\n    0\n"
    );
    assert_eq!(local_shape(&mixed, "pick", "r"), "Opt(P)", "mixed read + yield");
    let mixed_aggregate = format!(
        "{GUARD_PRELUDE}fn pick(l: P?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.?:\n                val z = l.kind\n                (l, z)\n            else:\n                (other(), 0)\n        case _: (other(), 0)\n    0\n"
    );
    assert_eq!(local_shape(&mixed_aggregate, "pick", "r"), "(Opt(P), i64)", "mixed read + aggregate yield");
    assert_eq!(local_shape(&mixed_aggregate, "pick", "l"), "P", "the field read still goes through the payload");

    // `return l` from a `-> P?` function and `take(l)` into a `P?` parameter
    // hand over the Option, not the payload shadow.
    let returned = format!("{GUARD_PRELUDE}fn pick(l: P?) -> P?:\n    if l.?:\n        return l\n    other()\n");
    assert_eq!(local_shape_after(&returned, "pick", "Return(Some("), "Opt(P)", "return into P?");
    let passed = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        return take(l)\n    0\n");
    assert_eq!(local_shape_after(&passed, "pick", "Global(\"take\")"), "Opt(P)", "argument for a P? parameter");
}

/// Slots that declare the payload still receive it.
#[test]
fn presence_guard_typed_payload_slots_still_receive_the_payload() {
    let returned = format!("{GUARD_PRELUDE}fn pick(l: P?, d: P) -> P:\n    if l.?:\n        return l\n    d\n");
    assert_eq!(local_shape_after(&returned, "pick", "Return(Some("), "P", "return into P");
    let passed = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        return use_p(l)\n    0\n");
    assert_eq!(local_shape_after(&passed, "pick", "Global(\"use_p\")"), "P", "argument for a P parameter");
    let typed_array = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        val a: [P] = [l]\n        return a.len()\n    0\n");
    assert_eq!(local_shape(&typed_array, "pick", "a"), "[P]", "typed array literal");
    let alias = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        val a = l\n        return a.kind\n    0\n");
    assert_eq!(local_shape(&alias, "pick", "a"), "P", "bare alias inherits the narrowing");
    let optional_let = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        val a: P? = l\n        return take(a)\n    0\n");
    assert_eq!(local_shape(&optional_let, "pick", "a"), "Opt(P)", "declared optional let");
}

/// Type shapes of the implicit return values of `function`: the body's tail
/// expression, through tail `if`/`else` arms.
fn tail_value_shapes(source: &str, function: &str) -> Vec<String> {
    fn walk(module: &crate::hir::HirModule, body: &[crate::hir::HirStmt], out: &mut Vec<String>) {
        match body.last() {
            Some(crate::hir::HirStmt::Expr(expr)) => out.push(type_shape(module, expr.ty)),
            Some(crate::hir::HirStmt::If { then_block, else_block, .. }) => {
                walk(module, then_block, out);
                if let Some(else_block) = else_block {
                    walk(module, else_block, out);
                }
            }
            other => out.push(format!("{other:?}")),
        }
    }
    let (module, function) = lowered_function(source, function);
    let mut out = Vec::new();
    walk(&module, &function.body, &mut out);
    out
}

/// A presence-guarded name that is the implicit return value of a `-> P`
/// function is written into the return slot, so it is the payload: `fn h(l:
/// P?, d: P) -> P: if l.?: l else: d` returned the Option box as a `P`
/// (`h(Some(P(7, 8)), d).kind` read the box header), because the tail-value
/// rule that keeps the Option view for an untyped join also switched the
/// narrowing off here.
/// doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md
#[test]
fn presence_guard_tail_value_of_a_payload_returning_function_is_the_payload() {
    let cases = [
        ("inline if/else on a parameter", "fn pick(l: P?, d: P) -> P:\n    if l.?: l else: d\n", 2),
        ("block if/else on a parameter", "fn pick(l: P?, d: P) -> P:\n    if l.?:\n        l\n    else:\n        d\n", 2),
        ("local alias", "fn pick(l: P?, d: P) -> P:\n    val m = l\n    if m.?: m else: d\n", 2),
        ("absence test, else arm", "fn pick(l: P?, d: P) -> P:\n    if l.is_none(): d else: l\n", 2),
        ("nested tail if", "fn pick(l: P?, d: P) -> P:\n    if l.?:\n        if d.kind > 0: l else: d\n    else:\n        d\n", 3),
        ("after a diverging absence guard", "fn pick(l: P?, d: P) -> P:\n    if l.is_none():\n        return d\n    l\n", 1),
    ];
    for (label, body, arms) in cases {
        let shapes = tail_value_shapes(&format!("{GUARD_PRELUDE}{body}"), "pick");
        assert_eq!(shapes, vec!["P"; arms], "{label}: every implicit return value is the payload");
    }

    // An Option-returning function still hands the Option on.
    let optional = format!("{GUARD_PRELUDE}fn pick(l: P?) -> P?:\n    if l.?: l else: other()\n");
    assert_eq!(tail_value_shapes(&optional, "pick"), vec!["Opt(P)"; 2], "-> P? keeps the Option");
    // A non-tail `if` with the same arms is not the return value.
    let inner = format!("{GUARD_PRELUDE}fn pick(l: P?, d: P) -> P:\n    val r = if l.?: l else: other()\n    d\n");
    assert_eq!(local_shape(&inner, "pick", "r"), "Opt(P)", "a `val` join keeps the Option");
    // A scalar return slot is not a payload slot: a guarded `P?` returned
    // through `-> i64` is still the E1003 type error it was before.
    let scalar = format!("{GUARD_PRELUDE}fn pick(l: P?, d: P) -> i64:\n    if l.?: l else: d\n");
    let msg = lower_err(&scalar);
    assert!(
        msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG),
        "-> i64 with a guarded P? tail must stay a type error, got: {msg}"
    );
}

/// A presence guard narrows a tuple payload (`(i64, i64)?`) like a struct
/// one. Before, the subject was never narrowed, so `return l` from a
/// `-> (i64, i64)` function handed the Option box over as the tuple, in the
/// statement form and the tail form alike (#16035 review P2).
/// doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md
#[test]
fn presence_guard_narrows_a_tuple_payload() {
    const PAIR: &str = "(i64, i64)";
    let returned = format!("{GUARD_PRELUDE}fn pick(l: {PAIR}?, d: {PAIR}) -> {PAIR}:\n    if l.?:\n        return l\n    d\n");
    assert_eq!(local_shape_after(&returned, "pick", "Return(Some("), PAIR, "return into a tuple slot");
    let tail = format!("{GUARD_PRELUDE}fn pick(l: {PAIR}?, d: {PAIR}) -> {PAIR}:\n    if l.?: l else: d\n");
    assert_eq!(tail_value_shapes(&tail, "pick"), vec![PAIR; 2], "tail value into a tuple slot");
    let after_guard = format!("{GUARD_PRELUDE}fn pick(l: {PAIR}?, d: {PAIR}) -> {PAIR}:\n    if l.is_none():\n        return d\n    l\n");
    assert_eq!(tail_value_shapes(&after_guard, "pick"), vec![PAIR], "after a diverging absence guard");
    let index = format!("{GUARD_PRELUDE}fn pick(l: {PAIR}?) -> i64:\n    if l.?:\n        return l.0\n    0\n");
    assert_eq!(local_shape(&index, "pick", "l"), PAIR, "an element read goes through the payload");

    // Option slots and untyped aggregates keep the Option, as for structs.
    let optional = format!("{GUARD_PRELUDE}fn pick(l: {PAIR}?, d: {PAIR}?) -> {PAIR}?:\n    if l.?: l else: d\n");
    assert_eq!(tail_value_shapes(&optional, "pick"), vec![format!("Opt({PAIR})"); 2], "-> T? keeps the Option");
    let joined = format!(
        "{GUARD_PRELUDE}fn pick(l: {PAIR}?, d: {PAIR}?, k: i64) -> i64:\n    val r = match k:\n        case 1:\n            if l.?: [l] else: [d]\n        case _: [d]\n    0\n"
    );
    assert_eq!(local_shape(&joined, "pick", "r"), format!("[Opt({PAIR})]"), "untyped array element");

    // A tuple-target assignment to the subject leaves it un-narrowed.
    let reassigned = format!(
        "{GUARD_PRELUDE}fn pick(p: {PAIR}?, q: {PAIR}?) -> i64:\n    var l = p\n    var x = 0\n    if l.?:\n        (l, x) = (q, 1)\n        return x\n    0\n"
    );
    // A `var` of a shared `T?` is W1003 in strict lowering; lenient keeps the HIR.
    let l_shapes = |source: &str| -> Vec<String> {
        let module = super::parse_and_lower_lenient(source).unwrap_or_else(|e| panic!("expected lenient HIR pass, got: {e}"));
        let function = module.functions.iter().find(|f| f.name == "pick").expect("pick exists");
        function.locals.iter().filter(|local| local.name == "l").map(|local| type_shape(&module, local.ty)).collect()
    };
    assert_eq!(l_shapes(&reassigned), vec![format!("Opt({PAIR})")], "a subject reassigned through a tuple target is not narrowed");
    // Control: the same guarded `var` without the tuple assignment narrows.
    let control = reassigned.replace("(l, x) = (q, 1)", "x = 1");
    assert_eq!(l_shapes(&control), vec![format!("Opt({PAIR})"), PAIR.to_string()], "guarded var control narrows");

    // Tuple shapes that already narrowed: a typed tuple literal element
    // receives the payload, and a name bound by tuple destructuring narrows.
    let typed_literal = format!("{GUARD_PRELUDE}fn pick(l: P?) -> i64:\n    if l.?:\n        val t: (P, i64) = (l, 1)\n        return t.1\n    0\n");
    assert_eq!(local_shape(&typed_literal, "pick", "t"), "(P, i64)", "typed tuple literal");
    let destructured = format!("{GUARD_PRELUDE}fn pick(t: (P?, i64)) -> i64:\n    val (a, b) = t\n    if a.?:\n        return a.kind\n    b\n");
    assert_eq!(local_shape(&destructured, "pick", "a"), "P", "tuple-destructured optional");
}

#[test]
fn is_nil_rejected_in_dead_branch_and_live_calls_in_hir_and_interp_guard() {
    let interp_guard_err = |source: &str| -> Option<String> {
        let ast = simple_parser::Parser::new(source).parse().expect("parse");
        crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items)
    };
    let diag = crate::hir::lower::error::IS_NIL_BUILTIN_DIAGNOSTIC;
    let dead_cases = [
        ("optional dead branch", "fn main() -> i64:\n    if false:\n        val x: i64? = nil\n        print x.is_nil()\n    0\n"),
        ("nil literal dead branch", "fn main() -> i64:\n    if false:\n        print nil.is_nil()\n    0\n"),
        ("i64 dead branch", "fn main() -> i64:\n    if false:\n        val x: i64 = 0\n        print x.is_nil()\n    0\n"),
        ("any dead branch", "fn check(x: Any) -> bool:\n    if false:\n        return x.is_nil()\n    false\n"),
        ("top-level dead branch with main", "if false:\n    val x: i64? = nil\n    print x.is_nil()\n\nfn main() -> i64:\n    0\n"),
    ];
    for (label, src) in dead_cases {
        let interp_err = interp_guard_err(src).unwrap_or_else(|| panic!("{label}: expected interp guard error"));
        assert!(interp_err.contains(diag), "{label}: interp guard missing diag: {interp_err}");
        let hir_err = lower_err(src);
        assert!(hir_err.contains(crate::hir::LOWERING_TYPE_ERROR_TAG), "{label}: HIR missing E1003: {hir_err}");
        assert!(hir_err.contains(diag), "{label}: HIR missing diag: {hir_err}");
    }
    for (label, src) in [
        ("untyped dead branch", "fn check(x) -> bool:\n    if false:\n        return x.is_nil()\n    false\n"),
        ("top-level dead branch without main", "if false:\n    val x: i64? = nil\n    print x.is_nil()\n"),
    ] {
        let interp_err = interp_guard_err(src).unwrap_or_else(|| panic!("{label}: expected interp guard error"));
        assert!(interp_err.contains(diag), "{label}: missing diag: {interp_err}");
    }

    let live_cases = [
        ("i64", "fn check(x: i64) -> bool:\n    x.is_nil()\n"),
        ("text", "fn check(x: text) -> bool:\n    x.is_nil()\n"),
        ("array", "fn check(x: [i64]) -> bool:\n    x.is_nil()\n"),
        ("optional", "fn check(x: i64?) -> bool:\n    x.is_nil()\n"),
        ("struct without is_nil", "struct Pt:\n    x: i64\nfn check(p: Pt) -> bool:\n    p.is_nil()\n"),
    ];
    for (label, src) in live_cases {
        let interp_err = interp_guard_err(src).unwrap_or_else(|| panic!("{label}: expected interp guard error"));
        assert!(interp_err.contains(diag), "{label}: interp guard missing diag: {interp_err}");
        let hir_err = lower_err(src);
        assert!(hir_err.contains(crate::hir::LOWERING_TYPE_ERROR_TAG), "{label}: HIR missing E1003: {hir_err}");
        assert!(hir_err.contains(diag), "{label}: HIR missing diag: {hir_err}");
    }
}

#[test]
fn user_defined_is_nil_method_is_preserved_in_hir_and_interp_guard() {
    let interp_guard_err = |source: &str| -> Option<String> {
        let ast = simple_parser::Parser::new(source).parse().expect("parse");
        crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items)
    };
    let src = "\
struct MyBox:
    v: i64
    fn is_nil() -> bool:
        self.v == 0

fn check(b: MyBox) -> bool:
    b.is_nil()
";
    assert_eq!(interp_guard_err(src), None, "interp guard must allow user struct fn is_nil()");
    super::parse_and_lower(src).expect("HIR lowering must allow user struct fn is_nil()");
}

#[test]
fn user_defined_is_nil_does_not_suppress_rejection_on_optional_or_primitive() {
    let interp_guard_err = |source: &str| -> Option<String> {
        let ast = simple_parser::Parser::new(source).parse().expect("parse");
        crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items)
    };
    let diag = crate::hir::lower::error::IS_NIL_BUILTIN_DIAGNOSTIC;
    let src = "\
struct MyBox:
    v: i64
    fn is_nil() -> bool:
        self.v == 0

fn check(b: MyBox, x: i64?) -> bool:
    if false:
        return x.is_nil()
    b.is_nil()
";
    let interp_err = interp_guard_err(src).expect("optional x.is_nil() must still be rejected");
    assert!(interp_err.contains(diag), "interp guard missing diag: {interp_err}");
    let hir_err = lower_err(src);
    assert!(hir_err.contains(diag), "HIR missing diag: {hir_err}");
}

#[test]
fn hir_rejects_unguarded_option_into_plain_scalar_and_element_slots() {
    let cases = [
        (
            "plain i64 binding",
            "fn f(o: i64?) -> i64:\n    val n: i64 = o\n    n\n",
        ),
        (
            "plain i64 assignment",
            "fn f(o: i64?) -> i64:\n    var n: i64 = 0\n    n = o\n    n\n",
        ),
        (
            "plain struct field literal",
            "struct P:\n    x: i64\nfn f(o: i64?) -> i64:\n    P(x: o).x\n",
        ),
        (
            "plain array literal element",
            "fn f(o: i64?) -> i64:\n    val xs: [i64] = [o]\n    xs[0]\n",
        ),
        (
            "plain array push element",
            "fn f(o: i64?):\n    var xs: [i64] = []\n    xs.push(o)\n",
        ),
        (
            "plain array index store",
            "fn f(o: text?):\n    var xs: [text] = [\"a\"]\n    xs[0] = o\n",
        ),
        (
            "plain method argument",
            "struct Sink:\n    base: i64\n    fn take(x: i64) -> i64:\n        self.base + x\nfn f(s: Sink, o: i64?) -> i64:\n    s.take(o)\n",
        ),
    ];
    for (label, src) in cases {
        let msg = lower_err(src);
        assert!(
            msg.contains("E-OPTION-UNGUARDED-ASSIGN") && msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG),
            "{label}: expected E1003 E-OPTION-UNGUARDED-ASSIGN, got: {msg}"
        );
    }

    let guarded = "\
fn f(o: i64?, t: text?) -> i64:
    if o.?:
        val n: i64 = o
        var xs: [i64] = []
        xs.push(o)
        if t != nil:
            val s: text = t
            return n + s.len()
        return n
    0
";
    parse_and_lower(guarded).expect("presence-guarded scalar optional slots must lower cleanly");
}

#[test]
fn match_literal_kind_refuses_mismatches_and_accepts_valid_arms_in_hir_and_interp() {
    let bad_cases = [
        ("char over i64", "fn f(x: i64) -> i64:\n    match x:\n        case 'a': 1\n        case _: 0\n"),
        ("char over i64?", "fn f(x: i64?) -> i64:\n    match x:\n        case 'a': 1\n        case _: 0\n"),
        ("float over i64?", "fn f(x: i64?) -> i64:\n    match x:\n        case 2.5: 1\n        case _: 0\n"),
        ("bool over i64?", "fn f(x: i64?) -> i64:\n    match x:\n        case true: 1\n        case _: 0\n"),
        ("int over text", "fn f(s: text) -> i64:\n    match s:\n        case 3: 1\n        case _: 0\n"),
        ("int over text?", "fn f(s: text?) -> i64:\n    match s:\n        case 3: 1\n        case _: 0\n"),
        ("int over bool?", "fn f(b: bool?) -> i64:\n    match b:\n        case 1: 1\n        case _: 0\n"),
        ("int over f64", "fn f(x: f64) -> i64:\n    match x:\n        case 3: 1\n        case _: 0\n"),
        ("int over f64?", "fn f(x: f64?) -> i64:\n    match x:\n        case 3: 1\n        case _: 0\n"),
        ("u8 oob 300", "fn f(x: u8) -> i64:\n    match x:\n        case 300: 1\n        case _: 0\n"),
        ("u8? oob 300", "fn f(x: u8?) -> i64:\n    match x:\n        case 300: 1\n        case _: 0\n"),
        ("u8? oob -1", "fn f(x: u8?) -> i64:\n    match x:\n        case -1: 1\n        case _: 0\n"),
        ("or-pattern mismatch", "fn f(x: i64) -> i64:\n    match x:\n        case 1 | 'a': 1\n        case _: 0\n"),
        ("range mismatch", "fn f(x: i64) -> i64:\n    match x:\n        case 'a'..'z': 1\n        case _: 0\n"),
        ("union mismatch", "fn f(u: i64 | text) -> i64:\n    match u:\n        case true: 1\n        case _: 0\n"),
    ];
    for (label, src) in bad_cases {
        let hir_msg = lower_err(src);
        assert!(
            hir_msg.contains("E-MATCH-LITERAL-KIND"),
            "HIR {label}: expected E-MATCH-LITERAL-KIND, got: {hir_msg}"
        );
        let ast = simple_parser::Parser::new(src).parse().expect("parse");
        let interp_msg = crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items)
            .unwrap_or_else(|| panic!("interp {label}: expected E-MATCH-LITERAL-KIND"));
        assert!(
            interp_msg.contains("E-MATCH-LITERAL-KIND"),
            "interp {label}: expected E-MATCH-LITERAL-KIND, got: {interp_msg}"
        );
    }

    let valid = "\
fn f_i64(x: i64?) -> i64:
    match x:
        case 3: 1
        case -5: 2
        case nil: 3
        case _: 0
fn f_u8(x: u8?) -> i64:
    match x:
        case 0: 1
        case 255: 2
        case _: 0
fn f_f64(x: f64?) -> i64:
    match x:
        case 3.0: 1
        case -1.5: 2
        case _: 0
fn f_bool(b: bool?) -> i64:
    match b:
        case true: 1
        case false: 2
        case _: 0
fn f_text(s: text?) -> i64:
    match s:
        case \"ok\": 1
        case 'a': 2
        case _: 0
fn f_char(c: char) -> i64:
    match c:
        case 'a': 1
        case _: 0
fn f_any(a: any) -> i64:
    match a:
        case 1: 1
        case 'a': 2
        case _: 0
";
    parse_and_lower(valid).expect("valid match literals must lower cleanly");
    let ast = simple_parser::Parser::new(valid).parse().expect("parse valid");
    assert_eq!(
        crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items),
        None,
        "valid match literals must pass interpreter guard cleanly"
    );
}

#[test]
fn result_ok_err_patterns_accept_result_and_custom_enums_but_reject_non_result_scrutinees() {
    use crate::hir::lower::option_pattern_shape_diag::{
        never_option_pattern_type_name, never_option_type_name, never_result_pattern_type_name,
        report_if_never_option_with_owner, DiagLocation,
    };
    use crate::hir::types::HirType;
    use std::collections::HashMap;

    let result_ty = HirType::Enum {
        name: "Result".to_string(),
        variants: vec![],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: HashMap::new(),
    };
    let option_ty = HirType::Enum {
        name: "Option".to_string(),
        variants: vec![],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: HashMap::new(),
    };
    // `Result` is still never an `Option`, so `Some`/`None` on `Result` reports `"Result"`.
    assert_eq!(never_option_type_name(&result_ty).as_deref(), Some("Result"));
    assert_eq!(
        never_option_pattern_type_name(None, "Some", &result_ty).as_deref(),
        Some("Result")
    );
    // Parity fix (#339): `Result` MUST NOT report `"Result"` for `Ok`/`Err`!
    assert_eq!(never_result_pattern_type_name(None, "Ok", &result_ty), None);
    assert_eq!(never_result_pattern_type_name(Some("Result"), "Err", &result_ty), None);
    assert!(
        report_if_never_option_with_owner(
            None,
            "Ok",
            Some(&result_ty),
            "statement form",
            DiagLocation {
                file: None,
                function: Some("probe"),
                line: Some(1),
                column: Some(1),
            },
        )
        .is_ok(),
        "genuine Result<T, E> match on Ok(_) must never emit SPL-PAT-001"
    );
    // Conversely, `Option` is never a `Result` for `Ok`/`Err`.
    assert_eq!(
        never_result_pattern_type_name(None, "Ok", &option_ty).as_deref(),
        Some("Option")
    );

    let valid_cases = [
        // Statement and expression `match`, `if val`, and `Result.Ok` / `Result.Err` on genuine `Result<T, E>`.
        "fn f(r: Result<i64, text>) -> i64:\n    match r:\n        case Ok(v): v\n        case Err(_): 0\n",
        "fn f(r: Result<i64, text>) -> i64:\n    val out = match r:\n        case Result.Ok(v): v\n        case Result.Err(_): -1\n    out\n",
        "fn f(r: Result<i64, text>) -> i64:\n    if val Ok(v) = r:\n        return v\n    0\n",
        "fn f(flag: bool) -> i64:\n    val r = if flag: Ok(7) else: Err(\"bad\")\n    match r:\n        case Ok(v): v\n        case Err(_): 0\n",
        // User enum declaring its own `Ok`/`Err` variants remains valid when unqualified.
        "enum MyRes:\n    Ok(i64)\n    Err(text)\nfn main() -> i64:\n    val r = MyRes.Ok(9)\n    match r:\n        case Ok(v): v\n        case Err(_): 0\n",
        // Dynamic `Any` and generic type parameter scrutinees stay silent.
        "fn dyn_res(x: Any) -> i64:\n    match x:\n        case Ok(_): 1\n        case _: 0\n",
        "fn gen_res<T>(x: T) -> i64:\n    match x:\n        case Ok(_): 1\n        case _: 0\n",
    ];
    for src in valid_cases {
        parse_and_lower(src).unwrap_or_else(|e| panic!("expected valid Result/custom Ok-Err HIR pass, got `{e}` for:\n{src}"));
        let ast = Parser::new(src).parse().expect("parse valid Result case");
        assert_eq!(
            crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items),
            None,
            "expected valid Result/custom Ok-Err interp guard pass for:\n{src}"
        );
    }

    let invalid_cases = [
        "fn main() -> i64:\n    val x: i64 = 6\n    match x:\n        case Ok(v): v\n        case _: 0\n",
        "fn main() -> i64:\n    val x: i64 = 6\n    val y = match x:\n        case Err(_): 1\n        case _: 0\n    y\n",
        "fn main() -> i64:\n    val o: i64? = Some(3)\n    match o:\n        case Ok(v): v\n        case _: 0\n",
        "fn main() -> i64:\n    val o: Option<i64> = Some(3)\n    match o:\n        case Err(_): 1\n        case _: 0\n",
        "struct Pt:\n    x: i64\nfn main() -> i64:\n    val p = Pt(x: 1)\n    match p:\n        case Ok(_): 1\n        case _: 0\n",
        "enum Color:\n    Red\n    Blue\nfn main() -> i64:\n    val c = Color.Red\n    match c:\n        case Ok(_): 1\n        case _: 0\n",
        "enum Color:\n    Red\n    Blue\nfn main() -> i64:\n    val c = Color.Red\n    match c:\n        case Result.Err(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val xs = [1, 2]\n    match xs:\n        case Ok(v): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val pair = (1, 2)\n    match pair:\n        case Err(_): 1\n        case _: 0\n",
        "fn main() -> i64:\n    val x: i64 = 6\n    if val Ok(j) = x:\n        return j\n    0\n",
    ];
    for src in invalid_cases {
        let hir_msg = lower_err(src);
        assert!(
            hir_msg.contains("SPL-PAT-001"),
            "expected HIR SPL-PAT-001 for non-Result/explicit-owner mismatch, got `{hir_msg}` for:\n{src}"
        );
        let eval_msg = eval_err(src);
        assert!(
            eval_msg.contains("SPL-PAT-001"),
            "expected interpreter SPL-PAT-001 for non-Result/explicit-owner mismatch, got `{eval_msg}` for:\n{src}"
        );
    }
}

#[test]
fn unwrapped_optional_result_via_if_val_narrows_to_result_in_hir_and_interp_guard() {
    // Regression for PR #22433 review item 2: functions and methods returning
    // `Result<T, E>?` (or `Option<Result<T, E>>`) narrowed via `if val`, `elif val`,
    // `while val`, or expression-position `if val` (matching `interpreter_binop.spl`
    // and `run_commands.spl`) must bind the unwrapped `Result<T, E>` in BOTH HIR
    // lowering and `interp_ast_guard`, while direct un-unwrapped `Ok`/`Err` matches
    // on `Result<T, E>?` remain rejected with `SPL-PAT-001` (`found Option`).

    // 1. Free-function `Result<T, E>?` shape (`src/app/io/_CliCommands/run_commands.spl:201`).
    let free_fn_if_val = "\
fn interpreter_run_abi(name: text) -> Result<i64, text>?:
    if name == \"ok\":
        return Some(Ok(42))
    if name == \"err\":
        return Some(Err(\"boom\"))
    None

fn bdd_total(name: text) -> i64:
    if val res = interpreter_run_abi(name):
        match res:
            case Ok(v): return v
            case Err(_): return -1
    0

fn main() -> i64:
    bdd_total(\"ok\") * 10 + bdd_total(\"err\") + bdd_total(\"absent\")
";
    parse_and_lower(free_fn_if_val).expect("free-fn Result<T, E>? narrowed via if-val must lower in HIR");
    assert_eq!(
        eval_source(free_fn_if_val).expect("free-fn Result<T, E>? narrowed via if-val must pass interp guard & eval"),
        419
    );

    // 2. Method-on-self `Result<T, E>?` shape (`src/compiler/70.backend/backend/interpreter_binop.spl:172`).
    let method_self_if_val = "\
struct BinopEval:
    bias: i64

impl BinopEval:
    fn call_method_by_key(key: text) -> Result<bool, text>?:
        if key == \"eq_true\":
            return Some(Ok(true))
        if key == \"eq_false\":
            return Some(Ok(false))
        if key == \"eq_err\":
            return Some(Err(\"bad\"))
        None

    fn eval_not_eq(key: text) -> Result<bool, text>?:
        if val eq_res = self.call_method_by_key(key):
            match eq_res:
                case Ok(eq_b): return Some(Ok(not eq_b))
                case Err(err): return Some(Err(err))
        None

fn score(r: Result<bool, text>?) -> i64:
    if val inner = r:
        match inner:
            case Ok(b):
                if b:
                    return 100
                return 10
            case Err(_): return 1
    0

fn main() -> i64:
    val ev = BinopEval(bias: 0)
    score(ev.eval_not_eq(\"eq_true\")) + score(ev.eval_not_eq(\"eq_false\")) + score(ev.eval_not_eq(\"eq_err\")) + score(ev.eval_not_eq(\"missing\"))
";
    parse_and_lower(method_self_if_val).expect("impl self method Result<T, E>? narrowed via if-val must lower in HIR");
    assert_eq!(
        eval_source(method_self_if_val).expect("impl self method Result<T, E>? narrowed via if-val must eval"),
        10 + 100 + 1
    );

    // 3. Explicit `Some(res)`, `elif val`, `while val`, expression `if val`, `.?` ExistsCheck, and `Option<Result<..>>`.
    let additional_narrowing_forms = "\
fn step_res(step: i64) -> Option<Result<i64, text>>:
    if step == 1:
        return Some(Ok(5))
    if step == 2:
        return Some(Err(\"e\"))
    None

fn probe(a: i64, b: i64) -> i64:
    var acc = 0
    if val Some(r1) = step_res(a):
        match r1:
            case Ok(v): acc = acc + v
            case Err(_): acc = acc + 1
    elif val r2 = step_res(b):
        match r2:
            case Ok(v): acc = acc + v * 10
            case Err(_): acc = acc + 20
    var cursor = 1
    while val rw = step_res(cursor):
        match rw:
            case Ok(v): acc = acc + v * 100
            case Err(_): acc = acc + 300
        cursor = cursor + 1
    val expr_part = if val rx = step_res(1).?:
        match rx:
            case Ok(v): v * 1000
            case Err(_): 0
    else:
        0
    acc + expr_part

fn main() -> i64:
    probe(0, 2)
";
    parse_and_lower(additional_narrowing_forms).expect("additional Result<T, E>? narrowing forms must lower in HIR");
    assert_eq!(
        eval_source(additional_narrowing_forms).expect("additional Result<T, E>? narrowing forms must eval"),
        20 + 500 + 300 + 5000
    );

    // 4. Negative controls: matching `Ok`/`Err` directly on `Result<T, E>?` WITHOUT `if val`
    //    must still be rejected with `SPL-PAT-001` (`found Option`) in BOTH HIR and interp_ast_guard!
    for bad in [
        "fn get_res() -> Result<i64, text>?:\n    Some(Ok(1))\nfn main() -> i64:\n    val r = get_res()\n    match r:\n        case Ok(v): v\n        case _: 0\n",
        "struct S:\n    x: i64\nimpl S:\n    fn m() -> Result<i64, text>?:\n        Some(Ok(1))\n    fn bad() -> i64:\n        match self.m():\n            case Ok(v): v\n            case _: 0\nfn main() -> i64:\n    S(x: 0).bad()\n",
    ] {
        let hir_msg = lower_err(bad);
        assert!(
            hir_msg.contains("SPL-PAT-001") && hir_msg.contains("found Option"),
            "expected HIR SPL-PAT-001 `found Option` for un-unwrapped Result<T, E>?, got `{hir_msg}` for:\n{bad}"
        );
        let eval_msg = eval_err(bad);
        assert!(
            eval_msg.contains("SPL-PAT-001") && eval_msg.contains("found Option"),
            "expected interp SPL-PAT-001 `found Option` for un-unwrapped Result<T, E>?, got `{eval_msg}` for:\n{bad}"
        );
    }
}

#[test]
fn builtin_generic_impl_self_resolves_result_and_option_in_hir_and_interp_guard() {
    // Regression uncovered by running the full 1,796-module Stage-2 compiler build
    // (`src/lib/nogc_sync_mut/src/hash.spl:151`): `impl<T, E> Hash for Result<T, E>`
    // previously left `current_class_type = None` because parameterized builtins are
    // not pre-registered under bare `"Result"` in `TypeRegistry::name_to_id`, causing
    // implicit `self` to fall back to `TypeId::VOID` (`()`) and trip default-on
    // `SPL-PAT-001` (`pattern 'Ok(_)' expects Result<T, E>, found ()`).
    let valid_builtin_impls = "\
pub trait MyHash:
    fn my_hash() -> i64

impl MyHash for i64:
    fn my_hash() -> i64:
        self

impl MyHash for text:
    fn my_hash() -> i64:
        1

impl<T, E> MyHash for Result<T, E> where T: MyHash, E: MyHash:
    fn my_hash() -> i64:
        match self:
            case Ok(value):
                value.my_hash() * 3
            case Err(error):
                error.my_hash() * 5 + 1

impl<T> MyHash for Option<T> where T: MyHash:
    fn my_hash() -> i64:
        match self:
            case Some(value):
                value.my_hash() * 7
            case None:
                0

fn hash_array<T>(arr: [T]) -> i64 where T: MyHash:
    var h = 0
    for elem in arr:
        h = h + elem.my_hash()
    h

impl<T> MyHash for [T] where T: MyHash:
    fn my_hash() -> i64:
        hash_array(self)

fn main() -> i64:
    0
";
    parse_and_lower(valid_builtin_impls).expect("builtin Result/Option/[T] trait impls must lower in HIR");
    let ast = Parser::new(valid_builtin_impls)
        .parse()
        .expect("parse builtin Result/Option/[T] trait impls");
    assert_eq!(
        crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items),
        None,
        "builtin Result/Option/[T] trait impls must pass interp_ast_guard"
    );

    // Cross-family mismatches on `self` inside builtin `impl` blocks must reject with
    // the true receiver shape (`Option`, `Result`, `[T]`/`Array`) instead of `()`.
    let wrong_impl_cases = [
        (
            "pub trait Bad:\n    fn bad() -> i64\nimpl<T> Bad for Option<T>:\n    fn bad() -> i64:\n        match self:\n            case Ok(_): 1\n            case _: 0\nfn main() -> i64:\n    0\n",
            "found Option",
            "found Option",
        ),
        (
            "pub trait Bad:\n    fn bad() -> i64\nimpl<T, E> Bad for Result<T, E>:\n    fn bad() -> i64:\n        match self:\n            case Some(_): 1\n            case _: 0\nfn main() -> i64:\n    0\n",
            "found Result",
            "found Result",
        ),
        (
            "pub trait Bad:\n    fn bad() -> i64\nimpl<T> Bad for [T]:\n    fn bad() -> i64:\n        match self:\n            case Ok(_): 1\n            case _: 0\nfn main() -> i64:\n    0\n",
            "found [T]",
            "found Array",
        ),
    ];
    for (bad, expected_hir, expected_interp) in wrong_impl_cases {
        let hir_msg = lower_err(bad);
        assert!(
            hir_msg.contains("SPL-PAT-001") && hir_msg.contains(expected_hir),
            "expected HIR SPL-PAT-001 `{expected_hir}`, got `{hir_msg}` for:\n{bad}"
        );
        let eval_msg = eval_err(bad);
        assert!(
            eval_msg.contains("SPL-PAT-001") && eval_msg.contains(expected_interp),
            "expected interp SPL-PAT-001 `{expected_interp}`, got `{eval_msg}` for:\n{bad}"
        );
    }
}

#[test]
fn generic_type_static_call_returning_result_is_not_typed_as_struct() {
    // Regression for PR #22433 HOLD item 1 (`sosix/fs.spl:90` and
    // `file_fiber_tldr_bridge_v1.spl:74`): `Ring<i64, text>.create(4)` where
    // `static fn create(..) -> Result<Ring<A, B>, text>` must preserve its
    // `Result` return type instead of clobbering `res.ty` with `struct Ring`.
    let src = "\
class Ring<A, B>:
    cap: i64
    static fn create(n: i64) -> Result<Ring<A, B>, text>:
        if n <= 0:
            return Err(\"bad\")
        Ok(Ring<A, B>(cap: n))

fn probe(n: i64) -> i64:
    match Ring<i64, text>.create(n):
        case Ok(x): x.cap
        case Err(_): -1

fn main() -> i64:
    probe(4) * 10 + probe(0)
";
    parse_and_lower(src).expect("Ring<i64, text>.create(n) returning Result must lower in HIR");
    assert_eq!(
        eval_source(src).expect("Ring<i64, text>.create(n) returning Result must pass interp guard & eval"),
        39
    );

    // Matching `Some(_)` on `Ring<i64, text>.create(4)` (which returns `Result`)
    // must report `found Result`, never `found struct Ring`.
    let wrong_family = "\
class Ring<A, B>:
    cap: i64
    static fn create(n: i64) -> Result<Ring<A, B>, text>:
        Ok(Ring<A, B>(cap: n))

fn main() -> i64:
    match Ring<i64, text>.create(4):
        case Some(x): x.cap
        case _: 0
";
    let hir_msg = lower_err(wrong_family);
    assert!(
        hir_msg.contains("SPL-PAT-001") && hir_msg.contains("found Result"),
        "expected `found Result` on `Some` match over Ring<..>.create(..), got `{hir_msg}`"
    );
    let eval_msg = eval_err(wrong_family);
    assert!(
        eval_msg.contains("SPL-PAT-001") && eval_msg.contains("found Result"),
        "expected interp `found Result` on `Some` match over Ring<..>.create(..), got `{eval_msg}`"
    );
}

#[test]
fn coalesce_optional_result_with_result_unwraps_to_result() {
    // Regression for PR #22433 HOLD item 2: `match opt() ?? conv()` where
    // `opt() -> Result<i64, text>?` (or `Option<Result<i64, text>>`) and
    // `conv() -> Result<i64, text>` coalesces to `Result<i64, text>`, not `Option`.
    let src = "\
fn opt_res(kind: i64) -> Result<i64, text>?:
    if kind == 1:
        return Some(Ok(40))
    if kind == 2:
        return Some(Err(\"e1\"))
    None

fn conv_res(v: i64) -> Result<i64, text>:
    if v > 0:
        return Ok(v)
    Err(\"e2\")

fn run_case(kind: i64, fallback: i64) -> i64:
    match opt_res(kind) ?? conv_res(fallback):
        case Ok(x): x
        case Err(_): -1

fn main() -> i64:
    run_case(1, 7) + run_case(2, 7) + run_case(0, 7) + run_case(0, 0)
";
    parse_and_lower(src).expect("`opt() ?? conv()` coalescing Result<T, E>? with Result<T, E> must lower in HIR");
    assert_eq!(
        eval_source(src).expect("`opt() ?? conv()` coalescing Result<T, E>? with Result<T, E> must eval"),
        40 - 1 + 7 - 1
    );

    // Coalescing TWO optional Results (`opt1() ?? opt2()`) remains `Option` and still rejects `Ok(_)`.
    let still_optional = "\
fn opt_res(kind: i64) -> Result<i64, text>?:
    if kind == 1:
        return Some(Ok(40))
    None

fn main() -> i64:
    match opt_res(0) ?? opt_res(1):
        case Ok(x): x
        case _: 0
";
    let hir_msg = lower_err(still_optional);
    assert!(
        hir_msg.contains("SPL-PAT-001") && hir_msg.contains("found Option"),
        "expected `opt1() ?? opt2()` to stay Option and reject `Ok(_)`, got `{hir_msg}`"
    );
    let eval_msg = eval_err(still_optional);
    assert!(
        eval_msg.contains("SPL-PAT-001") && eval_msg.contains("found Option"),
        "expected interp `opt1() ?? opt2()` to stay Option and reject `Ok(_)`, got `{eval_msg}`"
    );
}

#[test]
fn raw_and_borrow_pointer_to_result_accepted_in_ok_err_match() {
    // Regression for PR #22433 HOLD item 3: `r: *Result<i64, text>` lowers to
    // `HirType::Pointer { kind: PointerKind::Shared, .. }` without `optional_type_ids`,
    // and must unwrap like `&Result<i64, text>` rather than being misclassified as `T?` (`Option`).
    let src = "\
fn inspect_raw_ptr(r: *Result<i64, text>) -> i64:
    match r:
        case Ok(v): v
        case Err(_): -1

fn inspect_borrow(r: &Result<i64, text>) -> i64:
    match r:
        case Ok(v): v
        case Err(_): -1

fn main() -> i64:
    0
";
    parse_and_lower(src).expect("`*Result<i64, text>` and `&Result<i64, text>` must be accepted on Ok/Err arms");
    let ast = Parser::new(src).parse().expect("parse pointer-to-Result source");
    assert_eq!(
        crate::hir::lower::option_pattern_shape_diag::check_interpreter_option_shapes(&ast.items),
        None,
        "interp_ast_guard must accept `*Result<i64, text>` and `&Result<i64, text>` on Ok/Err arms"
    );
}

#[test]
fn fn_typed_parameter_and_local_shadowing_global_fn_do_not_use_global_return_type() {
    // Regression for PR #22433 HOLD item 4: a function-typed parameter or local
    // callable bearing the same name as a global `fn compute() -> i64` shadows the
    // global function in both HIR and `interp_ast_guard`.
    let src = "\
fn compute() -> i64:
    99

fn run_param(compute: fn() -> Result<i64, text>) -> i64:
    match compute():
        case Ok(v): v
        case Err(_): -1

fn run_local() -> i64:
    val compute = \\: Ok(25)
    match compute():
        case Ok(v): v
        case Err(_): -1

fn mk_ok() -> Result<i64, text>:
    Ok(17)

fn main() -> i64:
    run_param(mk_ok) + run_local() + compute()
";
    parse_and_lower(src).expect("fn-typed param and lambda local shadowing global `compute() -> i64` must lower in HIR");
    assert_eq!(
        eval_source(src).expect("fn-typed param and lambda local shadowing global `compute() -> i64` must eval"),
        17 + 25 + 99
    );
}
