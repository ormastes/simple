//! Tests for JIT compilation

use super::*;
use crate::hir;
use crate::mir::lower_to_mir;
use simple_parser::Parser;

fn jit_compile(source: &str) -> JitResult<JitCompiler> {
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    let mir_module = lower_to_mir(&hir_module).expect("mir lower failed");

    let mut jit = JitCompiler::new()?;
    jit.compile_module(&mir_module)?;
    Ok(jit)
}

#[test]
fn stage2_nullable_named_unwrap_jit_preserves_present_values() {
    use simple_runtime::value::{hash_variant_discriminant, rt_enum_new, rt_string_new, RuntimeValue};
    let some = |payload| rt_enum_new(1, hash_variant_discriminant("Some"), payload);
    let none = rt_enum_new(1, hash_variant_discriminant("None"), RuntimeValue::NIL);
    let jit = jit_compile("enum UserKind:\n    Ok(value: i64)\n    Err(value: text)\n    None\n\nfn probe(value: UserKind?) -> UserKind:\n    value.unwrap()\n\nfn nested(value: Option<i64>?) -> Option<i64>:\n    value.unwrap()\n").unwrap();
    for variant in ["Ok", "Err", "None"] {
        let value = rt_enum_new(773, hash_variant_discriminant(variant), RuntimeValue::from_int(19));
        for input in [value, some(value)] {
            let actual = unsafe { jit.call_i64_i64("probe", input.to_raw() as i64).unwrap() };
            assert_eq!(actual as u64, value.to_raw(), "present user variant {variant} remains intact");
        }
    }
    // Exercise the runtime ABI with falsy and empty payload words: absence
    // depends on nil/Option.None, never truthiness or collection length.
    for value in [RuntimeValue::from_int(0), RuntimeValue::from_bool(false), rt_string_new(b"".as_ptr(), 0)] {
        for input in [value, some(value)] {
            let actual = unsafe { jit.call_i64_i64("probe", input.to_raw() as i64).unwrap() };
            assert_eq!(actual as u64, value.to_raw());
        }
    }
    for inner in [none, some(RuntimeValue::from_int(0))] {
        let outer = some(inner);
        let actual = unsafe { jit.call_i64_i64("nested", outer.to_raw() as i64).unwrap() };
        assert_eq!(actual as u64, inner.to_raw(), "only the outer Option is unwrapped");
    }
}

#[test]
fn stage2_nullable_named_unwrap_jit_traps_absence() {
    const MODE: &str = "SIMPLE_STAGE2_NULLABLE_TRAP_TEST";
    if let Ok(mode) = std::env::var(MODE) {
        let jit = jit_compile("enum UserKind:\n    Ok(value: i64)\n    None\n\nfn probe(value: UserKind?) -> UserKind:\n    value.unwrap()\n").unwrap();
        use simple_runtime::value::{hash_variant_discriminant, rt_enum_new, RuntimeValue};
        let value = if mode == "nil" { RuntimeValue::NIL } else { rt_enum_new(1, hash_variant_discriminant("None"), RuntimeValue::NIL) };
        eprintln!("NULLABLE_TRAP_READY");
        unsafe { jit.call_i64_i64("probe", value.to_raw() as i64).unwrap(); }
        panic!("NULLABLE_TRAP_RETURNED");
    }
    for mode in ["nil", "none"] {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "codegen::jit::tests::stage2_nullable_named_unwrap_jit_traps_absence", "--nocapture"])
            .env(MODE, mode).output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("NULLABLE_TRAP_READY"), "child must reach unwrap: {stderr}");
        assert!(!output.status.success(), "{mode} must trap");
        assert!(stderr.contains("unwrap"), "expected unwrap diagnostic: {stderr}");
        assert!(!stderr.contains("NULLABLE_TRAP_RETURNED"), "{stderr}");
    }
}

#[test]
fn strict_all_marks_jit_fallbacks_as_hard_failures() {
    // Keep this predicate test process-local: mutating the environment would
    // race the parallel JIT test suite. The contained native-build worker
    // exercises the env lookup; this covers its strictness policy.
    assert!(super::jit_fallback_is_strict_for(true, false));
    assert!(super::jit_fallback_is_strict_for(false, true));
    assert!(!super::jit_fallback_is_strict_for(false, false));
}

#[test]
fn symbol_trace_groups_private_helper_and_module_qualified_near_match() {
    assert!(super::jit_symbol_trace_matches("sffi_env_get_i64", "_sffi_env_get_i64"));
    assert!(super::jit_symbol_trace_matches(
        "sffi_env_get_i64",
        "compiler__frontend___sffi_env_get_i64"
    ));
    assert!(!super::jit_symbol_trace_matches("sffi_env_get_i64", "rt_env_get_i64"));
}

#[test]
fn test_jit_simple_return() {
    let jit = jit_compile("fn answer() -> i64:\n    return 42\n").unwrap();
    let result = unsafe { jit.call_i64_void("answer").unwrap() };
    assert_eq!(result, 42);
}

#[test]
fn test_jit_add() {
    let jit = jit_compile("fn add(a: i64, b: i64) -> i64:\n    return a + b\n").unwrap();
    let result = unsafe { jit.call_i64_i64_i64("add", 10, 32).unwrap() };
    assert_eq!(result, 42);
}

#[test]
fn test_jit_char_code_at_tag_shift_repro() {
    // SEED-UNTAG repro: char_code_at result must survive raw (not tag-shifted).
    // Prediction: codepoints ≡ 0 mod 8 corrupt via a spurious UnboxInt (>>3).
    //   index 0 = 'A' = 65 (65&7==1, immune) -> always 65
    //   index 7 = 'H' = 72 (72&7==0, victim) -> buggy 9 (=72>>3), correct 72
    let src = "fn probe_direct(i: i64) -> i64:\n    val s = \"ABCDEFGH\"\n    return s.char_code_at(i)\n\nfn read_cc(s: text, i: i64) -> i64:\n    return s.char_code_at(i)\n\nfn probe_via(i: i64) -> i64:\n    val s = \"ABCDEFGH\"\n    return read_cc(s, i)\n\nfn probe_local(i: i64) -> i64:\n    val s = \"ABCDEFGH\"\n    val c = s.char_code_at(i)\n    return c + 0\n";
    let jit = jit_compile(src).unwrap();
    let d0 = unsafe { jit.call_i64_i64("probe_direct", 0).unwrap() };
    let d7 = unsafe { jit.call_i64_i64("probe_direct", 7).unwrap() };
    let v7 = unsafe { jit.call_i64_i64("probe_via", 7).unwrap() };
    let l7 = unsafe { jit.call_i64_i64("probe_local", 7).unwrap() };
    eprintln!("CC_REPRO direct0={d0} direct7={d7} via7={v7} local7={l7}");
    assert_eq!(d0, 65, "index0 'A' immune");
    assert_eq!(d7, 72, "index7 'H' direct (buggy=9)");
    assert_eq!(v7, 72, "index7 'H' via helper (buggy=9)");
    assert_eq!(l7, 72, "index7 'H' via local (buggy=9)");
}

#[test]
fn test_jit_char_code_at_as_u8_and_enum_eq() {
    // Freestanding repro showed corruption ONLY via `as u8` cast (U=11=88>>3)
    // and enum==self (E=0). Check whether shared JIT codegen reproduces.
    let src = "enum Policy:\n    Suggested\n    Preferred\n    Required\n\nfn cc_u8(i: i64) -> i64:\n    val s = \"ABCDEFGH\"\n    val c = s.char_code_at(i) as u8\n    return c as i64\n\nfn pol_self() -> i64:\n    val p = Policy.Suggested\n    if p == Policy.Suggested:\n        return 1\n    else:\n        return 0\n\nfn pol_other() -> i64:\n    val p = Policy.Suggested\n    if p == Policy.Preferred:\n        return 1\n    else:\n        return 0\n";
    let jit = jit_compile(src).unwrap();
    let u7 = unsafe { jit.call_i64_i64("cc_u8", 7).unwrap() };
    let e = unsafe { jit.call_i64_void("pol_self").unwrap() };
    let e2 = unsafe { jit.call_i64_void("pol_other").unwrap() };
    eprintln!("CC_U8_REPRO cc_u8_7={u7} pol_self={e} pol_other={e2}");
    assert_eq!(u7, 72, "index7 'H' as u8 (buggy=9)");
    assert_eq!(e, 1, "enum == self (buggy=0)");
    assert_eq!(
        e2, 0,
        "enum == other variant must be false (discriminant must discriminate)"
    );
}

/// Regression: an or-pattern whose alternatives have DIFFERENT payload
/// arities must bind per alternative. `build_pattern_binding_stmts` used to
/// take the binding shape from the FIRST alternative only, so
/// `case Two(x, _) | One(x):` read the one-field `One` payload (which is the
/// value itself) through `rt_tuple_get(payload, 0)`: the runtime rejected the
/// non-array handle and `x` stayed stale (`one_x` printed 3, the value bound
/// by the previous `Two` call). In the stage-2 CLI the same shape in
/// `hir_type_metadata_symbol_free` (`Array(inner, _) | ... | Optional(inner)`)
/// turned `inner` into nil for every `T?` return type and crashed the MIR
/// pre-scan with 0xC0000005.
#[test]
fn test_jit_or_pattern_mixed_arity_binds_per_alternative() {
    let src = "enum Shape:\n    Two(x: i64, y: i64)\n    One(x: i64)\n\n\
fn pick(v: Shape) -> i64:\n    match v:\n        case Two(x, _) | One(x): x\n        case _: -1\n\n\
fn two_x() -> i64:\n    pick(Shape.Two(x: 3, y: 4))\n\n\
fn one_x() -> i64:\n    val _warm = pick(Shape.Two(x: 3, y: 4))\n    pick(Shape.One(x: 7))\n";
    let jit = jit_compile(src).unwrap();
    let two = unsafe { jit.call_i64_void("two_x").unwrap() };
    let one = unsafe { jit.call_i64_void("one_x").unwrap() };
    assert_eq!(two, 3, "two-field alternative binds its first payload field");
    assert_eq!(one, 7, "one-field alternative binds the payload itself (buggy=3 or nil)");
}

#[test]
fn test_jit_subtract() {
    let jit = jit_compile("fn sub(a: i64, b: i64) -> i64:\n    return a - b\n").unwrap();
    let result = unsafe { jit.call_i64_i64_i64("sub", 50, 8).unwrap() };
    assert_eq!(result, 42);
}

#[test]
fn test_jit_multiply() {
    let jit = jit_compile("fn mul(a: i64, b: i64) -> i64:\n    return a * b\n").unwrap();
    let result = unsafe { jit.call_i64_i64_i64("mul", 6, 7).unwrap() };
    assert_eq!(result, 42);
}

#[test]
fn test_jit_negate() {
    let jit = jit_compile("fn neg(x: i64) -> i64:\n    return -x\n").unwrap();
    let result = unsafe { jit.call_i64_i64("neg", -42).unwrap() };
    assert_eq!(result, 42);
}

#[test]
fn test_jit_conditional() {
    let jit =
        jit_compile("fn max(a: i64, b: i64) -> i64:\n    if a > b:\n        return a\n    else:\n        return b\n")
            .unwrap();

    let result1 = unsafe { jit.call_i64_i64_i64("max", 42, 10).unwrap() };
    assert_eq!(result1, 42);

    let result2 = unsafe { jit.call_i64_i64_i64("max", 10, 42).unwrap() };
    assert_eq!(result2, 42);
}

#[test]
fn test_jit_recursive_factorial() {
    let jit = jit_compile(
        r#"fn factorial(n: i64) -> i64:
    if n <= 1:
        return 1
    else:
        return n * factorial(n - 1)
"#,
    )
    .unwrap();

    let result = unsafe { jit.call_i64_i64("factorial", 5).unwrap() };
    assert_eq!(result, 120);
}

#[test]
fn test_jit_println_capture() {
    use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

    // Use static provider explicitly to avoid TLS issues with dynamic loading
    let mut jit = JitCompiler::new_static().unwrap();

    let mut parser = simple_parser::Parser::new(
        r#"fn greet() -> i64:
    println("hello jit")
    return 0
"#,
    );
    let ast = parser.parse().expect("parse failed");
    let hir_module = crate::hir::lower(&ast).expect("hir lower failed");
    let mir_module = crate::mir::lower_to_mir(&hir_module).expect("mir lower failed");
    jit.compile_module(&mir_module).unwrap();

    // Start capture
    rt_capture_stdout_start();

    // Call the JIT function
    let result = unsafe { jit.call_i64_void("greet").unwrap() };

    // Stop capture and get result
    let captured = rt_capture_stdout_stop();

    assert_eq!(result, 0);
    assert_eq!(
        captured, "hello jit\n",
        "JIT println should be captured, got: '{}'",
        captured
    );
}

#[test]
fn test_jit_module_init_writes_heap_initialized_val_global() {
    let source = r#"
val DRAW_IR_BACKEND_CPU = "cpu"

fn fb_put(mut fb: [u32], fbw: i64, fbh: i64, x: i64, y: i64, color: u32):
    if x < 0 or y < 0 or x >= fbw or y >= fbh:
        return
    fb[y * fbw + x] = color

fn main() -> i64:
    return 1
"#;
    let jit = jit_compile(source).unwrap();
    let result = unsafe { jit.call_i64_void("main").unwrap() };
    assert_eq!(result, 1);
}

#[test]
fn test_jit_module_init_struct_with_empty_array_field() {
    // Module-level struct literals are initialized by __module_init rather
    // than the ordinary MirInst::StructInit path.  Keep the fixture to the
    // exact RuleRegistry shape that previously faulted during module init:
    // one struct field containing an empty array.
    let source = r#"
struct RuleRegistry:
    rules: [i64]

var rule_registry: RuleRegistry = RuleRegistry(rules: [])

fn rule_count() -> i64:
    rule_registry.rules.len()
"#;
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse module-init struct fixture");
    let hir_module = hir::lower(&ast).expect("HIR lower module-init struct fixture");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower module-init struct fixture");

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    jit.compile_module(&mir_module)
        .expect("compile module-init struct fixture without fallback");
    let count = unsafe { jit.call_i64_void("rule_count") }.expect("module init must construct the global registry");
    assert_eq!(count, 0);
}

#[test]
fn test_jit_module_init_all_zero_array_compact_fill_loop() {
    // All-zero module-level array initializers ([0; N]) are emitted as a
    // compact runtime fill loop instead of N unrolled push calls. The array
    // must still be a real length-N zero-filled array handle (NOT a null/.bss
    // zero handle), and nonzero initializers must be unaffected.
    let source = r#"
var big: [i64; 100000] = [0; 100000]
var ones: [i64; 8] = [1; 8]

fn big_len() -> i64:
    return big.len()

fn big_at_123() -> i64:
    return big[123]

fn big_at_last() -> i64:
    return big[99999]

fn ones_at_7() -> i64:
    return ones[7]
"#;
    let jit = jit_compile(source).unwrap();
    let len = unsafe { jit.call_i64_void("big_len").unwrap() };
    assert_eq!(len, 100000, "all-zero [0; N] global must still have length N");
    let elem = unsafe { jit.call_i64_void("big_at_123").unwrap() };
    assert_eq!(elem, 0, "all-zero [0; N] global elements must read 0");
    let last = unsafe { jit.call_i64_void("big_at_last").unwrap() };
    assert_eq!(last, 0, "all-zero [0; N] global last element must read 0");
    let one = unsafe { jit.call_i64_void("ones_at_7").unwrap() };
    assert_eq!(one, 1, "nonzero repeat initializer must be unaffected");
}

#[test]
fn test_jit_module_init_boolean_array_preserves_false_and_true() {
    let source = r#"
var flags: [bool] = [false, true]
var disabled: bool = false

fn flags_len() -> i64:
    flags.len()

fn flags_score() -> i64:
    if disabled:
        return 100
    if flags[0]:
        return 10
    if flags[1]:
        return 1
    0
"#;
    let jit = jit_compile(source).unwrap();
    let len = unsafe { jit.call_i64_void("flags_len").unwrap() };
    assert_eq!(len, 2);
    let score = unsafe { jit.call_i64_void("flags_score").unwrap() };
    assert_eq!(score, 1);
}

#[test]
fn test_jit_i32_return_controls_loop_condition() {
    let source = r#"
fn as_i32(v: i64) -> i32:
    return v.to_i32()

fn should_skip() -> i64:
    val sample_count = as_i32(0)
    var i: i64 = 0
    while i < sample_count:
        return 99
    return 0
"#;
    let jit = jit_compile(source).unwrap();
    let result = unsafe { jit.call_i64_void("should_skip").unwrap() };
    assert_eq!(result, 0);
}

#[test]
fn test_jit_text_to_i32_parses_string_before_narrowing() {
    let source = r#"
fn parsed_zero_skips_loop() -> i64:
    val sample_count = "0".to_i32()
    var i: i64 = 0
    while i < sample_count:
        return 99
    return sample_count.to_i64()
"#;
    let jit = jit_compile(source).unwrap();
    let result = unsafe { jit.call_i64_void("parsed_zero_skips_loop").unwrap() };
    assert_eq!(result, 0);
}

#[test]
fn test_jit_i32_struct_fields_do_not_retain_stale_upper_bits() {
    let source = r#"
struct CountSample:
    warmup_count: i32
    sample_count: i32

fn as_i32(v: i64) -> i32:
    return v.to_i32()

fn read_sample_count() -> i64:
    val sample = CountSample(warmup_count: as_i32(0), sample_count: as_i32(0))
    if sample.sample_count == 0:
        return 0
    return 99
"#;
    let jit = jit_compile(source).unwrap();
    let result = unsafe { jit.call_i64_void("read_sample_count").unwrap() };
    assert_eq!(result, 0);
}

#[test]
fn test_jit_static_provider_resolves_generic_rt_len() {
    simple_runtime::register_static_runtime_symbols();
    let provider = static_provider();
    assert!(
        provider.get_symbol("rt_len").is_some(),
        "rt_len must be registered so dynamic len() lowering does not NULL-jump in JIT"
    );
    assert!(
        provider.get_symbol("rt_time_now_unix_micros").is_some(),
        "rt_time_now_unix_micros must be registered so timing helpers do not NULL-jump in JIT"
    );
    assert!(
        provider.get_symbol("rt_struct_alloc").is_some(),
        "rt_struct_alloc must be registered so struct-bearing frontend modules do not de-JIT"
    );
}

#[test]
fn test_jit_integer_chr_uses_registered_runtime_symbol() {
    // The method-call codegen must use the canonical `rt_char_from_code`
    // provider.  Its legacy implementation spelling (`text_dot_from_char_code`)
    // is deliberately not in the static provider manifest, so compiling this
    // exact `.chr()` shape fails under strict JIT if codegen bypasses the
    // runtime-symbol ownership boundary.
    simple_runtime::register_static_runtime_symbols();
    let provider = static_provider();
    assert!(provider.get_symbol("rt_char_from_code").is_some());
    assert!(provider.get_symbol("text_dot_from_char_code").is_none());

    let source = r#"
fn codepoint_len() -> i64:
    val code: i64 = 65
    val rendered = code.chr()
    rendered.len()
"#;
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse chr fixture");
    let hir_module = hir::lower(&ast).expect("HIR lower chr fixture");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower chr fixture");

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    jit.compile_module(&mir_module)
        .expect("integer chr must resolve through rt_char_from_code");
    let result = unsafe { jit.call_i64_void("codepoint_len") }.expect("run chr fixture");
    assert_eq!(result, 1);
}

#[test]
fn test_jit_sffi_env_i64_alias_uses_registered_runtime_provider() {
    // Flattened `use std.sffi.system (env_get_i64 as sffi_env_get_i64)`
    // preserves its import alias at the call site.  That spelling must route
    // to the canonical registered provider rather than becoming an unresolved
    // JIT import (which strict mode correctly rejects).
    simple_runtime::register_static_runtime_symbols();
    let provider = static_provider();
    assert!(provider.get_symbol("rt_env_get_i64").is_some());
    assert!(provider.get_symbol("sffi_env_get_i64").is_none());

    let source = r#"
@unsafe(reason: "test runtime ABI", capabilities: [ffi])
extern fn sffi_env_get_i64(key: text, default_value: i64) -> i64

fn env_helper() -> i64:
    sffi_env_get_i64("SIMPLE_JIT_SFFI_ENV_I64_ABSENT", 41)
"#;
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse env alias fixture");
    let hir_module = hir::lower(&ast).expect("HIR lower env alias fixture");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower env alias fixture");

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    jit.compile_module(&mir_module)
        .expect("env alias must not become an unresolved JIT import");
    let result = unsafe { jit.call_i64_void("env_helper") }.expect("run env alias fixture");
    assert_eq!(result, 41);
}

// Regression: an f64 function-call result was corrupted at the call boundary.
// The uniform i64 return ABI carries an f64 return as raw bits, but the return
// terminator value-converted it (fcvt_to_sint: `return 21.5` -> integer 21), and
// MirInst::Call results were left unstamped so f64 consumers treated the i64 bits
// as an integer. Result: an f64 call result bound to a local, fed into a binop,
// or passed as an argument came out as ~0.0 / garbage. Fixed in
// codegen/instr/body.rs (Return bitcast + build_vreg_types f64 stamping).
#[test]
fn test_jit_f64_call_result_value() {
    let source = r#"
fn half() -> f64:
    return 21.5
fn add(a: f64, b: f64) -> f64:
    return a + b
fn consume(v: f64) -> i64:
    if v > 5.0:
        return 1
    return 0
fn first(xs: [f64]) -> f64:
    return xs[0]
fn main() -> i64:
    var score = 0
    val x = half()
    if x > 5.0:
        score = score + 1
    if half() + half() > 42.0:
        score = score + 1
    if add(1.5, 2.25) > 3.0:
        score = score + 1
    if consume(half()) > 0:
        score = score + 1
    val values = [0.1, 0.2, 0.3]
    if first(values) == 0.1:
        score = score + 1
    return score
"#;
    let jit = jit_compile(source).unwrap();
    let result = unsafe { jit.call_i64_void("main").unwrap() };
    assert_eq!(
        result, 5,
        "all 5 f64 call-result cases (bound local, binop of two calls, binop on \
         params, call result as fn arg, inline array-element return compare) must be correct; got score {}",
        result
    );
}

// Regression: an f64 call result passed to print() showed 0.0 because the result
// carried mangled bits and was boxed as an integer. With the fix print(half())
// formats the real value.
#[test]
fn test_jit_f64_call_result_print() {
    use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

    let mut jit = JitCompiler::new_static().unwrap();
    let mut parser = simple_parser::Parser::new(
        "fn half() -> f64:\n    return 21.5\nfn main() -> i64:\n    print(half())\n    return 0\n",
    );
    let ast = parser.parse().expect("parse failed");
    let hir_module = crate::hir::lower(&ast).expect("hir lower failed");
    let mir_module = crate::mir::lower_to_mir(&hir_module).expect("mir lower failed");
    jit.compile_module(&mir_module).unwrap();

    rt_capture_stdout_start();
    let result = unsafe { jit.call_i64_void("main").unwrap() };
    let captured = rt_capture_stdout_stop();

    assert_eq!(result, 0);
    assert_eq!(
        captured.trim(),
        "21.5",
        "print() of an f64 call result must format the value, got: '{}'",
        captured
    );
}

// Regression coverage for:
//   doc/08_tracking/bug/seed_jit_app_module_function_call_segfaults_windows_2026-09-13.md
//   doc/08_tracking/bug/seed_jit_function_local_use_segfaults_2026-09-13.md
//
// Root cause: on Windows, `dlsym_resolves` unconditionally returned `true`
// ("Conservative on Windows: assume resolvable"), so `jit_import_resolves`
// could never say a directly-called `Linkage::Import` was unresolvable and
// `unresolved_imports_called` never fired on that platform. A call to a
// cross-module Simple function symbol that cranelift-jit itself cannot
// resolve (no registered runtime symbol, no process/CRT export — exactly the
// shape of an `app.*`-module function call, or a function reached only
// through a function-local `use`) therefore finalized with a NULL GOT slot
// and SIGSEGV'd on first call, with nothing printed to stderr. The fix makes
// `dlsym_resolves` on Windows actually probe resolvability via
// `GetProcAddress`, mirroring cranelift-jit's own Windows fallback resolver
// (`cranelift-jit::backend::lookup_with_dlsym`), so the existing guard can
// do its job on Windows exactly as it already does on Unix.
#[cfg(windows)]
#[test]
fn dlsym_resolves_rejects_a_nonexistent_symbol_on_windows() {
    assert!(
        !super::dlsym_resolves("simple_seed_jit_bug_nonexistent_symbol_zzqq"),
        "a symbol name that is not a registered runtime symbol and not a real \
         process/CRT export must NOT be reported as resolvable, or the \
         unresolved-import guard can never fire on Windows"
    );
    assert!(
        super::dlsym_resolves("malloc"),
        "a genuine C runtime export must still resolve, so the guard does not \
         force unnecessary interpreter fallbacks for symbols that really link"
    );
}

#[test]
fn test_jit_unresolved_extern_call_refuses_to_finalize_instead_of_null_jumping() {
    // End-to-end shape of both bug reports: a direct call to an extern whose
    // name resolves to neither a registered runtime symbol nor a real
    // process/CRT export. `compile_module` must refuse (Err) so the driver
    // falls back to the interpreter, matching non-Windows and AOT behaviour —
    // never finalize a NULL import and let the first call SIGSEGV.
    simple_runtime::register_static_runtime_symbols();
    let provider = static_provider();
    assert!(provider
        .get_symbol("simple_seed_jit_bug_nonexistent_symbol_zzqq")
        .is_none());

    let source = r#"
@unsafe(reason: "test unresolved extern", capabilities: [ffi])
extern fn simple_seed_jit_bug_nonexistent_symbol_zzqq(x: i64) -> i64

fn caller() -> i64:
    simple_seed_jit_bug_nonexistent_symbol_zzqq(1)
"#;
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse unresolved-extern fixture");
    let hir_module = hir::lower(&ast).expect("HIR lower unresolved-extern fixture");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower unresolved-extern fixture");

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    let result = jit.compile_module(&mir_module);
    assert!(
        result.is_err(),
        "an extern call that would NULL-jump at finalize time must be refused here, \
         not silently accepted and left to SIGSEGV on first call"
    );
}

#[test]
fn test_jit_unresolved_cross_module_simple_fn_error_names_the_cause() {
    // jit_silent_interpreter_fallback_on_unresolved_extern: a call to a Simple
    // function defined in ANOTHER module (e.g. `crypto_text_to_bytes`) is an
    // undeclared import in the per-module JIT. The refusal must say so
    // explicitly (not just "unresolved external symbol"), so the
    // whole-module interpreter demotion is diagnosable from the message alone.
    simple_runtime::register_static_runtime_symbols();
    let source = r#"
@unsafe(reason: "test unresolved cross-module fn", capabilities: [ffi])
extern fn simple_seed_xmodule_fn_zzqq(x: i64) -> i64

fn caller() -> i64:
    simple_seed_xmodule_fn_zzqq(1)
"#;
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse fixture");
    let hir_module = hir::lower(&ast).expect("HIR lower fixture");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower fixture");

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    let err = format!("{:?}", jit.compile_module(&mir_module).expect_err("must refuse"));
    assert!(
        err.contains("cross-module Simple function"),
        "error must classify a non-runtime unresolved import as a cross-module \
         Simple function limitation, got: {err}"
    );
    assert!(
        super::unresolved_import_kind("rt_some_runtime_fn").contains("runtime extern"),
        "rt_* names are runtime externs"
    );
}

#[test]
fn test_jit_import_resolves_agrees_with_seed_symbol_table_and_registers_bounded_bytes() {
    simple_runtime::register_static_runtime_symbols();
    let provider = static_provider();
    let table = super::seed_jit_runtime_symbol_table(provider.as_ref());

    assert!(
        table
            .iter()
            .any(|&(name, ptr)| name == "rt_process_run_bounded_bytes" && !ptr.is_null()),
        "rt_process_run_bounded_bytes must be registered in seed_jit_runtime_symbol_table"
    );
    assert!(
        super::jit_import_resolves(provider.as_ref(), "rt_process_run_bounded_bytes"),
        "rt_process_run_bounded_bytes must resolve for JIT"
    );
    // An elf_utils symbol absent from RUNTIME_SYMBOL_NAMES is bound by
    // with_provider's elf_utils lookup fn, so it resolves without dlsym; a name
    // that nothing defines still does not.
    assert!(
        super::jit_import_resolves_without_dlsym(provider.as_ref(), "rt_cranelift_new_module"),
        "elf_utils-only symbol must resolve through with_provider's lookup fn"
    );
    if !super::dlsym_resolves("rt_definitely_not_a_runtime_symbol_jitsyms") {
        assert!(
            !super::jit_import_resolves(provider.as_ref(), "rt_definitely_not_a_runtime_symbol_jitsyms"),
            "an undefined symbol must not claim JIT resolvability"
        );
    }
}

#[test]
fn test_jit_calls_rt_process_run_bounded_bytes_without_null_jump() {
    simple_runtime::register_static_runtime_symbols();
    let source = r#"
@unsafe(reason: "test rt_process_run_bounded_bytes JIT registration", capabilities: [ffi])
extern fn rt_process_run_bounded_bytes(cmd: text, args: [text], timeout_ms: i64, max_output_bytes: i64) -> ([u8], [u8], i64)

fn caller() -> i64:
    val res = rt_process_run_bounded_bytes("nonexistent_cmd", [], -1, 65536)
    res.2
"#;
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse bounded_bytes fixture");
    let hir_module = hir::lower(&ast).expect("HIR lower bounded_bytes fixture");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower bounded_bytes fixture");

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    jit.compile_module(&mir_module)
        .expect("compile bounded_bytes caller in JIT");
    let status = unsafe { jit.call_i64_void("caller").expect("execute caller in JIT") };
    assert_eq!(status, -1, "negative timeout_ms must return early with exit code -1");
}

/// Lenient HIR lowering, the mode `simple run` uses: memory-safety findings
/// such as `var` over a shared type are warnings, not errors.
fn jit_compile_lenient(source: &str) -> JitResult<JitCompiler> {
    let ast = Parser::new(source).parse().expect("parse failed");
    let hir_module = hir::lower_lenient(&ast).expect("hir lower failed");
    let mir_module = lower_to_mir(&hir_module).expect("mir lower failed");
    let mut jit = JitCompiler::new()?;
    jit.compile_module(&mir_module)?;
    Ok(jit)
}

/// `if x.is_none(): return` narrows `x` to its payload for the rest of the
/// block. The JIT used to keep the Option word, so passing `x` to a
/// struct/trait parameter read the Some box (`b.id` gave 1 for 42) and trait
/// dispatch missed the vtable (exit 70).
const GUARD_NARROW_SOURCE: &str = "trait Backend:\n    fn code() -> i64\n\nstruct Soft:\n    id: i64\n\nimpl Backend for Soft:\n    fn code() -> i64:\n        self.id + 1000\n\nclass Sink:\n    var backend: Backend\n\nstruct Holder:\n    active: Soft?\n\nfn take(b: Soft) -> i64:\n    b.id\n\nfn dispatch(b: Backend) -> i64:\n    b.code()\n\nfn via_param(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    take(o)\n\nfn via_var(h: Holder) -> i64:\n    val active = h.active\n    if active.is_none():\n        return -1\n    var parent = active\n    val s = Sink(backend: parent)\n    s.backend = parent\n    dispatch(parent) + s.backend.code()\n\nfn via_not_exists(o: Soft?) -> i64:\n    if not o.?:\n        return -1\n    dispatch(o)\n\nfn keeps_option_queries(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    var n = 0\n    if o.is_some():\n        n = n + 1\n    if o.is_none():\n        n = n + 100\n    n + o.unwrap().id + (o ?? Soft(id: 5)).id\n\nfn unguarded(o: Soft?) -> i64:\n    if o.is_none():\n        print \"absent\"\n    0\n\nfn p1() -> i64:\n    via_param(Some(Soft(id: 42)))\n\nfn p2() -> i64:\n    via_param(None)\n\nfn p3() -> i64:\n    via_var(Holder(active: Some(Soft(id: 42))))\n\nfn p4() -> i64:\n    via_var(Holder(active: None))\n\nfn p5() -> i64:\n    via_not_exists(Some(Soft(id: 7)))\n\nfn p6() -> i64:\n    keeps_option_queries(Some(Soft(id: 42)))\n\nfn p7() -> i64:\n    unguarded(Some(Soft(id: 42)))\n";

#[test]
fn early_return_is_none_guard_narrows_option_local_for_struct_and_trait_slots() {
    let jit = jit_compile_lenient(GUARD_NARROW_SOURCE).expect("guard-narrow fixture compiles in JIT");
    let run = |name: &str| unsafe { jit.call_i64_void(name).expect("execute in JIT") };
    assert_eq!(run("p1"), 42, "narrowed param passed to a struct param keeps its payload");
    assert_eq!(run("p2"), -1, "the guard still returns on None");
    assert_eq!(run("p3"), 2084, "narrowed var flows into trait field and trait param");
    assert_eq!(run("p4"), -1);
    assert_eq!(run("p5"), 1007, "`if not o.?: return` narrows like `is_none()`");
    assert_eq!(run("p6"), 1 + 42 + 42, "Option queries on the narrowed name keep their meaning");
    assert_eq!(run("p7"), 0, "a non-diverging guard does not narrow");
}

#[test]
fn test_jit_class_array_field_store_across_me_method() {
    let source = r#"
struct Vec3:
    x: i64
    y: i64
    z: i64

class Node3D:
    id: i64
    position: Vec3

class NodeStore3D:
    nodes: [Node3D?]
    generations: [i64]

    static fn create() -> NodeStore3D:
        NodeStore3D(nodes: [], generations: [])

    me create_node() -> i64:
        val idx = self.nodes.len()
        self.nodes.push(Node3D(id: idx, position: Vec3(x: 0, y: 0, z: 0)))
        self.generations.push(1)
        idx

    fn get_node(idx: i64) -> Node3D?:
        if idx < 0 or idx >= self.nodes.len():
            return None
        self.nodes[idx]

    me set_position(idx: i64, pos: Vec3) -> bool:
        val maybe_node = self.get_node(idx)
        if maybe_node == nil:
            return false
        if val Some(node) = maybe_node:
            val updated = Node3D(id: node.id, position: pos)
            self.nodes[idx] = updated
            return true
        false

fn probe() -> i64:
    var store = NodeStore3D.create()
    val idx = store.create_node()
    val x0 = match store.get_node(idx):
        case Some(node): node.position.x
        case None: -99
    val ok = store.set_position(idx, Vec3(x: 42, y: 7, z: 9))
    if not ok or x0 != 0:
        return -1
    val n = store.nodes[idx]
    val x1 = if val Some(node) = n:
        node.position.x
    else:
        -2
    val x2 = match store.get_node(idx):
        case Some(node): node.position.x
        case None: -3
    if x1 != 42:
        return -4
    x2
"#;
    let jit = jit_compile(source).expect("compile NodeStore3D fixture");
    let x = unsafe { jit.call_i64_void("probe").expect("run NodeStore3D probe") };
    assert_eq!(x, 42, "NodeStore3D.set_position write must be visible across method call");
}

#[test]
fn test_jit_list_index_assignment_untyped_param() {
    let source = r#"
fn mutate(mut s: any) -> any:
    s[2] = s[0] ^ s[1]
    s

fn probe() -> i64:
    var s = [3, 5, 0]
    val out = mutate(s)
    val direct = out[2]
    val got = match out.get(2):
        case Some(v): v
        case None: -1
    direct * 100 + got
"#;
    let jit = jit_compile(source).expect("compile untyped list index assignment");
    let v = unsafe { jit.call_i64_void("probe").expect("run untyped list index assignment") };
    assert_eq!(v, 606, "3 ^ 5 == 6 via both out[2] and out.get(2) Option unwrap");
}

#[test]
fn test_jit_text_to_bytes_elements() {
    let source = r#"
fn probe() -> i64:
    val s = "abc"
    val b = s.to_bytes()
    b[0] * 10000 + b[1] * 100 + b[2]
"#;
    let jit = jit_compile(source).expect("compile text.to_bytes fixture");
    let v = unsafe { jit.call_i64_void("probe").expect("run text.to_bytes") };
    assert_eq!(v, 97 * 10000 + 98 * 100 + 99);
}

#[test]
fn test_jit_f64_option_some_print_sink_and_user_none_arm() {
    let source = r#"
enum Q:
    Val(v: i64)
    None

fn classify(q: Q?) -> i64:
    match q:
        case None: 10
        case Some(_): 20

fn probe() -> i64:
    val a: Q? = Q.None
    val b: Q? = Some(Q.Val(7))
    val o: f64? = Some(1.5)
    val s = "{o}"
    if s.contains("1.5"):
        return classify(a) * 100 + classify(b)
    -1
"#;
    let jit = jit_compile(source).expect("compile f64 option print & user None arm");
    let v = unsafe { jit.call_i64_void("probe").expect("run f64 option & user None arm") };
    assert_eq!(v, 1020);
}

/// Shapes the guard narrowing must leave alone (the tail still needs the
/// Option view, or the guard does not prove presence) and the loop guards it
/// must handle. Each used to lower with narrowing off; a wrong narrowing
/// fails HIR lowering with SPL-PAT-001 ("found struct Soft").
const GUARD_NARROW_NEGATIVE_SOURCE: &str = "struct Soft:\n    id: i64\n\nfn take(b: Soft) -> i64:\n    b.id\n\nfn alias_is_some(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    val a = o\n    val b = a\n    if b.is_some():\n        return 42\n    0\n\nfn alias_match(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    val a = o\n    match a:\n        Some(s): s.id\n        nil: 0\n\nfn alias_if_val(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    val a = o\n    if val Some(s) = a:\n        return s.id\n    0\n\nfn after_assert(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    assert o.is_some()\n    42\n\nfn after_defer(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    defer:\n        print o.is_some()\n    42\n\nfn else_guard(o: Soft?) -> i64:\n    var n = 0\n    if o.is_none():\n        return -1\n    else:\n        n = 1\n    if o.is_some():\n        n = n + 41\n    n\n\nfn elif_guard(o: Soft?, flag: bool) -> i64:\n    if o.is_none():\n        return -1\n    elif flag:\n        print \"flag\"\n    if o.is_some():\n        return 42\n    0\n\nfn match_after_guard(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    match o:\n        Some(s): s.id\n        nil: 0\n\nfn if_val_after_guard(o: Soft?) -> i64:\n    if o.is_none():\n        return -1\n    if val s = o:\n        return s.id\n    0\n\nfn continue_guard(xs: [Soft?]) -> i64:\n    var total = 0\n    for x in xs:\n        if x.is_none():\n            continue\n        total = total + take(x)\n    total\n\nfn break_guard(xs: [Soft?]) -> i64:\n    var total = 0\n    for x in xs:\n        if x.is_none():\n            break\n        total = total + take(x)\n    total\n\nfn reassigned_after_guard(start: Soft?) -> i64:\n    var o = start\n    if o.is_none():\n        return -1\n    o = None\n    if o.is_none():\n        return 42\n    0\n\nfn s42() -> Soft?:\n    Some(Soft(id: 42))\n\nfn list() -> [Soft?]:\n    [Some(Soft(id: 1)), Some(Soft(id: 2)), None, Some(Soft(id: 4))]\n\nfn n1() -> i64:\n    alias_is_some(s42())\n\nfn n2() -> i64:\n    alias_match(s42())\n\nfn n3() -> i64:\n    alias_if_val(s42())\n\nfn n4() -> i64:\n    after_assert(s42())\n\nfn n5() -> i64:\n    after_defer(s42())\n\nfn n6() -> i64:\n    else_guard(s42())\n\nfn n7() -> i64:\n    elif_guard(s42(), false)\n\nfn n8() -> i64:\n    match_after_guard(s42())\n\nfn n9() -> i64:\n    if_val_after_guard(s42())\n\nfn n10() -> i64:\n    continue_guard(list())\n\nfn n11() -> i64:\n    break_guard(list())\n\nfn n12() -> i64:\n    reassigned_after_guard(s42())\n";

#[test]
fn absence_guard_narrowing_keeps_option_view_for_aliases_statements_and_non_diverging_guards() {
    let jit = jit_compile_lenient(GUARD_NARROW_NEGATIVE_SOURCE).expect("negative guard-narrow fixture compiles in JIT");
    let run = |name: &str| unsafe { jit.call_i64_void(name).expect("execute in JIT") };
    assert_eq!(run("n1"), 42, "alias chain `val a = o; val b = a` keeps `b.is_some()`");
    assert_eq!(run("n2"), 42, "`match` on an alias keeps the Option view");
    assert_eq!(run("n3"), 42, "`if val Some(s) = alias` keeps the Option view");
    assert_eq!(run("n4"), 42, "`assert o.is_some()` is walked");
    assert_eq!(run("n5"), 42, "a `defer` block is walked");
    assert_eq!(run("n6"), 42, "a guard with `else` does not narrow");
    assert_eq!(run("n7"), 42, "a guard with `elif` does not narrow");
    assert_eq!(run("n8"), 42, "`match o` after the guard keeps the Option view");
    assert_eq!(run("n9"), 42, "`if val s = o` after the guard keeps the Option view");
    assert_eq!(run("n10"), 7, "`continue` guard narrows the loop binding");
    assert_eq!(run("n11"), 3, "`break` guard narrows the loop binding");
    assert_eq!(run("n12"), 42, "reassignment after the guard keeps the Option type");
}

#[test]
fn f64_mod_is_truncated_in_jit() {
    let source = "
fn rem_of(a: f64, b: f64) -> f64:
    a % b

fn probe() -> i64:
    if rem_of(-17.0, 5.0) == -2.0 and rem_of(7.0, -3.0) == 1.0:
        return 1
    0
";
    let jit = jit_compile(source).expect("compile f64 % in JIT");
    let rem_bits = |a: f64, b: f64| -> f64 {
        let raw = unsafe { jit.call_i64_i64_i64("rem_of", a.to_bits() as i64, b.to_bits() as i64) }
            .expect("call rem_of");
        f64::from_bits(raw as u64)
    };
    assert_eq!(rem_bits(-17.0, 5.0), -2.0);
    assert_eq!(rem_bits(7.0, -3.0), 1.0);
    assert_eq!(rem_bits(-7.5, 2.0), -1.5);
    assert_eq!(rem_bits(7.5, -2.0), 1.5);
    assert_eq!(rem_bits(-7.5, -2.0), -1.5);
    assert_eq!(rem_bits(17.0, 5.0), 2.0);
    assert_eq!(unsafe { jit.call_i64_void("probe").expect("call probe") }, 1);
}

#[test]
fn test_jit_some_empty_text_and_ok_empty_text_presence() {
    let source = r#"
fn f_some() -> text?:
    Some("")

fn f_ok_empty() -> Result<text, text>:
    Ok("")

fn f_ok_nonempty() -> Result<text, text>:
    Ok("x")

fn probe() -> i64:
    val a = f_some()
    val b: text? = ""
    val c = f_ok_empty()
    val d = f_ok_nonempty()
    val ra = if a.?: 1 else: 0
    val rb = if b.?: 1 else: 0
    val rc = if c.?: 1 else: 0
    val rd = if d.?: 1 else: 0
    ra * 1000 + rb * 100 + rc * 10 + rd
"#;
    let jit = jit_compile(source).expect("compile empty text presence fixture");
    let v = unsafe { jit.call_i64_void("probe").expect("run empty text presence fixture") };
    assert_eq!(v, 1001, "expected Some(\"\")=1, bare \"\"=0, Ok(\"\")=0, Ok(\"x\")=1");
}

#[test]
fn presence_narrowed_trait_args_keep_vtable_and_any_keeps_option() {
    let source = r#"
trait Backend:
    fn code() -> i64

struct Soft:
    id: i64

impl Backend for Soft:
    fn code() -> i64:
        self.id + 1000

fn dispatch_prior(b: Backend) -> i64:
    b.code()

fn take_any_is_some(x: any) -> i64:
    if x.?:
        1
    else:
        0

fn take_opt_trait_present(b: Backend?) -> i64:
    if b.is_some():
        10
    else:
        0

fn via_named_and_forward(o: Soft?) -> i64:
    if not o.?:
        return -1
    val a = dispatch_prior(b: o)
    val b = dispatch_fwd(o)
    val c = take_any_is_some(o)
    val d = take_opt_trait_present(o)
    a + b + c + d

fn dispatch_fwd(b: Backend) -> i64:
    b.code()

fn probe() -> i64:
    via_named_and_forward(Some(Soft(id: 7)))
"#;
    let jit = jit_compile_lenient(source).expect("compile trait/any narrowing fixture");
    let v = unsafe { jit.call_i64_void("probe").expect("execute trait/any narrowing fixture") };
    assert_eq!(v, 1007 + 1007 + 1 + 10);
}

#[test]
fn presence_narrowed_trait_args_in_methods_dyn_and_static() {
    let source = r#"
trait Backend:
    fn code() -> i64

trait Runner:
    fn run_trait(b: Backend) -> i64

struct Soft:
    id: i64

impl Backend for Soft:
    fn code() -> i64:
        self.id + 100

struct StructRunner:
    bias: i64

impl StructRunner:
    fn run(b: Backend) -> i64:
        self.bias + b.code()

    fn take_opt(b: Backend?) -> i64:
        if b.is_some():
            20
        else:
            0

    fn take_any(x: any) -> i64:
        if x.?:
            3
        else:
            0

    static fn run_static(b: Backend) -> i64:
        b.code() + 200

impl Runner for StructRunner:
    fn run_trait(b: Backend) -> i64:
        self.bias + b.code() + 300

class ClassRunner:
    bias: i64

impl ClassRunner:
    fn run(b: Backend) -> i64:
        self.bias + b.code() + 400

fn dispatch_dyn(b: dyn Backend) -> i64:
    b.code() + 500

fn take_opt_dyn(b: (dyn Backend)?) -> i64:
    if b.is_some():
        40
    else:
        0

fn via_trait_runner(tr: Runner, o: Soft?) -> i64:
    if not o.?:
        return -1
    val t1 = tr.run_trait(o)
    val t2 = tr.run_trait(b: o)
    t1 + t2

fn check_all(o: Soft?) -> i64:
    if not o.?:
        return -1
    val sr = StructRunner(bias: 1)
    val cr = ClassRunner(bias: 2)
    val s1 = sr.run(o)
    val s2 = sr.run(b: o)
    val s3 = sr.take_opt(o)
    val s4 = sr.take_any(o)
    val c1 = cr.run(o)
    val st1 = StructRunner.run_static(o)
    val st2 = StructRunner.run_static(b: o)
    val d1 = dispatch_dyn(o)
    val d2 = take_opt_dyn(o)
    val tr = via_trait_runner(sr, o)
    s1 + s2 + s3 + s4 + c1 + st1 + st2 + d1 + d2 + tr

fn probe() -> i64:
    check_all(Some(Soft(id: 7)))
"#;
    let jit = jit_compile_lenient(source).expect("compile trait/method/static/dyn narrowing fixture");
    let v = unsafe { jit.call_i64_void("probe").expect("execute trait/method/static/dyn narrowing fixture") };
    let expected = (1 + 107)
        + (1 + 107)
        + 20
        + 3
        + (2 + 107 + 400)
        + (107 + 200)
        + (107 + 200)
        + (107 + 500)
        + 40
        + ((1 + 107 + 300) + (1 + 107 + 300));
    assert_eq!(v, expected);
}

/// Bug `seed_jit_import_resolves_shadows_jit_sandbox_2026-12-24`:
/// In a seed linked with `--export-dynamic`, all 14 refusing `rt_jit_*` twins
/// in `simple_runtime::jit_sandbox_twins` are process-exported symbols. Both
/// `jit_import_resolves` and `dlsym_resolves` / `dlsym_lookup` must refuse all
/// 14 so JIT-compiled callers route through the interpreter bridge to the live
/// sandbox instead of silently binding the refusing twins.
#[test]
fn jit_import_resolves_and_dlsym_refuse_all_14_jit_sandbox_twins() {
    simple_runtime::register_static_runtime_symbols();
    let provider = static_provider();
    const ALL_14_SANDBOX_TWINS: &[&str] = &[
        "rt_jit_sandbox_create",
        "rt_jit_sandbox_set_budget",
        "rt_jit_sandbox_compile",
        "rt_jit_sandbox_has_function",
        "rt_jit_sandbox_arg_i64",
        "rt_jit_sandbox_invoke",
        "rt_jit_sandbox_result_i64",
        "rt_jit_sandbox_error",
        "rt_jit_sandbox_steps_used",
        "rt_jit_sandbox_cleanup",
        "rt_jit_compile_ir",
        "rt_jit_ir_function_count",
        "rt_jit_call_desc",
        "rt_jit_entry_count",
    ];
    for sym in ALL_14_SANDBOX_TWINS {
        assert!(
            super::is_interpreter_only_jit_sandbox_extern(sym),
            "{sym} must be classified as interpreter-only JIT sandbox extern"
        );
        assert!(
            !super::jit_import_resolves(provider.as_ref(), sym),
            "jit_import_resolves must refuse {sym}"
        );
        assert!(
            !super::dlsym_resolves(sym),
            "dlsym_resolves must refuse {sym}"
        );
        assert!(
            super::dlsym_lookup(sym).is_none(),
            "dlsym_lookup must return None for {sym}"
        );
    }
}

/// Bug `seed_jit_check_refuses_every_file_with_a_type_name_2026-12-31`:
/// End-to-end Cranelift JIT regression test reproducing `parser_types_expr.spl`
/// (`rt_tuple_get<T>(tuple: i64, index: i64) -> T?` called through
/// `_sffi_tuple_get(tuple: any, index: i64)`) flattened alongside `rt_prims.spl`
/// (`extern fn rt_tuple_get(pair: (i64, i64), index: i64) -> i64`).
/// Before the fix, `rt_prims.spl` overwrote `extern_param_types["rt_tuple_get"]`
/// to `[Tuple(i64, i64), i64]`, causing MIR to skip unboxing `tuple: any` back
/// to raw `i64` and passing an int-boxed word (`payload << 3`) to `rt_tuple_get`.
#[test]
fn flattened_conflicting_rt_tuple_get_param_types_extract_named_type_on_jit() {
    use simple_parser::ast::{Attribute, Node};

    simple_runtime::register_static_runtime_symbols();
    let tag_items = |source: &str, owner: &str| -> Vec<Node> {
        let parsed = Parser::new(source).parse().expect("parse");
        parsed
            .items
            .into_iter()
            .map(|mut item| {
                let make_attr = |span| Attribute {
                    span,
                    name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                    value: None,
                    args: None,
                    named_args: None,
                };
                match &mut item {
                    Node::Function(f) => crate::interpreter::tag_function_module_owner(f, owner),
                    Node::Extern(e) => e.attributes.push(make_attr(e.span)),
                    Node::Enum(e) => e.attributes.push(make_attr(e.span)),
                    _ => {}
                }
                item
            })
            .collect()
    };

    let frontend_mod = r#"
extern fn rt_enum_payload<T>(value: T) -> i64
extern fn rt_enum_discriminant<T>(value: T) -> i64
extern fn rt_tuple_get<T>(tuple: i64, index: i64) -> T?

@always_inline
fn _sffi_tuple_get<T>(tuple: any, index: i64) -> T?:
    unsafe:
        rt_tuple_get<T>(tuple, index)

enum ProbeTypeKind:
    Named(text, [i64])
    Infer

fn probe_named_name(kind: ProbeTypeKind) -> text:
    if rt_enum_discriminant(kind) != rt_enum_discriminant(ProbeTypeKind.Named("", [])):
        return ""
    val payload = rt_enum_payload(kind)
    if payload == nil:
        return ""
    if val name = _sffi_tuple_get<text>(payload, 0):
        return name
    ""
"#;

    let rt_prims_mod = r#"
extern fn rt_tuple_get(pair: (i64, i64), index: i64) -> i64

fn prim_first(pair: (i64, i64)) -> i64:
    rt_tuple_get(pair, 0)
"#;

    let entry_src = r#"
fn probe() -> i64:
    val k = ProbeTypeKind.Named("i64", [])
    val nm = probe_named_name(k)
    if nm == "i64":
        return 1
    0
"#;

    let mut entry = Parser::new(entry_src).parse().expect("parse entry");
    entry.items.extend(tag_items(frontend_mod, "parser_types_expr.spl"));
    // Loaded LAST: under last-wins extern_param_types this overwrote rt_tuple_get param 0 to (i64, i64).
    entry.items.extend(tag_items(rt_prims_mod, "rt_prims.spl"));

    let hir_module = hir::lower(&entry).expect("HIR lower flattened unit");
    let mir_module = lower_to_mir(&hir_module).expect("MIR lower flattened unit");
    let mut jit = JitCompiler::new_static().expect("create static JIT");
    jit.compile_module(&mir_module).expect("compile flattened unit on JIT");
    let ok = unsafe { jit.call_i64_void("probe").expect("execute probe on JIT") };
    assert_eq!(ok, 1, "probe_named_name(Named(\"i64\", [])) must return \"i64\" on JIT");
}
