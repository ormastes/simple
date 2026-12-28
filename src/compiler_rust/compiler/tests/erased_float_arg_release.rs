//! Calling a non-escaping function with an `f64` or `f64?` argument into an
//! untyped (`ANY`) parameter releases the caller's temporary `HeapFloat` box
//! via `rt_float_release_fresh` after the call returns, preventing O(calls) heap
//! growth in loops.
//! Bug: seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27.

use std::collections::HashSet;
use std::fs;
use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_runtime::value::heap::{rt_heap_live_count_by_kind, HeapObjectType};

/// Serialize JIT runs in this binary so process-global `rt_heap_live_count_by_kind`
/// deltas are not skewed by sibling tests allocating into `kept: [any]` concurrently.
static JIT_HEAP_LOCK: Mutex<()> = Mutex::new(());

fn lower(main: &str) -> Result<mir::MirModule, String> {
    lower_lane(main, false)
}

/// As the in-process JIT lowers it (`lower_to_mir_jit`).
fn lower_jit(main: &str) -> Result<mir::MirModule, String> {
    lower_lane(main, true)
}

fn lower_lane(main: &str, jit: bool) -> Result<mir::MirModule, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, main).unwrap();
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let mut lowerer = hir::Lowerer::with_lenient_mode();
    lowerer.set_lenient_types(true);
    let hir_module = lowerer.lower_module(&module).map_err(|e| e.to_string())?;
    if jit { mir::lower_to_mir_jit(&hir_module) } else { mir::lower_to_mir(&hir_module) }.map_err(|e| e.to_string())
}

fn float_release_calls(mir: &mir::MirModule, fn_name: &str) -> usize {
    let func = mir.functions.iter().find(|f| f.name == fn_name).expect(fn_name);
    func.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| {
            matches!(
                inst,
                MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_float_release_fresh")
            )
        })
        .count()
}

#[test]
fn emits_float_release_only_for_non_escaping_erased_param() {
    let mir = lower(
        "fn g(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn id(x):\n    x\n\nfn use_g(a: f64, b: f64?) -> i64:\n    g(a) + g(b)\n\nfn use_id(a: f64):\n    id(a)\n",
    )
    .expect("lowers");
    assert_eq!(float_release_calls(&mir, "use_g"), 2);
    assert_eq!(float_release_calls(&mir, "use_id"), 0);
}

#[test]
fn release_uses_the_plain_box_token_or_the_some_branch_token() {
    let module = lower(
        "fn g(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn use_g(a: f64, b: f64?) -> i64:\n    g(a) + g(b)\n\nfn id(x):\n    x\n\nfn keep(b: f64?):\n    id(b)\n",
    ).expect("lowers");
    let caller = module.functions.iter().find(|f| f.name == "use_g").unwrap();
    let instructions: Vec<_> = caller.blocks.iter().flat_map(|b| &b.instructions).collect();
    let mut tokens = Vec::new();
    for block in &caller.blocks {
        for (index, inst) in block.instructions.iter().enumerate() {
            if let MirInst::Call {
                dest: Some(token),
                target,
                args,
            } = inst
            {
                if target.name() == "rt_float_unscoped_token" {
                    assert!(matches!(index.checked_sub(1).map(|i| &block.instructions[i]),
                        Some(MirInst::BoxFloat { dest, .. }) if args.as_slice() == [*dest]));
                    tokens.push(*token);
                }
            }
        }
    }
    assert_eq!(tokens.len(), 2);
    let released: Vec<_> = instructions
        .iter()
        .filter_map(|inst| match inst {
            MirInst::Call { target, args, .. } if target.name() == "rt_float_release_fresh" => Some(args[0]),
            _ => None,
        })
        .collect();
    assert_eq!(released.len(), 2);
    assert!(tokens.contains(&released[0]), "plain float uses its creation token");
    let slot = instructions
        .iter()
        .find_map(|inst| match inst {
            MirInst::Load { dest, addr, .. } if *dest == released[1] => Some(*addr),
            _ => None,
        })
        .expect("optional release reads its branch's ownership token");
    let writes: Vec<_> = instructions
        .iter()
        .filter_map(|inst| match inst {
            MirInst::Store { addr, value, .. } if *addr == slot => Some(*value),
            _ => None,
        })
        .collect();
    assert_eq!(writes.len(), 2);
    assert!(instructions.iter().any(|inst| matches!(inst,
        MirInst::ConstInt { dest, value: 0 } if writes.contains(dest))));
    assert!(tokens.iter().any(|t| *t != released[0] && writes.contains(t)));
    let keep = module.functions.iter().find(|f| f.name == "keep").unwrap();
    assert!(!keep.blocks.iter().flat_map(|b| &b.instructions).any(|inst| matches!(
        inst, MirInst::Call { target, .. } if matches!(target.name(), "rt_float_unscoped_token" | "rt_float_release_fresh")
    )));
}

#[test]
fn jit_loop_over_erased_float_and_optional_float_does_not_leak_heap_floats() {
    let mir_module = lower_jit(
        "fn g(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn main() -> i64:\n    val a: f64 = 1.5\n    val b: f64 = 0.1\n    val opt_some: f64? = Some(0.1)\n    val opt_none: f64? = None\n    var acc: i64 = 0\n    var i: i64 = 0\n    while i < 20000:\n        acc = acc + g(a) + g(b) + g(opt_some) + g(opt_none)\n        i = i + 1\n    acc\n",
    )
    .expect("lowers");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir_module).expect("JIT compile");

    let _guard = JIT_HEAP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let live_before = rt_heap_live_count_by_kind(HeapObjectType::Float as i64);
    let enums_before = rt_heap_live_count_by_kind(HeapObjectType::Enum as i64);
    let result = unsafe { jit.call_i64_void("main").expect("run") };
    let live_after = rt_heap_live_count_by_kind(HeapObjectType::Float as i64);

    assert_eq!(result, 60000);
    assert!(
        live_after - live_before < 100,
        "expected O(1) live HeapFloats across 80000 erased calls, delta={}",
        live_after - live_before
    );
    // `opt_some` crosses the call as `Option::Some(HeapFloat)` and `opt_none`
    // as an `Option::None` box; both are the caller's temporaries too.
    let enums = rt_heap_live_count_by_kind(HeapObjectType::Enum as i64) - enums_before;
    assert!(enums < 2000, "Option wrappers leaked: delta={enums}");
}

fn calls_of(mir: &mir::MirModule, fn_name: &str, callee: &str) -> usize {
    let func = mir.functions.iter().find(|f| f.name == fn_name).expect(fn_name);
    func.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| matches!(inst, MirInst::Call { target, .. } if target.name() == callee))
        .count()
}

/// An optional that is not already a `Some` box (`None`, a flat `f64?`, an
/// `i64?`, ...) is turned into an `Option` box by the runtime for the call.
/// That box is the caller's temporary: released after a call that only reads
/// the parameter, kept when the parameter escapes.
/// Bug: seed_jit_option_wrapper_per_call_not_released_2026-12-22.
#[test]
fn coerced_optional_box_is_released_only_for_a_non_escaping_erased_param() {
    const SRC: &str = "fn g(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn id(x):\n    x\n\nfn use_g_int(n: i64?) -> i64:\n    g(n)\n\nfn use_g_float(f: f64?) -> i64:\n    g(f)\n\nfn use_id(n: i64?, f: f64?):\n    id(n)\n    id(f)\n";
    let mir = lower_jit(SRC).expect("lowers");
    assert_eq!(calls_of(&mir, "use_g_int", "rt_enum_release_fresh"), 1);
    // A native build keeps the coercion bare: its C runtime interns the box.
    let native = lower(SRC).expect("lowers");
    assert_eq!(calls_of(&native, "use_g_int", "rt_enum_release_fresh"), 0);
    assert_eq!(calls_of(&native, "use_g_float", "rt_float_release_fresh_unless_returned"), 0);
    // One enum release serves both branches of the `f64?` coercion; the
    // coerced branch's float payload is released unless it is the argument.
    assert_eq!(calls_of(&mir, "use_g_float", "rt_enum_release_fresh"), 1);
    assert_eq!(calls_of(&mir, "use_g_float", "rt_float_release_fresh_unless_returned"), 1);
    for release in ["rt_enum_release_fresh", "rt_float_release_fresh", "rt_float_release_fresh_unless_returned"] {
        assert_eq!(calls_of(&mir, "use_id", release), 0, "{release} after an escaping call");
    }
}

/// (declaration of `a`, whether `a` is present)
const COERCED_OPTIONALS: [(&str, i64); 8] = [
    ("val a: f64? = None", 0),
    ("val a: f64? = 0.1", 1),
    ("val a: f64? = Some(0.1)", 1),
    ("val a: i64? = None", 0),
    ("val a: i64? = 5", 1),
    ("val a: i64? = 0", 1),
    ("val a: bool? = false", 1),
    ("val a: text? = \"hi\"", 1),
];

#[test]
fn jit_loop_over_coerced_optionals_keeps_no_box_per_call() {
    const CALLS: i64 = 20000;
    for (declare, present) in COERCED_OPTIONALS {
        let mir_module = lower_jit(&format!(
            "fn g(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn main() -> i64:\n    {declare}\n    var acc: i64 = 0\n    var i: i64 = 0\n    while i < {CALLS}:\n        acc = acc + g(a)\n        i = i + 1\n    acc\n"
        ))
        .expect("lowers");
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir_module).expect("JIT compile");
        let _guard = JIT_HEAP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let enums_before = rt_heap_live_count_by_kind(HeapObjectType::Enum as i64);
        let floats_before = rt_heap_live_count_by_kind(HeapObjectType::Float as i64);
        let result = unsafe { jit.call_i64_void("main").expect("run") };
        let enums = rt_heap_live_count_by_kind(HeapObjectType::Enum as i64) - enums_before;
        let floats = rt_heap_live_count_by_kind(HeapObjectType::Float as i64) - floats_before;
        assert_eq!(result, CALLS * present, "{declare}");
        // Other tests of this binary allocate concurrently; a leak is one box per call.
        assert!(enums < CALLS / 10, "{declare}: {enums} Option boxes live after {CALLS} calls");
        assert!(floats < CALLS / 10, "{declare}: {floats} float boxes live after {CALLS} calls");
    }
}

/// The release must not reach a box the callee kept or returned, nor the
/// caller's own value: every later read still sees the same optional.
#[test]
fn jit_coerced_optionals_survive_escaping_calls_and_later_reads() {
    for (declare, present) in COERCED_OPTIONALS {
        let mir_module = lower_jit(&format!(
            "var kept: [any] = []\n\nfn keep(x) -> i64:\n    kept.push(x)\n    1\n\nfn id(x):\n    x\n\nfn count(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn main() -> i64:\n    {declare}\n    var acc: i64 = 0\n    var i: i64 = 0\n    while i < 2000:\n        acc = acc + keep(a)\n        val back = id(a)\n        acc = acc + count(back) * 10 + count(a) * 3\n        i = i + 1\n    var j: i64 = 0\n    while j < 2000:\n        acc = acc + count(kept[j]) * 100\n        j = j + 1\n    val still: i64 = if a.is_some(): 1000000 else: 0\n    acc + still\n"
        ))
        .expect("lowers");
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir_module).expect("JIT compile");
        let _guard = JIT_HEAP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let result = unsafe { jit.call_i64_void("main").expect("run") };
        assert_eq!(result, 2000 + present * (2000 * 13 + 2000 * 100 + 1000000), "{declare}");
    }
}

/// A deferred body, a lambda capture and a cast to anything but a native scalar keep the
/// same word alive past the call: neither callee may have its argument's
/// temporary released.
const ALIASING_CALLEES: &str = "var kept: [any] = []\n\nfn dfr(x) -> i64:\n    defer:\n        kept.push(x)\n    1\n\nfn use_dfr_i(n: i64?) -> i64:\n    dfr(n)\n\nfn use_dfr_f(n: f64?) -> i64:\n    dfr(n)\n\nfn use_dfr_plain(n: f64) -> i64:\n    dfr(n)\n\nfn mk(x):\n    \\y: x == y\n\nfn keep_i(x) -> i64?:\n    x as i64?\n\nfn keep_f(x) -> f64?:\n    x as f64?\n\nfn keep_b(x) -> bool?:\n    x as bool?\n\nfn keep_t(x) -> text?:\n    x as text?\n\nfn use_mk_i(n: i64?):\n    mk(n)\n\nfn use_mk_f(n: f64?):\n    mk(n)\n\nfn use_mk_plain(n: f64):\n    mk(n)\n\nfn use_keep_i(n: i64?) -> i64?:\n    keep_i(n)\n\nfn use_keep_f(n: f64?) -> f64?:\n    keep_f(n)\n\nfn use_keep_plain(n: f64) -> f64?:\n    keep_f(n)\n\nfn use_keep_b(n: bool?) -> bool?:\n    keep_b(n)\n\nfn use_keep_t(n: text?) -> text?:\n    keep_t(n)\n";

#[test]
fn a_captured_or_recast_erased_param_is_an_escape() {
    for mir in [lower_jit(ALIASING_CALLEES).expect("lowers"), lower(ALIASING_CALLEES).expect("lowers")] {
        for caller in [
            "use_dfr_i",
            "use_dfr_f",
            "use_dfr_plain",
            "use_mk_i",
            "use_mk_f",
            "use_mk_plain",
            "use_keep_i",
            "use_keep_f",
            "use_keep_plain",
            "use_keep_b",
            "use_keep_t",
        ] {
            for release in ["rt_enum_release_fresh", "rt_float_release_fresh", "rt_float_release_fresh_unless_returned"] {
                assert_eq!(calls_of(&mir, caller, release), 0, "{release} in {caller}");
            }
        }
    }
}

#[test]
fn jit_recast_optionals_are_read_after_later_allocations() {
    for (ty, declare, read, expected) in [
        ("i64?", "val a: i64? = 5", "k ?? -1", 5),
        ("i64?", "val a: i64? = None", "k ?? -1", -1),
        ("f64?", "val a: f64? = 0.5", "if (k ?? 0.0) == 0.5: 7 else: 0", 7),
        ("f64?", "val a: f64? = None", "if (k ?? 9.0) == 9.0: 7 else: 0", 7),
    ] {
        let mir_module = lower_jit(&format!(
            "fn keep(x) -> {ty}:\n    x as {ty}\n\nfn count(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn main() -> i64:\n    {declare}\n    val k = keep(a)\n    var acc: i64 = 0\n    var i: i64 = 0\n    while i < 2000:\n        val t: {ty} = a\n        acc = acc + count(t) + count(a)\n        i = i + 1\n    {read}\n"
        ))
        .expect("lowers");
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir_module).expect("JIT compile");
        let _guard = JIT_HEAP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let result = unsafe { jit.call_i64_void("main").expect("run") };
        assert_eq!(result, expected, "{declare}");
    }
}

const REPLACED_ADD: &str = r#"fn rt_any_add(x: any, y: any) -> any:
    x

fn read_add(x: any) -> any:
    x + x

fn direct() -> any:
    read_add(7.5)

fn main() -> i64:
    val add = \x: x + x
    val values: [f64] = [1.5, 3.5]
    val mapped = values.map(add)
    if mapped[0] == 1.5 and direct() == 7.5: 1 else: 0
"#;

#[test]
fn replaced_add_keeps_erased_arguments_and_callback_results_borrowed() {
    let module = lower(REPLACED_ADD).expect("lower source-defined erased add");
    let direct = module.functions.iter().find(|f| f.name == "direct").unwrap();
    assert!(direct.blocks.iter().flat_map(|b| &b.instructions).all(|inst|
        !matches!(inst, MirInst::Call { target, .. } if target.name() == "rt_float_unscoped_token")));
    let main = module.functions.iter().find(|f| f.name == "main").unwrap();
    assert!(!main.lambda_boundary_facts.is_empty());
    assert!(main.lambda_boundary_facts.values().all(|facts|
        !facts.fresh_result && !facts.consumed_params.iter().any(|&consumed| consumed)), "{:?}", main.lambda_boundary_facts);

    let mut jit = JitCompiler::new_static().unwrap();
    jit.compile_module(&module).unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 1);
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
#[test]
fn replaced_add_links_to_c_and_preserves_its_result() {
    use std::path::Path;
    use std::process::Command;
    use simple_compiler::codegen::Codegen;

    let module = lower(REPLACED_ADD).unwrap();
    let mut codegen = Codegen::new().unwrap();
    codegen.set_entry_module(true);
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("main.o");
    fs::write(&object, codegen.compile_module(&module).unwrap()).unwrap();
    let entry = dir.path().join("entry.c");
    fs::write(&entry, "#include <stdint.h>\nextern int64_t spl_main(void);\nint main(void) { return spl_main() != 1; }\n").unwrap();
    let runtime = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime");
    let binary = dir.path().join("replaced-add");
    let link = Command::new("clang")
        .args(["-std=gnu11", "-O1", "-ffunction-sections", "-fdata-sections", "-no-pie"])
        .arg(object).arg(entry).arg(runtime.join("runtime_native.c")).arg(runtime.join("runtime_legacy_core.c"))
        .args(["-Wl,--gc-sections", "-Wl,--allow-multiple-definition", "-lm", "-lpthread", "-o"])
        .arg(&binary).output().unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let result = Command::new(binary).output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
}

/// Bug: seed_jit_float_option_literal_and_field_leaks_2026-12-24.
/// Inline `Some(0.5)`, plain `0.5`, fresh `half(i)`, `opt(h)` forwarded into
/// `first(..., 1.0) * 2.0`, and `Slot<f64>(v: h)` must not leak `HeapFloat` or
/// `Option` boxes per iteration in JIT mode.
#[test]
fn jit_float_option_literal_plain_half_opt_and_slot_field_keep_bounded_boxes() {
    const CALLS: i64 = 20000;
    let mir_module = lower_jit(&format!(
        "struct Slot<A>:\n    v: A?\n\nfn first<A>(x: A?, d: A) -> A: x ?? d\nfn opt<A>(x: A?) -> A?: x\nfn half(i: i64) -> f64?: Some(0.5)\nfn half_flat(i: i64) -> f64?: 0.5\n\nfn main() -> i64:\n    val h = half(1)\n    val hf: f64? = 0.5\n    var s = 0.0\n    var i = 0\n    while i < {CALLS}:\n        s = s + first(Some(0.5), 9.0) + first(0.5, 9.0)\n        s = s + first(half(i), 1.0) + first(half_flat(i), 1.0)\n        s = s + first(opt(h), 1.0) * 2.0\n        s = s + first(opt(opt(h)), 1.0)\n        val y1 = Slot<f64>(v: h)\n        val y2 = Slot<f64>(v: hf)\n        val y3 = Slot<f64>(v: Some(0.5))\n        val y4 = Slot<f64>(v: 0.5)\n        val y5 = Slot<f64>(v: half(i))\n        i = i + 1\n    if s == {expected:.1}: 1 else: 0\n",
        expected = (CALLS as f64) * 3.5,
    ))
    .expect("lowers");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    let _guard = JIT_HEAP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let enums_before = rt_heap_live_count_by_kind(HeapObjectType::Enum as i64);
    let floats_before = rt_heap_live_count_by_kind(HeapObjectType::Float as i64);
    let result = unsafe { jit.call_i64_void("main").expect("run") };
    let enums = rt_heap_live_count_by_kind(HeapObjectType::Enum as i64) - enums_before;
    let floats = rt_heap_live_count_by_kind(HeapObjectType::Float as i64) - floats_before;
    assert_eq!(result, 1);
    assert!(enums < CALLS / 10, "Option boxes leaked across {CALLS} iterations: delta={enums}");
    assert!(floats < CALLS / 10, "HeapFloat boxes leaked across {CALLS} iterations: delta={floats}");
}

/// Escaping boundaries for `seed_jit_float_option_literal_and_field_leaks_2026-12-24`:
/// a `Slot<f64>` whose field is read non-scalarly, lent, or returned, a
/// non-forwarded or escaping `opt`, and an escaped return of `first(...)` must
/// all keep their boxes alive across subsequent churn.
#[test]
fn jit_escaping_slot_field_and_forwarded_opt_survive_churn() {
    let mir_module = lower_jit(
        "var kept: [any] = []\n\nstruct Slot<A>:\n    v: A?\n\nfn id<T>(x: T) -> T: x\nfn first<A>(x: A?, d: A) -> A: x ?? d\nfn opt<A>(x: A?) -> A?: x\nfn bad_opt<A>(x: A?) -> A?:\n    kept.push(x)\n    x\nfn half(i: i64) -> f64?: Some(1.25 + i)\nfn half_flat(i: i64) -> f64?: 2.25 + i\nfn make_slot(h: f64?) -> Slot<f64>: Slot<f64>(v: h)\nfn read_slot(s: Slot<f64>) -> f64: s.v ?? -1.0\n\nfn main() -> i64:\n    val h = half(1)\n    val y_read = Slot<f64>(v: h)\n    val zv = y_read.v\n    val y_lent = Slot<f64>(v: Some(3.5))\n    val lent_val = read_slot(y_lent)\n    val ret_slot = make_slot(Some(4.5))\n    val e_opt = opt(h)\n    val e_some = opt(Some(5.5))\n    val e_plain = opt(6.5)\n    val z_id_opt = id(opt(h))\n    val z_id_some = id(opt(Some(9.5)))\n    val z_def_opt = first(nil, opt(h))\n    val bad_res = first(bad_opt(Some(7.5)), 0.0)\n    val kept_any: any = first(opt(h), 0.0)\n    val kept_plain: any = first(8.5, 0.0)\n    val kept_half: any = first(half(2), 0.0)\n    val kept_flat: any = first(half_flat(3), 0.0)\n    var i = 0\n    var sink = 0.0\n    while i < 4000:\n        sink = sink + first(Some(0.5), 9.0) + first(0.5, 9.0) + first(opt(h), 1.0) * 2.0\n        val tmp = Slot<f64>(v: h)\n        i = i + 1\n    val ok1 = (zv ?? 0.0) == 2.25\n    val ok2 = lent_val == 3.5 and (ret_slot.v ?? 0.0) == 4.5\n    val ok3 = (e_opt ?? 0.0) == 2.25 and (e_some ?? 0.0) == 5.5 and (e_plain ?? 0.0) == 6.5\n    val ok4 = bad_res == 7.5 and ((kept[0] ?? 0.0) as f64) == 7.5\n    val ok5 = (kept_any as f64) == 2.25 and (kept_plain as f64) == 8.5\n    val ok6 = (kept_half as f64) == 3.25 and (kept_flat as f64) == 5.25\n    val ok7 = sink == 22000.0\n    val ok8 = (z_id_opt ?? 0.0) == 2.25 and (z_id_some ?? 0.0) == 9.5 and (z_def_opt ?? 0.0) == 2.25\n    if ok1 and ok2 and ok3 and ok4 and ok5 and ok6 and ok7 and ok8: 1 else: 0\n",
    )
    .expect("lowers");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    let _guard = JIT_HEAP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(unsafe { jit.call_i64_void("main").expect("run") }, 1);
}
