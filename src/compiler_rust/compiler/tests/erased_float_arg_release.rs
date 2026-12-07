//! Calling a non-escaping function with an `f64` or `f64?` argument into an
//! untyped (`ANY`) parameter releases the caller's temporary `HeapFloat` box
//! via `rt_float_release_fresh` after the call returns, preventing O(calls) heap
//! growth in loops.
//! Bug: seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27.

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_runtime::value::heap::{rt_heap_live_count_by_kind, HeapObjectType};

fn lower(main: &str) -> Result<mir::MirModule, String> {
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
    mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())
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
fn jit_loop_over_erased_float_and_optional_float_does_not_leak_heap_floats() {
    let mir_module = lower(
        "fn g(x) -> i64:\n    match x:\n        case Some(_): 1\n        case None: 0\n\nfn main() -> i64:\n    val a: f64 = 1.5\n    val b: f64 = 0.1\n    val opt_some: f64? = Some(0.1)\n    val opt_none: f64? = None\n    var acc: i64 = 0\n    var i: i64 = 0\n    while i < 20000:\n        acc = acc + g(a) + g(b) + g(opt_some) + g(opt_none)\n        i = i + 1\n    acc\n",
    )
    .expect("lowers");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir_module).expect("JIT compile");

    let live_before = rt_heap_live_count_by_kind(HeapObjectType::Float as i64);
    let result = unsafe { jit.call_i64_void("main").expect("run") };
    let live_after = rt_heap_live_count_by_kind(HeapObjectType::Float as i64);

    assert_eq!(result, 60000);
    assert!(
        live_after - live_before < 100,
        "expected O(1) live HeapFloats across 80000 erased calls, delta={}",
        live_after - live_before
    );
}
