//! Cranelift JIT (`lower_to_mir_jit`): a fresh text argument of an untyped
//! lambda is freed after the call when the body only reads that parameter
//! (`array_move::lambda_param_only_read`). The statement walker skipped
//! `loop:` and `defer:` bodies, so a parameter stored there was freed while
//! the store still held it.
//! Bug: seed_array_move_defer_bodies_unaudited_in_stmt_walkers_2026-12-23

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};

fn lower_jit(main: &str) -> mir::MirModule {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, main).unwrap();
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .expect("load");
    let mut lowerer = hir::Lowerer::with_lenient_mode();
    lowerer.set_lenient_types(true);
    let hir_module = lowerer.lower_module(&module).expect("HIR");
    mir::lower_to_mir_jit(&hir_module).expect("MIR")
}

/// Text frees and drops emitted in `main`.
fn text_frees(mir: &mir::MirModule) -> usize {
    let main = mir.functions.iter().find(|f| f.name == "main").expect("main");
    main.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|inst| {
            matches!(inst, mir::MirInst::Drop { .. })
                || matches!(inst, mir::MirInst::Call { target, .. }
                    if matches!(target.name(), "rt_string_release_fresh" | "rt_string_free"))
        })
        .count()
}

fn program(body: &str) -> String {
    format!(
        r#"var kept: [text] = []

fn main() -> i64:
    val f = \s:
{body}        "x" + "y"
    var i = 0
    while i < 3:
        val r = f("value-number-" + i.to_string())
        i = i + 1
    val j1 = "other-thing-x" + 7.to_string()
    val j2 = "other-thing-x" + 8.to_string()
    val j3 = "other-thing-x" + 9.to_string()
    if kept.len() != 3:
        return 4
    if kept[0] != "value-number-0":
        return 1
    if kept[1] != "value-number-1":
        return 2
    if kept[2] != "value-number-2":
        return 3
    return 42
"#
    )
}

const PLAIN: &str = "        kept.push(s)\n";
const IN_LOOP: &str = "        loop:\n            kept.push(s)\n            break\n";
const IN_DEFER: &str = "        defer:\n            kept.push(s)\n";
const IN_UNSAFE: &str = "        unsafe:\n            kept.push(s)\n";
const IN_NESTED_UNSAFE: &str = "        unsafe:\n            if true:\n                kept.push(s)\n";
const READ_IN_LOOP: &str = "        loop:\n            if s.len() > 100:\n                break\n            break\n";
const UNRELATED_UNSAFE_READ: &str = "        unsafe:\n            val _u = 1\n        if s.len() > 100:\n            return 1\n";

fn scalar_program(body: &str) -> String {
    format!(
        r#"var kept: [text] = []

fn main() -> i64:
    val f = \s:
{body}        0
    var i = 0
    while i < 3:
        val r = f("value-number-" + i.to_string())
        i = i + 1
    val j1 = "other-thing-x" + 7.to_string()
    val j2 = "other-thing-x" + 8.to_string()
    val j3 = "other-thing-x" + 9.to_string()
    if kept.len() != 3:
        return 4
    if kept[0] != "value-number-0":
        return 1
    if kept[1] != "value-number-1":
        return 2
    if kept[2] != "value-number-2":
        return 3
    return 42
"#
    )
}

#[test]
fn a_parameter_stored_in_a_loop_or_defer_body_is_not_freed_by_the_caller() {
    simple_runtime::register_static_runtime_symbols();
    let plain = text_frees(&lower_jit(&program(PLAIN)));
    for (name, body) in [("loop", IN_LOOP), ("defer", IN_DEFER)] {
        let mir = lower_jit(&program(body));
        assert_eq!(text_frees(&mir), plain, "`{name}:` body: the argument is kept, as by a plain `kept.push(s)`");
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir).expect("compile");
        assert_eq!(unsafe { jit.call_i64_void("main").expect("run") }, 42, "`{name}:` body");
    }
}

/// True if `main` emits an unconditional text release of the `IndirectCall`
/// argument in the same block as the call (i.e., `lambda_param_only_read`
/// classified the lambda parameter as read-only rather than keeping it).
fn call_block_unconditionally_releases_arg(mir: &mir::MirModule) -> bool {
    let main = mir.functions.iter().find(|f| f.name == "main").expect("main");
    for block in &main.blocks {
        let mut arg_vreg = None;
        for inst in &block.instructions {
            if let mir::MirInst::IndirectCall { args, .. } = inst {
                if let Some(&v) = args.first() {
                    arg_vreg = Some(v);
                }
            } else if let Some(v) = arg_vreg {
                match inst {
                    mir::MirInst::Drop { value, .. } if *value == v => return true,
                    mir::MirInst::Call { target, args, .. }
                        if matches!(target.name(), "rt_string_release_fresh" | "rt_string_free")
                            && args.first() == Some(&v) =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

/// Bug: seed_array_move_block_expression_not_walked_2026-12-23
#[test]
fn a_parameter_stored_in_an_unsafe_block_is_not_freed_by_the_caller() {
    simple_runtime::register_static_runtime_symbols();
    assert!(!call_block_unconditionally_releases_arg(&lower_jit(&scalar_program(PLAIN))));
    for (name, body) in [("unsafe", IN_UNSAFE), ("nested_unsafe", IN_NESTED_UNSAFE)] {
        let mir = lower_jit(&scalar_program(body));
        assert!(
            !call_block_unconditionally_releases_arg(&mir),
            "`{name}:` body must not unconditionally release the argument when parameter is stored inside unsafe block"
        );
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir).expect("compile");
        assert_eq!(unsafe { jit.call_i64_void("main").expect("run") }, 42, "`{name}:` body");
    }
}

/// Prevention: a loop body or unrelated unsafe block that only reads the
/// parameter still lets the caller free its fresh argument.
#[test]
fn a_parameter_only_read_in_a_loop_body_is_still_freed() {
    let plain = text_frees(&lower_jit(&program(PLAIN)));
    let read = text_frees(&lower_jit(&program(READ_IN_LOOP)));
    assert!(read > plain, "the read-only loop body keeps the argument release ({read} vs {plain})");
    assert!(
        call_block_unconditionally_releases_arg(&lower_jit(&scalar_program(UNRELATED_UNSAFE_READ))),
        "an unrelated unsafe block plus read-only use must still unconditionally release the fresh argument"
    );
}
