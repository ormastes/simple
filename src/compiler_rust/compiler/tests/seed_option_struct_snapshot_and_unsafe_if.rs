//! Focused regression tests for Wave-9 Lane 5 Stage-2 bootstrap blockers:
//!
//! 1. Target 1 (PR #22852 `lowering_core.rs` P0 regression):
//!    `compute_entry_copied_wrapped_and_array_params_with_modes` must not demote
//!    an outer/persistent `Option<Struct>` (or `[T]`, `Result<Struct, _>`, tuple)
//!    into an active transient scope or session when the callee's call tree may
//!    control transient scopes/sessions (including cross-module `file -> obj`
//!    imported callees or indirect callbacks) or when the parameter may escape
//!    the frame (`ExtraEntryCopyMode::GuardedUnscoped`), while preserving 100%
//!    of #22852's alias-isolation snapshots outside transient scopes and in
//!    pure local frames (`ExtraEntryCopyMode::Unconditional`).
//!
//! 2. Target 2 (Post-#22895 `control.rs` `descriptor_write.spl:23` E1003 error):
//!    `Lowerer::lower_unsafe_block` must infer the value type of a trailing
//!    `HirStmt::If` (including `if`/`elif`/`else` and trailing `match`) instead
//!    of falling back to `TypeId::NIL`, while still rejecting genuine `nil` /
//!    missing-`else` paths with `E1003`.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use std::path::PathBuf;
use std::process::Command;

fn lower_hir_result(source: &str) -> hir::LowerResult<hir::HirModule> {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.lower_module(&ast)
}

fn run_interp(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{source}\nmain = main()\n");
    let ast = Parser::new(&interp_src).parse().expect("parse for interpreter");
    interpreter::evaluate_module(&ast.items).expect("run interpreter") as i64
}

fn run_jit(source: &str) -> i64 {
    let hir_mod = lower_hir_result(source).expect("HIR lower");
    let mir_mod = mir::lower_to_mir_jit(&hir_mod).expect("JIT MIR lower");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_mod).expect("JIT compile");
    unsafe { jit.call_i64_void("main").expect("JIT execute main") }
}

fn assert_hir_e1003(label: &str, source: &str) {
    let err = lower_hir_result(source).expect_err(&format!("{label}: expected E1003 refusal, got Ok"));
    let msg = format!("{err}");
    assert!(
        msg.contains(hir::LOWERING_TYPE_ERROR_TAG),
        "{label}: expected `{}` in diagnostic, got: {msg}",
        hir::LOWERING_TYPE_ERROR_TAG
    );
}

#[test]
fn target1_option_nested_struct_odd_scalars_survive_transient_scopes_and_preserve_alias_isolation() {
    // Pins Option<Struct> carrying nested structs with odd scalar integers
    // (0x41 = 65, 1, 3, 9, 17, 0x101) that collide with TAG_HEAP (val & 7 == 1)
    // and TAG_SPECIAL (val & 7 == 3), across:
    // 1. Callee retiring caller's active transient scope + 0x41 heap-reuse churn
    //    before unwrapping `selected: Option<SelectedWitness>` (`GuardedUnscoped`).
    // 2. Indirect callback `cb()` retiring caller's active transient scope before
    //    reading `selected`.
    // 3. Escaping inner unwrapped struct (`selected!`) surviving caller's
    //    `transient_scope_end()`.
    // 4. #22852 alias isolation when called outside transient scopes (`owner == 0`),
    //    both in a pure frame (`Unconditional`) and in a frame that opens/ends its
    //    own inner transient scope around `hit()`.
    let source = r#"
extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct FileIdentityOdd:
    dev: i64
    ino: i64

struct DescriptorMetaOdd:
    identity: FileIdentityOdd
    size: i64
    mode: i64
    links: i64

struct HeldDigestOdd:
    digest: text
    metadata: DescriptorMetaOdd
    running_image: bool

struct SelectedWitnessOdd:
    path: text
    measured: HeldDigestOdd

class WitnessHolder:
    selected: SelectedWitnessOdd?

var _g_holder = WitnessHolder(selected: None)
var _g_escaped: SelectedWitnessOdd? = None

fn make_witness(base: i64) -> SelectedWitnessOdd:
    SelectedWitnessOdd(
        path: "/proc/self/exe",
        measured: HeldDigestOdd(
            digest: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
            metadata: DescriptorMetaOdd(
                identity: FileIdentityOdd(dev: base + 1, ino: base + 0x41),
                size: base + 3,
                mode: base + 9,
                links: base + 17
            ),
            running_image: true
        )
    )

fn reset_holder():
    _g_holder = WitnessHolder(selected: Some(make_witness(0)))

fn hit_global_witness():
    _g_holder.selected!.measured.metadata.identity.ino = 9999
    _g_holder.selected!.measured.metadata.size = 8888

fn sum_witness_opt(selected: SelectedWitnessOdd?) -> i64:
    if val w = selected:
        val m = w.measured.metadata
        if w.measured.running_image and w.path == "/proc/self/exe":
            return m.identity.dev + m.identity.ino + m.size + m.mode + m.links
    -1

fn retire_and_churn():
    val _p = rt_transient_array_scope_pause()
    val _e = rt_transient_array_scope_end()
    if rt_transient_array_scope_begin():
        var churn: [i64] = []
        var i = 0
        while i < 64:
            churn.push(0x41)
            i = i + 1
        val _p2 = rt_transient_array_scope_pause()
        val _e2 = rt_transient_array_scope_end()

fn write_stage_retiring_caller_scope(selected: SelectedWitnessOdd?) -> i64:
    hit_global_witness()
    retire_and_churn()
    sum_witness_opt(selected)

fn read_across_callback(selected: SelectedWitnessOdd?, cb: fn()) -> i64:
    cb()
    sum_witness_opt(selected)

fn escape_witness_after_hit(selected: SelectedWitnessOdd?) -> SelectedWitnessOdd?:
    hit_global_witness()
    _g_escaped = selected
    selected

fn read_isolated_unconditional(selected: SelectedWitnessOdd?) -> i64:
    hit_global_witness()
    sum_witness_opt(selected)

fn read_isolated_with_own_inner_scope(selected: SelectedWitnessOdd?) -> i64:
    if not rt_transient_array_scope_begin():
        return -100
    hit_global_witness()
    var scratch = [0x41, 1, 3, 9]
    scratch.push(17)
    val _e = rt_transient_array_scope_end()
    sum_witness_opt(selected)

fn main() -> i64:
    # Expected sum for base=0: 1 + 65 + 3 + 9 + 17 = 95.
    # 1) Persistent witness passed into active transient scope that callee retires:
    reset_holder()
    val persistent = Some(make_witness(0))
    if not rt_transient_array_scope_begin():
        return -10
    val s1 = write_stage_retiring_caller_scope(persistent)
    if s1 != 95:
        return 1000 + s1

    # 2) Indirect callback retiring caller's active transient scope:
    reset_holder()
    if not rt_transient_array_scope_begin():
        return -20
    val s2 = read_across_callback(persistent, \: retire_and_churn())
    if s2 != 95:
        return 2000 + s2

    # 3) Escaping witness passed while transient scope is active survives scope_end:
    reset_holder()
    _g_escaped = None
    if not rt_transient_array_scope_begin():
        return -30
    val escaped_ret = escape_witness_after_hit(persistent)
    retire_and_churn()
    val s3 = sum_witness_opt(escaped_ret) + sum_witness_opt(_g_escaped)
    if s3 != 190:
        return 3000 + s3

    # 4) #22852 alias isolation outside transient scopes (Unconditional):
    reset_holder()
    val s4 = read_isolated_unconditional(_g_holder.selected)
    if s4 != 95 or _g_holder.selected!.measured.metadata.identity.ino != 9999:
        return 4000 + s4

    # 5) #22852 alias isolation outside transient scopes even when callee uses inner transient scope:
    reset_holder()
    val s5 = read_isolated_with_own_inner_scope(_g_holder.selected)
    if s5 != 95 or _g_holder.selected!.measured.metadata.size != 8888:
        return 5000 + s5

    s1 + s2 + s3 + s4 + s5
"#;
    // 95 + 95 + 190 + 95 + 95 = 570
    let interp_val = run_interp(source);
    assert_eq!(interp_val, 570, "interpreter mismatch");

    let prev_quarantine = std::env::var_os("SIMPLE_ARRAY_FREE_QUARANTINE");
    std::env::set_var("SIMPLE_ARRAY_FREE_QUARANTINE", "1");
    let jit_val = run_jit(source);
    match prev_quarantine {
        Some(v) => std::env::set_var("SIMPLE_ARRAY_FREE_QUARANTINE", v),
        None => std::env::remove_var("SIMPLE_ARRAY_FREE_QUARANTINE"),
    }
    assert_eq!(jit_val, 570, "Cranelift JIT with quarantine mismatch");
}

#[test]
fn target1_native_build_closure_compiler_digest_v1_survives_session_and_cross_module_checkpoint() {
    // End-to-end multi-module (`file -> obj`) Cranelift + LLVM AOT verification of:
    // - `native_build_measure_selected_compiler_v1` + `native_build_closure_compiler_digest_v1`
    // - Cross-module imported scope-retiring helper whose name does NOT contain
    //   "transient_scope" (`stage_gate.retire_stage_gate`), verifying per-module
    //   fail-closed `GuardedUnscoped` lowering even when `selected_compiler` only
    //   has scalar reads after the imported checkpoint.
    let temp = tempfile::tempdir().expect("tempdir");
    let probe_dir = temp.path().join("probe");
    std::fs::create_dir_all(&probe_dir).expect("mkdir");

    std::fs::write(
        probe_dir.join("stage_gate.spl"),
        r#"use std.nogc_async_mut.sffi.transient.{transient_scope_begin, transient_scope_pause, transient_scope_end}
use app.cli.native_build_parse_closure_scratch.{native_build_parse_closure_stage_end_v1}

pub fn retire_stage_gate(step: i64) -> bool:
    var stage_carrier: [i64] = [step]
    val paused = transient_scope_pause()
    if paused:
        return native_build_parse_closure_stage_end_v1(stage_carrier)
    transient_scope_end()
    false

pub fn reopen_and_churn_0x41(step: i64) -> bool:
    if not transient_scope_begin():
        return false
    var churn: [i64] = []
    var i = 0
    while i < 64:
        churn.push(0x41)
        i = i + 1
    retire_stage_gate(step)
"#,
    )
    .expect("write stage_gate.spl");

    std::fs::write(
        probe_dir.join("worker_owner.spl"),
        r#"use app.cli.native_build_selected_compiler_v1.{NativeBuildSelectedCompilerV1, native_build_closure_compiler_digest_v1}
use std.nogc_async_mut.sffi.transient.{transient_scope_begin, transient_scope_pause, transient_scope_end}
use app.cli.native_build_parse_closure_scratch.{
    native_build_parse_closure_session_open_v1,
    native_build_parse_closure_session_end_v1
}
use stage_gate.{retire_stage_gate, reopen_and_churn_0x41}

pub struct OddStat:
    a: i64
    b: i64

pub struct OddOuter:
    label: text
    stat: OddStat

var _g_any: any = nil

fn read_odd_after_imported_retire(opt: OddOuter?) -> i64:
    _g_any = 1
    if not retire_stage_gate(10):
        return -1
    if not reopen_and_churn_0x41(11):
        return -2
    if val v = opt:
        return v.stat.a + v.stat.b
    -3

fn write_stage(producer: text, selected_compiler: NativeBuildSelectedCompilerV1?) -> text?:
    _g_any = nil
    if not retire_stage_gate(1):
        return None
    if not reopen_and_churn_0x41(2):
        return None
    native_build_closure_compiler_digest_v1(producer, selected_compiler)

pub fn publish_and_verify(producer: text, expected_digest: text, selected_compiler: NativeBuildSelectedCompilerV1?, odd: OddOuter?) -> (bool, i64):
    val session = native_build_parse_closure_session_open_v1()
    if not transient_scope_begin():
        val _c = native_build_parse_closure_session_end_v1(session)
        return (false, -10)
    val digest = write_stage(producer, selected_compiler)
    val digest_ok = digest.is_some() and digest! == expected_digest
    if not transient_scope_begin():
        val _c2 = native_build_parse_closure_session_end_v1(session)
        return (false, -11)
    val odd_sum = read_odd_after_imported_retire(odd)
    val _p = transient_scope_pause()
    val _e = transient_scope_end()
    val _s = native_build_parse_closure_session_end_v1(session)
    (digest_ok, odd_sum)
"#,
    )
    .expect("write worker_owner.spl");

    let main_spl = probe_dir.join("main.spl");
    std::fs::write(
        &main_spl,
        r#"use app.cli.native_build_selected_compiler_v1.{native_build_measure_selected_compiler_v1}
use worker_owner.{OddStat, OddOuter, publish_and_verify}

fn main() -> i64:
    val exe = "/proc/self/exe"
    val (d1, sel) = native_build_measure_selected_compiler_v1(exe)
    if not sel.is_some():
        return 2
    val odd = Some(OddOuter(label: "odd", stat: OddStat(a: 0x41, b: 3)))
    val (digest_ok, odd_sum) = publish_and_verify(exe, d1, sel, odd)
    if odd_sum != 68:
        return 3
    if digest_ok:
        return 0
    1
"#,
    )
    .expect("write main.spl");

    #[cfg(feature = "llvm")]
    let backends: &[&str] = &["cranelift", "llvm"];
    #[cfg(not(feature = "llvm"))]
    let backends: &[&str] = &["cranelift"];

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    for &backend in backends {
        let bin = temp.path().join(format!("repro_optstruct_{backend}"));
        let result = NativeProjectBuilder::new(repo.clone(), bin.clone())
            .config(NativeBuildConfig {
                backend: backend.to_string(),
                entry_closure: true,
                parallel: false,
                num_threads: Some(1),
                cache_dir: Some(temp.path().join(format!("cache_{backend}"))),
                ..NativeBuildConfig::default()
            })
            .source_dir(repo.join("src/compiler"))
            .source_dir(repo.join("src/app"))
            .source_dir(repo.join("src/lib"))
            .source_dir(probe_dir.clone())
            .entry_file(main_spl.clone())
            .build()
            .expect("native project build");
        assert_eq!(result.failed, 0, "{backend} compile failures: {:?}", result.failures);

        for perturb in ["0", "65", "165", "190"] {
            let out = Command::new(&bin)
                .env("MALLOC_PERTURB_", perturb)
                .env("SIMPLE_MEM_HARDEN", "1")
                .env("SIMPLE_ARRAY_FREE_QUARANTINE", "1")
                .output()
                .expect("execute native binary");
            assert!(
                out.status.success(),
                "{backend} perturb={perturb} failed: status={:?} stdout={} stderr={}",
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn target2_unsafe_block_tail_if_and_match_typecheck_and_preserve_e1003_guards() {
    // Exact pre-#22917 `descriptor_write.spl` shape (`val result = unsafe(...): if ... else ...; result`
    // in `-> i64`) plus direct tail `unsafe` blocks, `elif` chains, optional joins, and `match`.
    let source = r#"
fn _io_file_write_checked(fd: i64, len: i64, write_all: bool) -> i64:
    val result = unsafe(capabilities: [ffi, raw_ptr]):
        if write_all:
            if fd >= 0: len else: -1
        else:
            if fd >= 0: len - 1 else: -2
    result

fn direct_unsafe_elif(mode: i64) -> i64:
    unsafe(capabilities: [ffi]):
        if mode == 0:
            10
        elif mode == 1:
            20
        else:
            30

fn unsafe_optional_join(flag: bool, v: i64) -> i64?:
    val r = unsafe(capabilities: [ffi]):
        if flag:
            v
        else:
            None
    r

fn unsafe_tail_match(tag: i64) -> i64:
    val r = unsafe(capabilities: [ffi]):
        match tag:
            case 1: 0x41
            case 2: 3
            case _: 0
    r

fn main() -> i64:
    val a = _io_file_write_checked(3, 12, true)
    val b = _io_file_write_checked(3, 12, false)
    val c = direct_unsafe_elif(1)
    val d = unsafe_optional_join(true, 7) ?? -1
    val e = unsafe_optional_join(false, 7) ?? 5
    val f = unsafe_tail_match(1)
    a * 1000 + b * 100 + c * 10 + d + e + f
"#;
    // a=12 (12000) + b=11 (1100) + c=20 (200) + d=7 + e=5 + f=65 = 13377
    let interp_val = run_interp(source);
    let jit_val = run_jit(source);
    assert_eq!(interp_val, 13377);
    assert_eq!(jit_val, 13377);

    // Genuine nil / missing-else paths inside `unsafe(...)` must STILL fail with E1003.
    let bad_cases = [
        (
            "unsafe_direct_nil_for_i64",
            "fn f() -> i64:\n    val r = unsafe(capabilities: [ffi]):\n        nil\n    r\n",
        ),
        (
            "unsafe_tail_if_nil_arm_for_i64",
            "fn f(c: bool) -> i64:\n    unsafe(capabilities: [ffi]):\n        if c:\n            1\n        else:\n            nil\n",
        ),
        (
            "unsafe_tail_if_without_else_for_i64",
            "fn f(c: bool) -> i64:\n    val r = unsafe(capabilities: [ffi]):\n        if c:\n            1\n    r\n",
        ),
        (
            "unsafe_tail_if_wrong_type_for_bool",
            "fn f(c: bool) -> bool:\n    val r = unsafe(capabilities: [ffi]):\n        if c:\n            1\n        else:\n            2\n    r\n",
        ),
    ];
    for (label, bad_src) in bad_cases {
        assert_hir_e1003(label, bad_src);
    }
}
