//! Todo 1149. Verify block-local values and the lifetime of creation tokens.

use std::collections::HashSet;
use std::fs;
use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};

static SERIAL: Mutex<()> = Mutex::new(());

fn compile(src: &str, jit_lane: bool, instrument: impl FnOnce(&mut mir::MirModule)) -> Result<JitCompiler, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    let mut mir_module = if jit_lane {
        mir::lower_to_mir_jit(&hir_module)
    } else {
        mir::lower_to_mir(&hir_module)
    }
    .map_err(|e| e.to_string())?;
    instrument(&mut mir_module);
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    Ok(jit)
}

#[test]
fn block_local_objects_and_release_tokens_follow_the_live_scope() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_identity_v1() -> i64
extern fn rt_transient_array_scope_end() -> bool
extern fn rt_object_release_ok(token: i64) -> i64

class Sample:
    value: i64
    weight: i64

fn score(i: i64) -> i64:
    val sample = Sample(value: i, weight: 1)
    sample.value + sample.weight

fn close_scope() -> bool:
    rt_transient_array_scope_end()

fn main() -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    val token = 0 - rt_transient_array_scope_identity_v1()
    val live = rt_object_release_ok(token)
    var i: i64 = 0
    var total: i64 = 0
    while i < 256:
        total = total + score(i)
        i = i + 1
    if not close_scope():
        return -2
    if not rt_transient_array_scope_begin():
        return -3
    val retired = rt_object_release_ok(token)
    if not close_scope():
        return -4
    if live != 1 or retired != 0:
        return -5
    total
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |_| {}).unwrap();
        assert_eq!(
            unsafe { jit.call_i64_void("main") }.unwrap(),
            32896,
            "jit_lane={jit_lane}"
        );
    }
}

/// Linux exposes current process RSS. Sample after JIT compilation and before
/// scope end so bulk cleanup cannot hide retention inside the allocation loop.
#[cfg(target_os = "linux")]
#[test]
fn live_scope_reclaims_completed_block_locals() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"class Sample:
    value: i64
    weight: i64

fn score(i: i64) -> i64:
    val sample = Sample(value: i, weight: 1)
    sample.value + sample.weight

fn main() -> i64:
    var total: i64 = 0
    var i: i64 = 0
    while i < 1000000:
        total = total + score(i)
        i = i + 1
    if total != 500000500000:
        return 1
    0
"#;
    let jit = compile(source, true, |_| {}).unwrap();
    assert!(simple_runtime::value::rt_transient_array_scope_begin());
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") };
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert!(simple_runtime::value::rt_transient_array_scope_end());
    assert_eq!(checksum.unwrap(), 0);
    assert!(before > 0 && after > 0);
    // Deferring one million objects to scope end retained about 96 MiB.
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

/// Observe the compiler-generated release branch without accessing expired
/// storage. The test supplies the token and uses a scope pause as its marker.
/// The object belongs to the live scope and is reclaimed when the test ends it.
#[test]
fn generated_release_branch_skips_a_retired_token() {
    let _guard = SERIAL.lock().unwrap();
    assert!(simple_runtime::value::rt_transient_array_scope_begin());
    let retired = -simple_runtime::value::rt_transient_array_scope_identity_v1();
    assert!(simple_runtime::value::rt_transient_array_scope_end());

    let source = r#"struct Sample:
    value: i64
    weight: i64

fn make_sample(i: i64) -> Sample:
    Sample(value: i, weight: 1)

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < 1:
        val sample = make_sample(i)
        total = total + sample.value + sample.weight
        i = i + 1
    total
"#;

    for jit_lane in [true, false] {
        for (token, expected_state) in [(retired, 1), (1, 2)] {
            let jit = compile(source, jit_lane, |module| {
                let f = module.functions.iter_mut().find(|f| f.name == "main").unwrap();
                let mut recorded = 0;
                let mut releases = 0;
                for inst in f.blocks.iter_mut().flat_map(|b| &mut b.instructions) {
                    match inst {
                        mir::MirInst::Call {
                            target,
                            dest: Some(dest),
                            ..
                        } if target.name() == "rt_object_unscoped" => {
                            *inst = mir::MirInst::ConstInt {
                                dest: *dest,
                                value: token,
                            };
                            recorded += 1;
                        }
                        mir::MirInst::Call { target, args, .. } if target.name() == "rt_free" => {
                            *target = mir::CallTarget::from_name("rt_transient_array_scope_pause");
                            args.clear();
                            releases += 1;
                        }
                        _ => {}
                    }
                }
                assert_eq!((recorded, releases), (1, 1), "jit_lane={jit_lane}");
            })
            .unwrap();
            assert!(simple_runtime::value::rt_transient_array_scope_begin());
            let checksum = unsafe { jit.call_i64_void("main") };
            let state = simple_runtime::value::rt_transient_array_scope_state_v1();
            assert!(simple_runtime::value::rt_transient_array_scope_end());
            assert_eq!(checksum.unwrap(), 1);
            assert_eq!(state, expected_state, "jit_lane={jit_lane} token={token}");
        }
    }
}

#[test]
fn scalar_option_locals_release_wide_i64_and_u64_some_boxes() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn wide_i64(i: i64) -> i64:
    var opt: Option<i64> = Some((1 << 62) + i)
    opt.unwrap() - (1 << 62)

fn wide_u64(i: i64) -> u64:
    var opt: Option<u64> = Some((i as u64) + 1u64)
    opt.unwrap()

fn temp_u64(i: i64) -> u64:
    (Some((i as u64) + 2u64) as Option<u64>).unwrap()

fn sum_wide_i64() -> i64:
    var s: i64 = 0
    var i: i64 = 0
    while i < 10:
        s = s + wide_i64(i)
        i = i + 1
    s

fn sum_wide_u64() -> i64:
    var s: i64 = 0
    var i: i64 = 0
    while i < 10:
        s = s + (wide_u64(i) as i64)
        i = i + 1
    s

fn sum_temp_u64() -> i64:
    var s: i64 = 0
    var i: i64 = 0
    while i < 10:
        s = s + (temp_u64(i) as i64)
        i = i + 1
    s

fn main() -> i64:
    sum_wide_i64() + sum_wide_u64() + sum_temp_u64()
"#;

    for jit_lane in [false, true] {
        let mut counts = std::collections::HashMap::<String, usize>::new();
        let jit = compile(source, jit_lane, |mir| {
            for func in &mir.functions {
                let releases = func
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| {
                        matches!(
                            inst,
                            mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"
                        )
                    })
                    .count();
                counts.insert(func.name.clone(), releases);
            }
        })
        .unwrap_or_else(|e| panic!("jit_lane={jit_lane}: {e}"));
        let releases = |name: &str| {
            counts
                .iter()
                .find_map(|(k, v)| (k == name || k.ends_with(&format!("::{name}"))).then_some(*v))
                .unwrap_or(0)
        };
        assert_eq!(releases("wide_i64"), usize::from(jit_lane), "jit_lane={jit_lane}");
        assert_eq!(releases("wide_u64"), usize::from(jit_lane), "jit_lane={jit_lane}");
        assert_eq!(releases("temp_u64"), usize::from(jit_lane), "jit_lane={jit_lane}");
        assert_eq!(unsafe { jit.call_i64_void("sum_wide_i64") }.unwrap(), 45, "jit_lane={jit_lane}");
        assert_eq!(unsafe { jit.call_i64_void("sum_wide_u64") }.unwrap(), 55, "jit_lane={jit_lane}");
        assert_eq!(unsafe { jit.call_i64_void("sum_temp_u64") }.unwrap(), 65, "jit_lane={jit_lane}");
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 165, "jit_lane={jit_lane}");
    }
}

#[test]
fn scalar_option_locals_release_only_private_boxes() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn keep(i: i64) -> Option<i64>:
    val saved: Option<i64> = Option.Some(i)
    return saved

fn qualified(i: i64) -> i64:
    val item: Option<i64> = Option.Some(i)
    item.unwrap()

fn reassign(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    item = Some(i + 1)
    item.unwrap()

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < 8:
        val item: Option<i64> = Some(i)
        i = i + 1
        if i == 2:
            continue
        if i == 7:
            break
        if item.is_some():
            total = total + item.unwrap()
    total + keep(26).unwrap() + reassign(0) + qualified(1)
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let releases = |name: &str| {
                module.functions.iter().find(|f| f.name == name).unwrap().blocks.iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
                    .count()
            };
            assert_eq!(releases("main"), if jit_lane { 3 } else { 0 });
            assert_eq!(releases("qualified"), usize::from(jit_lane));
            assert_eq!(releases("keep"), 0);
            assert_eq!(releases("reassign"), if jit_lane { 2 } else { 0 });
        })
        .unwrap();
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 42);
    }
}

#[test]
fn typed_temporary_some_releases_after_checked_unwrap_only() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn unwrap(item: Option<i64>) -> i64:
    0

fn checked(i: i64) -> i64:
    (Some(i) as Option<i64>).unwrap()

fn uncast(i: i64) -> i64:
    Some(i).unwrap()

fn main() -> i64:
    checked(9) + uncast(7)
"#;
    for (shadow, expected) in [
        ("", 9),
        ("fn rt_unwrap_or_trap(item: Option<i64>) -> i64:\n    0\n\n", 0),
    ] {
        for jit_lane in [true, false] {
            let jit = compile(&format!("{shadow}{source}"), jit_lane, |module| {
                let count_releases = |name: &str| {
                    module.functions.iter().find(|f| f.name == name).unwrap().blocks.iter()
                        .flat_map(|b| &b.instructions)
                        .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
                        .count()
                };
                assert_eq!(count_releases("checked"), usize::from(jit_lane && shadow.is_empty()));
                assert_eq!(count_releases("uncast"), 0);
            }).unwrap();
            assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), expected);
        }
    }
}

/// Observe an unscoped reset before any bulk cleanup could hide leaked boxes.
#[cfg(target_os = "linux")]
#[test]
fn private_scalar_option_resets_reclaim_old_boxes() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn reset_one(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    item = None
    if item.is_none():
        return 1
    0

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < 1000000:
        total = total + reset_one(i)
        i = i + 1
    total
"#;
    let jit = compile(source, true, |_| {}).unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 1_000_000);
    eprintln!("private Option reset RSS {before} -> {after} KiB");
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn scalar_option_overwrites_preserve_old_reads_and_exclude_escapes() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn conditional(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    if i < 0:
        return item.unwrap()
    var j: i64 = 0
    while j < 4:
        j = j + 1
        if j == 2:
            continue
        item = Option.Some(item.unwrap() + j)
        if j == 3:
            break
    item.unwrap()

fn retained(i: i64) -> Option<i64>:
    var item: Option<i64> = Some(i)
    val old = item
    item = Some(i + 1)
    old

fn assigned_to_self(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    item = item
    item.unwrap()

fn reset(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    item = None
    if item.is_none():
        return 1
    0

fn reset_then_replace(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    if i > 0:
        item = None
        item = None
        item = Some(i + 1)
    item.unwrap()

fn retained_reset(i: i64) -> Option<i64>:
    var item: Option<i64> = Some(i)
    val old = item
    item = None
    old

fn captured(i: i64) -> i64:
    var item: Option<i64> = Some(i)
    val read_old = \: item.unwrap()
    item = Some(i + 1)
    read_old()

fn flat(i: i64) -> i64:
    var item: i64? = Some(i)
    item = i + 1
    item.unwrap()

fn main() -> i64:
    if reset_then_replace(5) != 6 or reset_then_replace(-1) != -1 or retained_reset(7).unwrap() != 7:
        return -100
    val c = captured(9)
    val f = flat(1)
    conditional(5) + conditional(-1) + retained(5).unwrap() + assigned_to_self(7) + reset(1) + c + f
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let releases = |name: &str| {
                module.functions.iter().find(|f| f.name == name).unwrap().blocks.iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
                    .count()
            };
            assert_eq!(releases("conditional"), if jit_lane { 3 } else { 0 });
            assert_eq!(releases("reset"), if jit_lane { 3 } else { 0 });
            assert_eq!(releases("reset_then_replace"), if jit_lane { 4 } else { 0 });
            for name in ["retained", "assigned_to_self", "retained_reset", "captured", "flat"] {
                assert_eq!(releases(name), 0, "{name}");
            }
        })
        .unwrap();
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 32);
    }
}

#[test]
fn raw_f64_option_displays_directly_in_containers_and_across_any() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn erased_text(x: any) -> text:
    "{x}"

fn main() -> i64:
    val o_f64: Option<f64> = Some(1.5)
    val q_f64: f64? = Some(2.5)
    val opt_none: Option<f64> = None
    val arr_f64 = [Some(1.5)]
    val tup_f64 = (Some(1.5),)
    if "{o_f64}" != "Option::Some(1.5)" or "{q_f64}" != "Option::Some(2.5)" or "{opt_none}" != "Option::None":
        return 1
    if "{arr_f64}" != "[Option::Some(1.5)]" or "{tup_f64}" != "(Option::Some(1.5))":
        return 2
    val erased_o: any = o_f64
    if erased_text(o_f64) != "Option::Some(1.5)" or "{erased_o}" != "Option::Some(1.5)":
        return 3
    if not o_f64.is_some() or o_f64.unwrap() != 1.5 or (q_f64 ?? 0.0) != 2.5:
        return 4
    0
"#;
    let jit = compile(source, true, |_| {}).unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 0);
}

#[test]
fn none_initialized_and_wide_payload_option_resets() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn none_then_wide_i64(i: i64) -> i64:
    var item: Option<i64> = None
    item = Some((1 << 62) + i)
    item = Option.None()
    item = Some((1 << 62) + i + 3)
    item.unwrap() - (1 << 62)

fn wide_u64_reset_then_replace(i: i64) -> i64:
    var item: Option<u64> = Some((i as u64) + 1u64)
    item = None
    item = Some((i as u64) + 5u64)
    item.unwrap() as i64

fn pure_none_only() -> i64:
    val item: Option<i64> = None
    if item.is_none():
        return 1
    0

fn retained_from_none(i: i64) -> i64:
    var item: Option<i64> = None
    item = Some((1 << 62) + i)
    val old = item
    item = None
    old.unwrap() - (1 << 62)

fn main() -> i64:
    none_then_wide_i64(4) + wide_u64_reset_then_replace(2) + pure_none_only() + retained_from_none(9)
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let releases = |name: &str| {
                module
                    .functions
                    .iter()
                    .find(|f| f.name == name)
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
                    .count()
            };
            assert_eq!(releases("none_then_wide_i64"), if jit_lane { 4 } else { 0 });
            assert_eq!(releases("wide_u64_reset_then_replace"), if jit_lane { 3 } else { 0 });
            assert_eq!(releases("pure_none_only"), 0);
            assert_eq!(releases("retained_from_none"), 0);
        })
        .unwrap();
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 24, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn private_wide_option_resets_reclaim_old_boxes() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn reset_wide(i: i64) -> i64:
    var item: Option<i64> = None
    item = Some((1 << 62) + i)
    item = None
    item = Some((1 << 62) + i + 1)
    item.unwrap() - (1 << 62) - i

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < 1000000:
        total = total + reset_wide(i)
        i = i + 1
    total
"#;
    let jit = compile(source, true, |_| {}).unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 1_000_000);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn scope_change_option_reset_respects_creation_token() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool

fn scope_reset_cycle() -> i64:
    var item: Option<i64> = Some((1 << 62) + 1)
    if not rt_transient_array_scope_begin():
        return -1
    item = Some((1 << 62) + 2)
    if not rt_transient_array_scope_end():
        return -2
    item = None
    if not rt_transient_array_scope_begin():
        return -3
    if not rt_transient_array_scope_pause():
        return -4
    item = Some((1 << 62) + 3)
    if not rt_transient_array_scope_end():
        return -5
    val kept = item.unwrap() - (1 << 62)
    item = None
    kept

fn main() -> i64:
    scope_reset_cycle()
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let calls = |fn_name: &str, target_name: &str| {
                module
                    .functions
                    .iter()
                    .find(|f| f.name == fn_name)
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == target_name))
                    .count()
            };
            assert_eq!(
                calls("scope_reset_cycle", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("scope_reset_cycle", "rt_object_release_ok") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
        })
        .unwrap();
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 3, "jit_lane={jit_lane}");
    }
}

#[test]
fn reassigned_wrapped_options_and_loop_wide_resets_preserve_surviving_owners() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

var STASH_OPT: [Option<Memo>] = []

fn make_some(n: i64) -> Option<Memo>:
    if n < 0:
        return None
    Some(Memo(length: n, inner: Inner(v: n + 10)))

fn loop_wrapped_reassign(n: i64) -> i64:
    var r: Option<Memo> = None
    var i: i64 = 0
    while i < n:
        r = make_some(i)
        if (i % 3) == 1:
            r = make_some(r.unwrap().length + 5)
        if i == 2:
            r = None
        i = i + 1
    r = make_some(7)
    r.unwrap().length + r.unwrap().inner.v

fn surviving_wrapped_alias(n: i64) -> i64:
    var r: Option<Memo> = make_some(n)
    val old = r
    r = None
    val a = old.unwrap().length
    r = make_some(n + 3)
    val keep = r
    r = make_some(n + 4)
    a + keep.unwrap().length + r.unwrap().length

fn loop_local_wide_option_resets(n: i64) -> i64:
    var outer: Option<i64> = None
    var total: i64 = 0
    var i: i64 = 0
    while i < n:
        var local_opt: Option<i64> = None
        local_opt = Some((1 << 62) + i)
        if i == 1:
            local_opt = None
            i = i + 1
            continue
        if local_opt.is_some():
            total = total + (local_opt.unwrap() - (1 << 62))
        outer = Some((1 << 62) + i + 10)
        if i == 3:
            outer = None
        i = i + 1
    if outer.is_none():
        return total + 100
    total + (outer.unwrap() - (1 << 62))

fn surviving_wide_alias(n: i64) -> i64:
    var item: Option<i64> = Some((1 << 62) + n)
    val old = item
    item = None
    val a = old.unwrap() - (1 << 62)
    item = Some((1 << 62) + n + 2)
    a + (item.unwrap() - (1 << 62))

fn escaped_stash_opt(n: i64) -> i64:
    var r: Option<Memo> = None
    r = make_some(n)
    STASH_OPT.push(r)
    STASH_OPT[0].unwrap().length

fn main() -> i64:
    loop_wrapped_reassign(5) + surviving_wrapped_alias(4) + loop_local_wide_option_resets(4) + surviving_wide_alias(6) + escaped_stash_opt(2)
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let calls = |fn_name: &str, target_name: &str| {
                module
                    .functions
                    .iter()
                    .find(|f| f.name == fn_name)
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == target_name))
                    .count()
            };
            assert!(calls("loop_wrapped_reassign", "rt_enum_release_fresh") > 0);
            assert_eq!(calls("surviving_wrapped_alias", "rt_enum_release_fresh"), 0);
            assert_eq!(calls("escaped_stash_opt", "rt_enum_release_fresh"), 0);
            assert_eq!(
                calls("loop_local_wide_option_resets", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(calls("surviving_wide_alias", "rt_option_release_local"), 0);
        })
        .unwrap();
        // 24 + 19 + 105 + 14 + 2 = 164
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 164, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn reassigned_wrapped_option_resets_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

fn make_some(n: i64) -> Option<Memo>:
    Some(Memo(length: n, inner: Inner(v: 1)))

fn main() -> i64:
    var r: Option<Memo> = None
    var i: i64 = 0
    var total: i64 = 0
    while i < 200000:
        r = make_some(i)
        total = total + r.unwrap().inner.v
        r = None
        i = i + 1
    total
"#;
    let jit = compile(source, true, |module| {
        let releases = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_enum_release_fresh"))
            .count();
        assert!(releases > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 200_000);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn conditional_option_init_reassign_and_branch_early_returns_preserve_ownership() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

var STASH_COND_OPT: [Option<Memo>] = []

fn make_some(n: i64) -> Option<Memo>:
    if n < 0:
        return None
    Some(Memo(length: n, inner: Inner(v: n + 10)))

fn unknown_opt(n: i64) -> Option<Memo>:
    if STASH_COND_OPT.len() > 0:
        return STASH_COND_OPT[0]
    make_some(n)

fn cond_wrapped_cycle(c: bool, n: i64) -> i64:
    var r: Option<Memo> = if c:
        make_some(n)
    else:
        None
    r = if r.is_some():
        make_some(r.unwrap().length + 5)
    else:
        make_some(n + 3)
    if r.is_some() and n > 10:
        return r.unwrap().length + r.unwrap().inner.v
    if r.is_some():
        return r.unwrap().length
    0

fn cond_wide_scalar_cycle(c: bool, n: i64) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        None
    opt = if opt.is_some():
        Some((1 << 62) + (opt.unwrap() - (1 << 62)) + 4)
    else:
        Some((1 << 62) + n + 2)
    if not c:
        opt = if (n % 2) == 0:
            None
        else:
            Some((1 << 62) + 9)
    if opt.is_some():
        return opt.unwrap() - (1 << 62)
    100

fn branch_local_cond_and_loop(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        if (i % 2) == 0:
            var r: Option<Memo> = if i == 0:
                None
            else:
                make_some(i)
            if i == 2:
                r = if r.is_some():
                    make_some(r.unwrap().length + 1)
                else:
                    None
                acc = acc + r.unwrap().length
                i = i + 1
                continue
            if i == 4:
                break
            if r.is_some():
                acc = acc + r.unwrap().inner.v
        i = i + 1
    acc

fn cond_scope_token_cycle(c: bool) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + 1)
    else:
        None
    if not rt_transient_array_scope_begin():
        return -1
    opt = if opt.is_some():
        Some((1 << 62) + 2)
    else:
        Some((1 << 62) + 3)
    if not rt_transient_array_scope_end():
        return -2
    if not rt_transient_array_scope_begin():
        return -3
    if not rt_transient_array_scope_pause():
        return -4
    opt = if c:
        Some((1 << 62) + 7)
    else:
        None
    if not rt_transient_array_scope_end():
        return -5
    if opt.is_some():
        return opt.unwrap() - (1 << 62)
    0

fn neg_cond_alias(c: bool, n: i64) -> i64:
    var r: Option<Memo> = if c:
        make_some(n)
    else:
        None
    val old = r
    r = if not c:
        make_some(n + 1)
    else:
        None
    (if old.is_some(): old.unwrap().length else: 0) + (if r.is_some(): r.unwrap().length else: 0)

fn neg_cond_stash(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        make_some(n)
    else:
        None
    STASH_COND_OPT.push(r)
    if STASH_COND_OPT[0].is_some():
        return STASH_COND_OPT[0].unwrap().length
    0

fn neg_cond_unknown(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        make_some(n)
    else:
        unknown_opt(n)
    r.unwrap().length

fn neg_cond_wide_alias(c: bool, n: i64) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        None
    val old = opt
    opt = if c:
        None
    else:
        Some((1 << 62) + n + 1)
    (if old.is_some(): old.unwrap() - (1 << 62) else: 0) + (if opt.is_some(): opt.unwrap() - (1 << 62) else: 0)

fn main() -> i64:
    val a = cond_wrapped_cycle(true, 4) + cond_wrapped_cycle(false, 4)
    val b = cond_wide_scalar_cycle(true, 5) + cond_wide_scalar_cycle(false, 4) + cond_wide_scalar_cycle(false, 5)
    val c = branch_local_cond_and_loop(6)
    val d = cond_scope_token_cycle(true) + cond_scope_token_cycle(false)
    val e = neg_cond_alias(true, 3) + neg_cond_stash(true, 2) + neg_cond_unknown(true, 1) + neg_cond_wide_alias(true, 6)
    a + b + c + d + e
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let calls = |fn_name: &str, target_name: &str| {
                module
                    .functions
                    .iter()
                    .find(|f| f.name == fn_name)
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == target_name))
                    .count()
            };
            assert!(calls("cond_wrapped_cycle", "rt_enum_release_fresh") > 0);
            assert!(calls("branch_local_cond_and_loop", "rt_enum_release_fresh") > 0);
            assert_eq!(
                calls("cond_wide_scalar_cycle", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("cond_scope_token_cycle", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("cond_scope_token_cycle", "rt_object_release_ok") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            for neg in ["neg_cond_alias", "neg_cond_stash", "neg_cond_unknown"] {
                assert_eq!(calls(neg, "rt_enum_release_fresh"), 0, "{neg}");
            }
            assert_eq!(calls("neg_cond_wide_alias", "rt_option_release_local"), 0);
        })
        .unwrap();
        // a=(9+7)=16, b=(9+100+9)=118, c=3, d=(7+0)=7, e=(3+2+1+6)=12 => 156
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 156, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn cond_reassigned_wrapped_option_resets_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

fn make_some(n: i64) -> Option<Memo>:
    Some(Memo(length: n, inner: Inner(v: 1)))

fn main() -> i64:
    var r: Option<Memo> = None
    var i: i64 = 0
    var total: i64 = 0
    while i < 200000:
        r = if (i % 2) == 0:
            make_some(i)
        else:
            None
        if r.is_some():
            total = total + r.unwrap().inner.v
        i = i + 1
    total
"#;
    let jit = compile(source, true, |module| {
        let releases = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_enum_release_fresh"))
            .count();
        assert!(releases > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 100_000);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[cfg(target_os = "linux")]
#[test]
fn cond_reassigned_wide_scalar_option_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn main() -> i64:
    var opt: Option<i64> = None
    var i: i64 = 0
    var total: i64 = 0
    while i < 1000000:
        opt = if (i % 2) == 0:
            Some((1 << 62) + i)
        else:
            None
        if opt.is_some():
            total = total + 1
        i = i + 1
    total
"#;
    let jit = compile(source, true, |module| {
        let releases = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
            .count();
        assert!(releases > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 500_000);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn match_expression_option_init_reassign_and_rhs_exits_preserve_ownership() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

val G_INNER = Inner(v: 99)
var STASH_MATCH_OPT: [Option<Memo>] = []

fn make_some(n: i64) -> Option<Memo>:
    if n < 0:
        return None
    Some(Memo(length: n, inner: Inner(v: n + 10)))

fn make_some_global_inner(n: i64) -> Option<Memo>:
    Some(Memo(length: n, inner: G_INNER))

fn unknown_opt(n: i64) -> Option<Memo>:
    if STASH_MATCH_OPT.len() > 0:
        return STASH_MATCH_OPT[0]
    make_some(n)

fn unknown_scalar_opt(n: i64) -> Option<i64>:
    if n < -9999:
        return None
    Some((1 << 62) + n)

fn match_wrapped_cycle(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case 1: make_some(n + 1)
        case _: None
    r = match (if r.is_some(): 1 else: 0):
        case 1: make_some(r.unwrap().length + 5)
        case _: make_some(n + 3)
    if r.is_some() and n > 10:
        return r.unwrap().length + r.unwrap().inner.v
    if r.is_some():
        return r.unwrap().length
    0

fn match_switch_wrapped(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case 1: make_some(n + 1)
        case 2: make_some(n + 2)
        case 3: make_some(n + 3)
        case _: None
    r = match mode:
        case 0: make_some(n + 4)
        case 1: make_some(n + 5)
        case 2: make_some(n + 6)
        case 3: make_some(n + 7)
        case _: None
    if r.is_some():
        return r.unwrap().length
    0

fn match_exhaustive_enum_wrapped(src: Option<i64>, n: i64) -> i64:
    val r: Option<Memo> = match src:
        case Some(v): make_some(v + n)
        case None: None
    if r.is_some():
        return r.unwrap().length
    0

fn match_mixed_inner_wrapped(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: make_some_global_inner(n + 1)
    r = match mode:
        case 0: make_some_global_inner(n + 2)
        case _: make_some(n + 3)
    r.unwrap().length

fn match_wide_scalar_cycle(mode: i64, n: i64) -> i64:
    var opt: Option<i64> = match mode:
        case 0: Some((1 << 62) + n)
        case _: None
    opt = match (if opt.is_some(): 1 else: 0):
        case 1: Some((1 << 62) + (opt.unwrap() - (1 << 62)) + 4)
        case _: Some((1 << 62) + n + 2)
    opt = match mode:
        case 0: Some((1 << 62) + 8)
        case 1: Some((1 << 62) + 9)
        case 2: None
        case 3: Some((1 << 62) + 11)
        case _: None
    if opt.is_some():
        return opt.unwrap() - (1 << 62)
    100

fn match_scope_token_cycle(mode: i64) -> i64:
    var opt: Option<i64> = match mode:
        case 0: Some((1 << 62) + 1)
        case _: None
    if not rt_transient_array_scope_begin():
        return -1
    opt = match (if opt.is_some(): 1 else: 0):
        case 1: Some((1 << 62) + 2)
        case _: Some((1 << 62) + 3)
    if not rt_transient_array_scope_end():
        return -2
    if not rt_transient_array_scope_begin():
        return -3
    if not rt_transient_array_scope_pause():
        return -4
    opt = match mode:
        case 0: Some((1 << 62) + 7)
        case _: None
    if not rt_transient_array_scope_end():
        return -5
    if opt.is_some():
        return opt.unwrap() - (1 << 62)
    0

fn loop_match_and_block_rhs_exits(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var r: Option<Memo> = make_some(i)
        var opt: Option<i64> = Some((1 << 62) + i)
        var j: i64 = 0
        while j < 2:
            j = j + 1
            if j == 1:
                continue
            break
        val step = match i:
            case 1:
                i = i + 1
                continue
            case 3:
                break
            case _:
                r.unwrap().length + (opt.unwrap() - (1 << 62))
        val block_step = if i == 2:
            acc = acc + 1
            i = i + 1
            continue
        else:
            step
        acc = acc + block_step
        i = i + 1
    acc

fn neg_match_wildcard_unknown(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: unknown_opt(n)
    r.unwrap().length

fn neg_match_alias(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: None
    val old = r
    r = match mode:
        case 0: None
        case _: make_some(n + 1)
    (if old.is_some(): old.unwrap().length else: 0) + (if r.is_some(): r.unwrap().length else: 0)

fn neg_match_captured(mode: i64, n: i64) -> i64:
    var r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: None
    val f = \: (if r.is_some(): r.unwrap().length else: 0)
    r = make_some(n + 1)
    f()

fn neg_match_stash(mode: i64, n: i64) -> i64:
    val r: Option<Memo> = match mode:
        case 0: make_some(n)
        case _: None
    STASH_MATCH_OPT.push(r)
    if STASH_MATCH_OPT[0].is_some():
        return STASH_MATCH_OPT[0].unwrap().length
    0

fn neg_match_wide_alias(mode: i64, n: i64) -> i64:
    var opt: Option<i64> = match mode:
        case 0: Some((1 << 62) + n)
        case _: None
    val old = opt
    opt = match mode:
        case 0: None
        case _: Some((1 << 62) + n + 1)
    (if old.is_some(): old.unwrap() - (1 << 62) else: 0) + (if opt.is_some(): opt.unwrap() - (1 << 62) else: 0)

fn neg_match_wide_unknown(mode: i64, n: i64) -> i64:
    val opt: Option<i64> = match mode:
        case 0: Some((1 << 62) + n)
        case _: unknown_scalar_opt(n)
    opt.unwrap() - (1 << 62)

fn main() -> i64:
    val a = match_wrapped_cycle(0, 4) + match_wrapped_cycle(2, 4)
    val b = match_switch_wrapped(1, 2) + match_switch_wrapped(5, 2)
    val c = match_exhaustive_enum_wrapped(Some(3), 4) + match_exhaustive_enum_wrapped(None, 4)
    val d = match_mixed_inner_wrapped(0, 2) + G_INNER.v
    val e = match_wide_scalar_cycle(0, 5) + match_wide_scalar_cycle(2, 5) + match_wide_scalar_cycle(1, 5)
    val f = match_scope_token_cycle(0) + match_scope_token_cycle(1)
    val g = loop_match_and_block_rhs_exits(5)
    val h = neg_match_wildcard_unknown(0, 1) + neg_match_alias(0, 3) + neg_match_captured(0, 5) + neg_match_stash(0, 2) + neg_match_wide_alias(0, 6) + neg_match_wide_unknown(0, 4)
    a + b + c + d + e + f + g + h
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let calls = |fn_name: &str, target_name: &str| {
                module
                    .functions
                    .iter()
                    .find(|f| f.name == fn_name)
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == target_name))
                    .count()
            };
            assert!(calls("match_wrapped_cycle", "rt_enum_release_fresh") > 0);
            assert!(calls("match_switch_wrapped", "rt_enum_release_fresh") > 0);
            assert!(calls("match_exhaustive_enum_wrapped", "rt_enum_release_fresh") > 0);
            // Mixed inner ownership: frees outer wrapper + outer payload (2 releases * 1 rt_free each = 2), never G_INNER.
            assert_eq!(calls("match_mixed_inner_wrapped", "rt_enum_release_fresh"), 2);
            assert_eq!(calls("match_mixed_inner_wrapped", "rt_free"), 2);
            assert!(calls("loop_match_and_block_rhs_exits", "rt_enum_release_fresh") > 0);
            assert_eq!(
                calls("loop_match_and_block_rhs_exits", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("match_wide_scalar_cycle", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("match_scope_token_cycle", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("match_scope_token_cycle", "rt_object_release_ok") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            for neg in [
                "neg_match_wildcard_unknown",
                "neg_match_alias",
                "neg_match_captured",
                "neg_match_stash",
            ] {
                assert_eq!(calls(neg, "rt_enum_release_fresh"), 0, "{neg}");
            }
            for neg in ["neg_match_wide_alias", "neg_match_wide_unknown"] {
                assert_eq!(calls(neg, "rt_option_release_local"), 0, "{neg}");
            }
        })
        .unwrap();
        // a=(9+7)=16, b=(7+0)=7, c=(7+0)=7, d=(4+99)=103, e=(8+100+9)=117, f=(7+0)=7, g=1, h=(1+3+5+2+6+4)=21 => 279
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 279, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn match_reassigned_wrapped_option_resets_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

fn make_some(n: i64) -> Option<Memo>:
    Some(Memo(length: n, inner: Inner(v: 1)))

fn main() -> i64:
    var r: Option<Memo> = None
    var i: i64 = 0
    var total: i64 = 0
    while i < 200000:
        r = match (i % 3):
            case 0: make_some(i)
            case 1: make_some(i + 1)
            case _: None
        if r.is_some():
            total = total + r.unwrap().inner.v
        i = i + 1
    total
"#;
    let jit = compile(source, true, |module| {
        let releases = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_enum_release_fresh"))
            .count();
        assert!(releases > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 133_334);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[cfg(target_os = "linux")]
#[test]
fn match_reassigned_wide_scalar_option_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"fn main() -> i64:
    var opt: Option<i64> = None
    var i: i64 = 0
    var total: i64 = 0
    while i < 1000000:
        opt = match (i % 3):
            case 0: Some((1 << 62) + i)
            case 1: Some((1 << 62) + i + 1)
            case _: None
        if opt.is_some():
            total = total + 1
        i = i + 1
    total
"#;
    let jit = compile(source, true, |module| {
        let releases = module
            .functions
            .iter()
            .find(|f| f.name == "main")
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
            .count();
        assert!(releases > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(checksum, 666_667);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn direct_wrapper_ctor_option_result_jit_and_negative_controls() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

val G_INNER = Inner(v: 88)
val G_MEMO = Memo(length: 5, inner: G_INNER)
var STASH_DIRECT: [Option<Memo>] = []

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: n + 10))

fn make_q_some(n: i64) -> Option<Memo>:
    if n < 0:
        return Option.None()
    Option.Some(Memo(length: n, inner: Inner(v: n + 3)))

fn direct_some_and_q_some_cycle(c: bool, n: i64) -> i64:
    var r: Option<Memo> = if c:
        Option.Some(make_memo(n))
    else:
        Option.None()
    r = match (if r.is_some(): 1 else: 0):
        case 1: Some(Memo(length: r.unwrap().length + 2, inner: Inner(v: 5)))
        case _: Option.Some(Memo(length: n + 4, inner: Inner(v: 6)))
    val keep = make_q_some(n)
    val klen = if keep.is_some(): keep.unwrap().inner.v else: 0
    r.unwrap().inner.v + klen

fn direct_result_ok_err_cycle(mode: i64, n: i64) -> i64:
    var r: Result<Memo, text> = Result.Err("init")
    r = match mode:
        case 0: Ok(make_memo(n))
        case 1: Result.Ok(Memo(length: n + 1, inner: Inner(v: 7)))
        case _: Result.Err("miss")
    if r.is_ok():
        return r.unwrap().inner.v
    -1

fn direct_for_loop_wrapped(n: i64) -> i64:
    var acc: i64 = 0
    for i in 0..n:
        var r: Option<Memo> = Some(make_memo(i))
        if i == 1:
            r = Option.Some(Memo(length: i + 10, inner: Inner(v: 2)))
            acc = acc + r.unwrap().length
            continue
        if i == 3:
            r = None
            break
        acc = acc + r.unwrap().inner.v
    acc

fn direct_mixed_inner_and_returned_inner(n: i64) -> i64:
    var r: Option<Memo> = Some(Memo(length: n, inner: Inner(v: 1)))
    r = Option.Some(Memo(length: n + 1, inner: G_INNER))
    val kept_inner = r.unwrap().inner
    r.unwrap().length + kept_inner.v

fn q_wide_scalar_scope_cycle(c: bool) -> i64:
    var opt: Option<i64> = if c:
        Option.Some((1 << 62) + 1)
    else:
        Option.None()
    if not rt_transient_array_scope_begin():
        return -1
    opt = if opt.is_some():
        Option.Some((1 << 62) + 2)
    else:
        Option.Some((1 << 62) + 3)
    if not rt_transient_array_scope_end():
        return -2
    if not rt_transient_array_scope_begin():
        return -3
    if not rt_transient_array_scope_pause():
        return -4
    opt = Option.Some((1 << 62) + 7)
    if not rt_transient_array_scope_end():
        return -5
    opt.unwrap() - (1 << 62)

fn neg_direct_local_borrow(n: i64) -> i64:
    val m = Memo(length: n, inner: Inner(v: 9))
    val r: Option<Memo> = Some(m)
    r.unwrap().length + m.inner.v

fn neg_direct_global_and_alias(n: i64) -> i64:
    var r: Option<Memo> = Option.Some(G_MEMO)
    val old = r
    r = Some(make_memo(n))
    old.unwrap().inner.v + r.unwrap().length

fn neg_direct_stashed_and_captured(n: i64) -> i64:
    var r: Option<Memo> = Some(make_memo(n))
    STASH_DIRECT.push(r)
    val f = \: r.unwrap().length
    r = Option.Some(make_memo(n + 1))
    f() + STASH_DIRECT[0].unwrap().length

fn main() -> i64:
    val a = direct_some_and_q_some_cycle(true, 3) + direct_some_and_q_some_cycle(false, 3)
    val b = direct_result_ok_err_cycle(0, 4) + direct_result_ok_err_cycle(1, 4) + direct_result_ok_err_cycle(2, 4)
    val c = direct_for_loop_wrapped(5)
    val d = direct_mixed_inner_and_returned_inner(2)
    val e = q_wide_scalar_scope_cycle(true) + q_wide_scalar_scope_cycle(false)
    val f = neg_direct_local_borrow(4) + neg_direct_global_and_alias(5) + neg_direct_stashed_and_captured(6)
    a + b + c + d + e + f
"#;
    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let calls = |fn_name: &str, target_name: &str| {
                module
                    .functions
                    .iter()
                    .find(|f| f.name == fn_name)
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == target_name))
                    .count()
            };
            assert_eq!(calls("direct_some_and_q_some_cycle", "rt_enum_release_fresh"), 3);
            assert_eq!(calls("direct_result_ok_err_cycle", "rt_enum_release_fresh"), 3);
            assert_eq!(calls("direct_for_loop_wrapped", "rt_enum_release_fresh"), 5);
            // Mixed inner + `r.unwrap().inner`: frees only outer wrapper + outer Memo (2 releases * 1 rt_free), never G_INNER.
            assert_eq!(calls("direct_mixed_inner_and_returned_inner", "rt_enum_release_fresh"), 2);
            assert_eq!(calls("direct_mixed_inner_and_returned_inner", "rt_free"), 2);
            assert_eq!(
                calls("q_wide_scalar_scope_cycle", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("q_wide_scalar_scope_cycle", "rt_object_release_ok") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            for neg in [
                "neg_direct_local_borrow",
                "neg_direct_global_and_alias",
                "neg_direct_stashed_and_captured",
            ] {
                assert_eq!(calls(neg, "rt_enum_release_fresh"), 0, "{neg}");
            }
        })
        .unwrap();
        // a=(11+12)=23, b=(14+7-1)=20, c=(10+11+12)=33, d=(3+88)=91, e=(7+7)=14, f=(13+93+12)=118 => 299
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 299, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn direct_wrapper_ctor_option_result_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: 1))

fn main() -> i64:
    var opt: Option<Memo> = None
    var res: Result<Memo, text> = Result.Err("init")
    var i: i64 = 0
    var total: i64 = 0
    while i < 200000:
        opt = match (i % 3):
            case 0: Option.Some(make_memo(i))
            case 1: Some(Memo(length: i + 1, inner: Inner(v: 1)))
            case _: Option.None()
        res = if (i % 2) == 0:
            Result.Ok(Memo(length: i, inner: Inner(v: 1)))
        else:
            Result.Err("odd")
        if opt.is_some():
            total = total + opt.unwrap().inner.v
        if res.is_ok():
            total = total + res.unwrap().inner.v
        i = i + 1
    total
"#;
    let jit = compile(source, true, |module| {
        let count_calls = |target_name: &str| {
            module
                .functions
                .iter()
                .find(|f| f.name == "main")
                .unwrap()
                .blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == target_name))
                .count()
        };
        assert!(count_calls("rt_enum_release_fresh") > 0);
        assert!(count_calls("rt_free") > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    // 133,334 Some hits + 100,000 Ok hits = 233,334
    assert_eq!(checksum, 233_334);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}
