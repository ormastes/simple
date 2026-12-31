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
    if "{o_f64}" != "Option::Some(1.5)" or "{q_f64}" != "2.5" or "{q_f64:?}" != "Option::Some(2.5)" or "{opt_none}" != "Option::None":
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

#[test]
fn scalar_option_read_methods_and_loop_locals_jit_and_negative_controls() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

var STASH_ANY: [any] = []

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: n + 10))

fn q_i64_is_some_and_unwrap(n: i64) -> i64:
    var opt: i64? = if (n % 2) == 0:
        Some((1 << 62) + n)
    else:
        nil
    if opt.is_none():
        opt = Some((1 << 62) + n + 1)
    if opt.is_some():
        return opt.unwrap() - (1 << 62)
    0

fn q_u64_is_some_and_unwrap(n: i64) -> i64:
    var opt: Option<u64> = Some((n as u64) + 5u64)
    if opt.is_some():
        return (opt.unwrap() as i64)
    0

fn q_u64_nullable_is_some_and_unwrap_or(n: i64) -> i64:
    var opt: u64? = Some((n as u64) + 5u64)
    if opt.is_some():
        return opt.unwrap_or(0) as i64
    0

fn return_unwrap_or(c: bool, n: i64) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        None
    opt.unwrap_or((1 << 62) + 7) - (1 << 62)

fn option_unwrap_or_scalar_sinks(c: bool, n: i64) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        Option.None()
    var bopt: Option<bool> = if c:
        Some(true)
    else:
        None
    val a: i64 = opt.unwrap_or((1 << 62) + 4)
    var b: i64 = 0
    b = opt.unwrap_or((1 << 62) + 6)
    val d: i64 = (opt.unwrap_or((1 << 62) + 1) - (1 << 62)) as i64
    val e: i64 = opt.unwrap_or((1 << 62) + 2) as i64
    val bonus = if bopt.unwrap_or(false): 1 else: 0
    (a - (1 << 62)) + (b - (1 << 62)) + d + (e - (1 << 62)) + bonus

fn while_loop_local_wrapped_and_scalar(n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var opt: Option<i64> = if (i % 2) == 0:
            Some((1 << 62) + i)
        else:
            None
        var qopt: i64? = Some((1 << 62) + i + 1)
        var r: Option<Memo> = match (i % 3):
            case 0: Option.Some(make_memo(i))
            case 1: Some(Memo(length: i + 2, inner: Inner(v: 3)))
            case _: Option.None()
        var res: Result<Memo, text> = if (i % 2) == 0:
            Result.Ok(Memo(length: i + 1, inner: Inner(v: 4)))
        else:
            Result.Err("skip")
        if i == 1:
            opt = Some((1 << 62) + 5)
            val v: i64 = opt.unwrap_or(0)
            acc = acc + (v - (1 << 62)) + r.unwrap().inner.v
            i = i + 1
            continue
        if i == 3:
            res = Ok(make_memo(i))
            acc = acc + (qopt.unwrap() - (1 << 62)) + res.unwrap().inner.v
            break
        val ov: i64 = opt.unwrap_or((1 << 62) + 1)
        acc = acc + (ov - (1 << 62)) + (qopt.unwrap() - (1 << 62))
        if r.is_some():
            acc = acc + r.unwrap().inner.v
        if res.is_ok():
            acc = acc + res.unwrap().inner.v
        i = i + 1
    acc

fn while_scope_token_cleanup(n: i64) -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    var i: i64 = 0
    var acc: i64 = 0
    while i < n:
        var opt: i64? = Some((1 << 62) + i)
        if opt.is_some():
            acc = acc + (opt.unwrap() - (1 << 62))
        i = i + 1
    if not rt_transient_array_scope_end():
        return -2
    acc

fn neg_unwrap_or_untyped_binding(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    val leaked = opt.unwrap_or(0)
    (leaked as i64) - (1 << 62)

fn neg_unwrap_or_any_return(n: i64) -> any:
    val opt: Option<i64> = Some((1 << 62) + n)
    opt.unwrap_or(0)

fn neg_unwrap_or_stashed(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    STASH_ANY.push(opt.unwrap_or(0))
    (STASH_ANY[0] as i64) - (1 << 62)

fn neg_unwrap_or_captured(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    val f = \: (opt.unwrap_or(0) as i64) - (1 << 62)
    f()

fn neg_while_local_escape_outer(n: i64) -> i64:
    var outer: Option<Memo> = None
    var i: i64 = 0
    while i < n:
        val r: Option<Memo> = Some(make_memo(i))
        if i == 2:
            outer = r
            break
        i = i + 1
    if outer.is_some():
        return outer.unwrap().inner.v
    0

fn main() -> i64:
    val a = q_i64_is_some_and_unwrap(4) + q_i64_is_some_and_unwrap(5)
    val b = q_u64_is_some_and_unwrap(3) + q_u64_nullable_is_some_and_unwrap_or(3)
    val c = return_unwrap_or(true, 9) + return_unwrap_or(false, 9)
    val d = option_unwrap_or_scalar_sinks(true, 3) + option_unwrap_or_scalar_sinks(false, 3)
    val e = while_loop_local_wrapped_and_scalar(6)
    val f = while_scope_token_cleanup(4)
    val g = neg_unwrap_or_untyped_binding(2)
    val h = (neg_unwrap_or_any_return(4) as i64) - (1 << 62)
    val j = neg_unwrap_or_stashed(5) + neg_unwrap_or_captured(6)
    val k = neg_while_local_escape_outer(5)
    a + b + c + d + e + f + g + h + j + k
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
                calls("q_i64_is_some_and_unwrap", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("q_u64_is_some_and_unwrap", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("q_u64_nullable_is_some_and_unwrap_or", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("return_unwrap_or", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("option_unwrap_or_scalar_sinks", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("while_loop_local_wrapped_and_scalar", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert!(calls("while_loop_local_wrapped_and_scalar", "rt_enum_release_fresh") > 0);
            assert_eq!(
                calls("while_scope_token_cleanup", "rt_option_release_local") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert_eq!(
                calls("while_scope_token_cleanup", "rt_object_release_ok") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            for neg in [
                "neg_unwrap_or_untyped_binding",
                "neg_unwrap_or_any_return",
                "neg_unwrap_or_stashed",
                "neg_unwrap_or_captured",
            ] {
                assert_eq!(calls(neg, "rt_option_release_local"), 0, "{neg}");
            }
            assert_eq!(calls("neg_while_local_escape_outer", "rt_enum_release_fresh"), 0);
        })
        .unwrap_or_else(|e| panic!("jit_lane={jit_lane}: {e}"));
        // a = 4 + 6 = 10
        // b = 8 + 8 = 16
        // c = 9 + 7 = 16
        // d = (3+3+3+3+1) + (4+6+1+2+0) = 13 + 13 = 26
        // e = i0:(0+1+10+4) + i1:(5+3) + i2:(2+3+4) + i3:(4+13) = 15 + 8 + 9 + 17 = 49
        // f = 0+1+2+3 = 6
        // g = 2
        // h = 4
        // j = 5 + 6 = 11
        // k = 12
        // sum = 10 + 16 + 16 + 26 + 49 + 6 + 2 + 4 + 11 + 12 = 152
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 152, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn loop_local_option_result_and_unwrap_or_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: 1))

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < 200000:
        var opt: Option<i64> = if (i % 3) == 0:
            Some((1 << 62) + 2)
        else:
            None
        var qopt: i64? = Some((1 << 62) + 1)
        var wopt: Option<Memo> = match (i % 3):
            case 0: Option.Some(make_memo(i))
            case 1: Some(Memo(length: i + 1, inner: Inner(v: 1)))
            case _: Option.None()
        var wres: Result<Memo, text> = if (i % 2) == 0:
            Result.Ok(Memo(length: i, inner: Inner(v: 1)))
        else:
            Result.Err("odd")
        if (i % 5) == 0:
            val ov: i64 = opt.unwrap_or((1 << 62) + 1)
            total = total + (ov - (1 << 62)) + (qopt.unwrap() - (1 << 62))
            i = i + 1
            continue
        val ov: i64 = opt.unwrap_or((1 << 62) + 1)
        total = total + (ov - (1 << 62))
        if qopt.is_some():
            total = total + (qopt.unwrap() - (1 << 62))
        if wopt.is_some():
            total = total + wopt.unwrap().inner.v
        if wres.is_ok():
            total = total + wres.unwrap().inner.v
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
        assert!(count_calls("rt_option_release_local") > 0);
        assert!(count_calls("rt_enum_release_fresh") > 0);
        assert!(count_calls("rt_free") > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    // 200,000 iterations:
    // - opt: 66,667 Some(2) + 133,333 None(1) => 266,667
    // - qopt: 200,000 * 1 => 200,000
    // - non-skipped (i % 5 != 0 => 160,000 iterations):
    //   - wopt Some when i % 3 != 2 and i % 5 != 0: total 133,334 minus (i % 15 in {0,1,3,4,6,7,9,10,12,13} -> wait: 0,3,6,9,12 and 1,4,7,10,13 -> skip i % 15 in {0,10} -> 8/15 * 200000 = 106,667)
    //   - wres Ok when i % 2 == 0 and i % 5 != 0: 4/10 * 200000 = 80,000
    // Total = 266,667 + 200,000 + 106,667 + 80,000 = 653,334
    assert_eq!(checksum, 653_334);
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn suffix_guessed_custom_unwrap_or_rejects_scalar_option_release() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"class CustomWrap:
    v: i64

    fn unwrap_or(d: i64) -> i64:
        self.v + d

fn neg_suffix_guessed_unwrap_or(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    val x = opt.unwrap_or(0)
    if x == 0:
        return -1
    val wrap = CustomWrap(v: 3)
    wrap.unwrap_or(4) + (opt.unwrap() - (1 << 62))

fn main() -> i64:
    neg_suffix_guessed_unwrap_or(5) + neg_suffix_guessed_unwrap_or(9)
"#;

    // Confirm HIR actually suffix-guessed TypeId::I64 on `opt.unwrap_or(0)` so
    // the negative gate is non-vacuously exercised.
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, source).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let ast_module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    let hir_module = hir::lower(&ast_module).unwrap();
    let probe = hir_module
        .functions
        .iter()
        .find(|f| f.name == "neg_suffix_guessed_unwrap_or")
        .unwrap();
    let has_i64_guessed_unwrap_or = probe.body.iter().any(|stmt| {
        matches!(
            stmt,
            hir::HirStmt::Let { value: Some(v), .. }
                if v.ty == hir::TypeId::I64
                    && matches!(&v.kind, hir::HirExprKind::MethodCall { method, args, .. } if method == "unwrap_or" && args.len() == 1)
        )
    });
    assert!(
        has_i64_guessed_unwrap_or,
        "expected HIR to suffix-guess TypeId::I64 on opt.unwrap_or(0)"
    );

    for jit_lane in [true, false] {
        let jit = compile(source, jit_lane, |module| {
            let releases = module
                .functions
                .iter()
                .find(|f| f.name == "neg_suffix_guessed_unwrap_or")
                .unwrap()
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
            assert_eq!(releases, 0, "jit_lane={jit_lane}");
        })
        .unwrap_or_else(|e| panic!("jit_lane={jit_lane}: {e}"));
        // (7 + 5) + (7 + 9) = 12 + 16 = 28
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 28, "jit_lane={jit_lane}");
    }
}

#[test]
fn coalesce_if_val_and_match_option_jit_and_negative_controls() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

var STASH_ANY: [any] = []
var STASH_OPT: [Option<i64>] = []
var STASH_MEMO: [Memo] = []

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: n + 10))

fn coalesce_option_i64_and_nullable(c: bool, n: i64) -> i64:
    var opt: Option<i64> = if c:
        Some((1 << 62) + n)
    else:
        None
    var qopt: i64? = if c:
        Some((1 << 62) + n + 1)
    else:
        nil
    val a = opt ?? ((1 << 62) + 7)
    val b: i64 = qopt ?? ((1 << 62) + 9)
    (a - (1 << 62)) + (b - (1 << 62))

fn coalesce_u64_bool_i32_u32(c: bool, n: i64) -> i64:
    var uopt: Option<u64> = if c:
        Some((1u64 << 62) + (n as u64))
    else:
        None
    var quopt: u64? = if c:
        Some((1u64 << 62) + (n as u64) + 2u64)
    else:
        nil
    var bopt: Option<bool> = if c:
        Some(false)
    else:
        None
    var i32opt: Option<i32> = if c:
        Some((n as i32) + 3i32)
    else:
        None
    var u32opt: u32? = if c:
        Some((n as u32) + 4u32)
    else:
        nil
    val u1 = ((uopt ?? (1u64 << 62)) - (1u64 << 62)) as i64
    val u2 = ((quopt ?? (1u64 << 62)) - (1u64 << 62)) as i64
    val bv = if (bopt ?? true): 100 else: 0
    val i32v = (i32opt ?? 11i32) as i64
    val u32v = (u32opt ?? 12u32) as i64
    u1 + u2 + bv + i32v + u32v

fn coalesce_u64_to_any(n: i64) -> any:
    val opt: Option<u64> = Some((1u64 << 62) + (n as u64))
    opt ?? 0u64

fn coalesce_stash_and_self_reassign(n: i64) -> i64:
    var opt: Option<i64> = Some(40 + n)
    STASH_ANY.push(opt ?? 0)
    var wide_u: Option<u64> = Some((1u64 << 62) + (n as u64))
    STASH_ANY.push(wide_u ?? 0u64)
    var acc_opt: Option<i64> = Some((1 << 62) + n)
    acc_opt = Some((acc_opt ?? 0) + 5)
    val res = (acc_opt ?? 0) - (1 << 62)
    val s0 = STASH_ANY[0] as i64
    val s1 = ((STASH_ANY[1] as u64) - (1u64 << 62)) as i64
    res + s0 + s1

fn if_val_and_match_scalar_loop(n: i64) -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    var acc: i64 = 0
    var i: i64 = 0
    while i < n:
        var opt: Option<i64> = if (i % 2) == 0:
            Some((1 << 62) + i)
        else:
            None
        if val v = opt:
            opt = None
            acc = acc + (v - (1 << 62))
        var qopt: i64? = Some((1 << 62) + i + 1)
        val delta = match qopt:
            case Some(v) if (v - (1 << 62)) > 2: v - (1 << 62)
            case Some(v): (v - (1 << 62)) + 10
            case None: 0
        acc = acc + delta
        i = i + 1
    if not rt_transient_array_scope_end():
        return -2
    acc

fn stash_opt_and_zero(item: Option<i64>) -> i64:
    STASH_OPT.push(item)
    0

fn wrapped_unwrap_with_scalar_coalesce_jit(c: bool, n: i64) -> i64:
    val r: Option<Memo> = if c:
        Some(make_memo(n))
    else:
        None
    var acc: i64 = 0
    if r.is_some():
        acc = acc + r.unwrap().inner.v
    val res: Result<Memo, text> = if c:
        Result.Ok(Memo(length: n, inner: Inner(v: 7)))
    else:
        Result.Err("skip")
    if res.is_ok():
        acc = acc + res.unwrap().inner.v
    else:
        acc = acc + 1
    acc

fn neg_untyped_opt_coalesce(n: i64) -> i64:
    val opt = Some((1 << 62) + n)
    ((opt ?? 0) as i64) - (1 << 62)

fn neg_any_nullable_coalesce(n: i64) -> i64:
    val opt: any? = Some((1 << 62) + n)
    ((opt ?? 0) as i64) - (1 << 62)

fn neg_coalesce_default_escapes_opt(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    val x = opt ?? stash_opt_and_zero(opt)
    x - (1 << 62)

fn neg_coalesce_captured_in_lambda(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    val f = \: (opt ?? 0) - (1 << 62)
    f()

fn neg_untyped_if_val(n: i64) -> i64:
    val opt = Some((1 << 62) + n)
    if val v = opt:
        return (v as i64) - (1 << 62)
    0

fn neg_match_bare_ident_binds_opt(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    match opt:
        case alias:
            STASH_ANY.push(alias)
            0

fn neg_wrapped_if_val_reassigns_outer(n: i64) -> i64:
    var r: Option<Memo> = Some(make_memo(n))
    if val v = r:
        r = None
        return v.length
    0

fn neg_wrapped_match_stashes_payload(n: i64) -> i64:
    val r: Option<Memo> = Some(make_memo(n))
    match r:
        case Some(v):
            STASH_MEMO.push(v)
            v.length
        case None:
            0

fn main() -> i64:
    val a = coalesce_option_i64_and_nullable(true, 4) + coalesce_option_i64_and_nullable(false, 4)
    val b = coalesce_u64_bool_i32_u32(true, 5) + coalesce_u64_bool_i32_u32(false, 5)
    val c = ((coalesce_u64_to_any(9) as u64) - (1u64 << 62)) as i64
    val d = coalesce_stash_and_self_reassign(3)
    val e = if_val_and_match_scalar_loop(4)
    val f = wrapped_unwrap_with_scalar_coalesce_jit(true, 2) + wrapped_unwrap_with_scalar_coalesce_jit(false, 2)
    val g = neg_untyped_opt_coalesce(6) + neg_any_nullable_coalesce(7)
    val h = neg_coalesce_default_escapes_opt(8) + neg_coalesce_captured_in_lambda(2)
    val j = neg_untyped_if_val(4) + neg_match_bare_ident_binds_opt(1)
    val k = neg_wrapped_if_val_reassigns_outer(5) + neg_wrapped_match_stashes_payload(3)
    a + b + c + d + e + f + g + h + j + k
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
            for pos_scalar in [
                "coalesce_option_i64_and_nullable",
                "coalesce_u64_bool_i32_u32",
                "coalesce_u64_to_any",
                "coalesce_stash_and_self_reassign",
                "if_val_and_match_scalar_loop",
            ] {
                assert_eq!(
                    calls(pos_scalar, "rt_option_release_local") > 0,
                    jit_lane,
                    "{pos_scalar} jit_lane={jit_lane}"
                );
            }
            assert_eq!(
                calls("if_val_and_match_scalar_loop", "rt_object_release_ok") > 0,
                jit_lane,
                "jit_lane={jit_lane}"
            );
            assert!(calls("wrapped_unwrap_with_scalar_coalesce_jit", "rt_enum_release_fresh") > 0);
            assert!(calls("wrapped_unwrap_with_scalar_coalesce_jit", "rt_free") > 0);
            for neg_scalar in [
                "neg_untyped_opt_coalesce",
                "neg_any_nullable_coalesce",
                "neg_coalesce_default_escapes_opt",
                "neg_coalesce_captured_in_lambda",
                "neg_untyped_if_val",
                "neg_match_bare_ident_binds_opt",
            ] {
                assert_eq!(calls(neg_scalar, "rt_option_release_local"), 0, "{neg_scalar}");
            }
            assert_eq!(calls("neg_wrapped_if_val_reassigns_outer", "rt_enum_release_fresh"), 0);
            assert_eq!(calls("neg_wrapped_match_stashes_payload", "rt_enum_release_fresh"), 0);
        })
        .unwrap_or_else(|e| panic!("jit_lane={jit_lane}: {e}"));
        // a = (4+5) + (7+9) = 25
        // b = (5+7+0+8+9) + (0+0+100+11+12) = 29 + 123 = 152
        // c = 9
        // d = (3+5) + 43 + 3 = 54
        // e = (0 + 11) + (0 + 12) + (2 + 3) + (0 + 4) = 11 + 12 + 5 + 4 = 32
        // f = (12 + 7) + (0 + 1) = 20
        // g = 6 + 7 = 13
        // h = 8 + 2 = 10
        // j = 4 + 0 = 4
        // k = 5 + 3 = 8
        // total = 25 + 152 + 9 + 54 + 32 + 20 + 13 + 10 + 4 + 8 = 327
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 327, "jit_lane={jit_lane}");
    }
}

#[test]
fn shadowed_unwrap_or_self_and_enum_payload_disable_scalar_option_release() {
    let _guard = SERIAL.lock().unwrap();
    let base = r#"fn probe(n: i64) -> i64:
    val opt: Option<i64> = Some(n)
    opt ?? 7

fn main() -> i64:
    probe(11)
"#;
    for (shadow, expect_release, expected) in [
        ("", true, 11),
        ("fn rt_unwrap_or_self(v: any) -> any:\n    nil\n\n", false, 7),
        ("fn rt_enum_payload(v: any) -> any:\n    nil\n\n", false, 11),
    ] {
        for jit_lane in [true, false] {
            let jit = compile(&format!("{shadow}{base}"), jit_lane, |module| {
                let releases = module
                    .functions
                    .iter()
                    .find(|f| f.name == "probe")
                    .unwrap()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
                    .count();
                assert_eq!(releases > 0, jit_lane && expect_release, "jit_lane={jit_lane}");
            })
            .unwrap();
            assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), expected);
        }
    }

    // Shadowing `rt_enum_id` in a module that matches a wide `Option<i64>` and stashes `v`
    // inside `rt_enum_id` must disable `scalar_option_releases` so `SHADOW_STASH[0]` remains live.
    let enum_id_shadow_src = r#"var SHADOW_STASH: [any] = []

fn rt_enum_id(v: any) -> i64:
    SHADOW_STASH.push(v)
    0

fn probe_match(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    match opt:
        case Some(v): v - (1 << 62)
        case None: 0

fn main() -> i64:
    val a = probe_match(17)
    val b = (SHADOW_STASH[0].unwrap() as i64) - (1 << 62)
    a + b
"#;
    for jit_lane in [true, false] {
        let jit = compile(enum_id_shadow_src, jit_lane, |module| {
            let releases = module
                .functions
                .iter()
                .find(|f| f.name == "probe_match")
                .unwrap()
                .blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_option_release_local"))
                .count();
            assert_eq!(releases, 0, "shadowed rt_enum_id must emit 0 rt_option_release_local (jit_lane={jit_lane})");
        })
        .unwrap();
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 34, "jit_lane={jit_lane}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn coalesce_if_val_and_match_option_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    length: i64
    inner: Inner

fn make_memo(n: i64) -> Memo:
    Memo(length: n, inner: Inner(v: 1))

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < 200000:
        var opt: Option<i64> = if (i % 3) == 0:
            Some((1 << 62) + 2)
        else:
            None
        var qopt: u64? = Some((1u64 << 62) + 1u64)
        var wopt: Option<Memo> = match (i % 3):
            case 0: Option.Some(make_memo(i))
            case 1: Some(Memo(length: i + 1, inner: Inner(v: 1)))
            case _: Option.None()
        var wres: Result<Memo, text> = if (i % 2) == 0:
            Result.Ok(Memo(length: i, inner: Inner(v: 1)))
        else:
            Result.Err("odd")
        if (i % 5) == 0:
            val ov = opt ?? ((1 << 62) + 1)
            if val qv = qopt:
                total = total + (ov - (1 << 62)) + ((qv - (1u64 << 62)) as i64)
            i = i + 1
            continue
        val ov = opt ?? ((1 << 62) + 1)
        total = total + (ov - (1 << 62))
        total = total + match qopt:
            case Some(qv): (qv - (1u64 << 62)) as i64
            case None: 0
        if wopt.is_some():
            total = total + wopt.unwrap().inner.v
        if wres.is_ok():
            total = total + wres.unwrap().inner.v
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
        assert!(count_calls("rt_option_release_local") > 0);
        assert!(count_calls("rt_enum_release_fresh") > 0);
        assert!(count_calls("rt_free") > 0);
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let checksum = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    // 200,000 iterations:
    // - opt ?? ((1<<62)+1): 66,667 * 2 + 133,333 * 1 = 266,667
    // - qopt (if val / match): 200,000 * 1 = 200,000
    // - wopt (i%5 != 0 and i%3 != 2): 106,667
    // - wres (i%5 != 0 and i%2 == 0): 80,000
    // Total = 653,334
    assert_eq!(checksum, 653_334);
    eprintln!("Wave 7 coalesce/if-val/match 200k RSS {before} -> {after} KiB");
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn wrapped_if_val_while_val_match_jit_and_negative_controls() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

struct Holder:
    m: Memo

var G_MEMO_SAVE: Memo = Memo(a: 0, b: 0, inner: Inner(v: 0))
var STASH_MEMO: [Memo] = []
var STASH_HOLDER: [Holder] = []
var STASH_INNER: [Inner] = []

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn stash_memo_callee(m: Memo) -> i64:
    STASH_MEMO.push(m)
    m.a

fn pos_wrapped_if_val_and_elif(c: bool, n: i64) -> i64:
    val opt: Option<Memo> = if c:
        Some(make_memo(n))
    else:
        None
    var total: i64 = 0
    if val m = opt:
        total = total + m.a + m.b + m.inner.v
    elif val Some(m2) = opt:
        total = total + m2.a
    else:
        total = total + 5
    val res: Result<Memo, i64> = if c:
        Result.Ok(make_memo(n + 1))
    else:
        Result.Err(9)
    if val Ok(rm) = res:
        total = total + rm.a + rm.b
    total

fn pos_wrapped_while_val_drain(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    var total: i64 = 0
    while val m = opt:
        total = total + m.a + m.b + m.inner.v
        if m.a > 0:
            opt = Some(make_memo(m.a - 1))
        else:
            opt = None
    total

fn pos_wrapped_match_opt_and_res(c: bool, n: i64) -> i64:
    var opt: Option<Memo> = None
    opt = if c:
        Some(make_memo(n))
    else:
        None
    var total: i64 = match opt:
        case Some(m) if m.a > 1: m.a + m.b + m.inner.v
        case Some(m): m.a + m.b
        case None: 4
    var res: Result<Memo, i64> = Result.Err(3)
    res = if c:
        Result.Ok(make_memo(n + 2))
    else:
        Result.Err(6)
    total + match res:
        case Ok(m): m.a + m.b + m.inner.v
        case Err(e): e

fn pos_wrapped_reassigned_loop(n: i64) -> i64:
    var opt: Option<Memo> = None
    var res: Result<Memo, i64> = Result.Err(0)
    var i: i64 = 0
    var acc: i64 = 0
    while i < n:
        opt = if (i % 2) == 0:
            Some(make_memo(i))
        else:
            None
        res = if (i % 2) == 1:
            Result.Ok(make_memo(i + 1))
        else:
            Result.Err(2)
        if val m = opt:
            acc = acc + m.a + m.b
        acc = acc + match res:
            case Ok(rm): rm.a + rm.b
            case Err(e): e
        i = i + 1
    acc

fn neg_return_p(n: i64) -> Memo:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        return p
    Memo(a: 0, b: 0, inner: Inner(v: 0))

fn neg_stash_global_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        G_MEMO_SAVE = p
        return p.a
    0

fn neg_stash_array_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            STASH_MEMO.push(p)
            p.a
        case None:
            0

fn neg_stash_struct_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            STASH_HOLDER.push(Holder(m: p))
            p.a
        case None:
            0

fn neg_capture_closure_p(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        val f = \: p.a + p.b + p.inner.v
        opt = None
        return f()
    0

fn neg_alias_q_p(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            val q = p
            opt = None
            q.a + q.b + q.inner.v
        case None:
            0

fn neg_pass_unknown_callee_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        return stash_memo_callee(p)
    0

fn neg_mutate_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    if var p = opt:
        p = make_memo(n + 5)
        return p.a
    0

fn neg_non_scalar_inner_p(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(p):
            val inn = p.inner
            STASH_INNER.push(inn)
            inn.v
        case None:
            0

fn main() -> i64:
    val a = pos_wrapped_if_val_and_elif(true, 3) + pos_wrapped_if_val_and_elif(false, 3)
    val b = pos_wrapped_while_val_drain(2)
    val c = pos_wrapped_match_opt_and_res(true, 4) + pos_wrapped_match_opt_and_res(false, 4)
    val d = pos_wrapped_reassigned_loop(4)
    val ret_m = neg_return_p(5)
    val e = ret_m.a + ret_m.b + ret_m.inner.v
    val f1 = neg_stash_global_p(6)
    val f2 = G_MEMO_SAVE.a + G_MEMO_SAVE.b + G_MEMO_SAVE.inner.v
    val g1 = neg_stash_array_p(7)
    val g2 = STASH_MEMO[0].a + STASH_MEMO[0].b + STASH_MEMO[0].inner.v
    val h1 = neg_stash_struct_p(8)
    val h2 = STASH_HOLDER[0].m.a + STASH_HOLDER[0].m.b + STASH_HOLDER[0].m.inner.v
    val j = neg_capture_closure_p(2) + neg_alias_q_p(3)
    val k1 = neg_pass_unknown_callee_p(9)
    val k2 = STASH_MEMO[1].a + STASH_MEMO[1].b + STASH_MEMO[1].inner.v
    val l = neg_mutate_p(4)
    val m1 = neg_non_scalar_inner_p(10)
    val m2 = STASH_INNER[0].v
    a + b + c + d + e + f1 + f2 + g1 + g2 + h1 + h2 + j + k1 + k2 + l + m1 + m2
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
            for pos in [
                "pos_wrapped_if_val_and_elif",
                "pos_wrapped_while_val_drain",
                "pos_wrapped_match_opt_and_res",
                "pos_wrapped_reassigned_loop",
            ] {
                assert!(
                    calls(pos, "rt_enum_release_fresh") > 0,
                    "{pos} must emit rt_enum_release_fresh (jit_lane={jit_lane})"
                );
                assert!(
                    calls(pos, "rt_free") > 0,
                    "{pos} must emit rt_free (jit_lane={jit_lane})"
                );
            }
            for neg in [
                "neg_return_p",
                "neg_stash_global_p",
                "neg_stash_array_p",
                "neg_stash_struct_p",
                "neg_capture_closure_p",
                "neg_alias_q_p",
                "neg_pass_unknown_callee_p",
                "neg_mutate_p",
                "neg_non_scalar_inner_p",
            ] {
                assert_eq!(
                    calls(neg, "rt_enum_release_fresh"),
                    0,
                    "{neg} must emit 0 rt_enum_release_fresh (jit_lane={jit_lane})"
                );
                assert_eq!(
                    calls(neg, "rt_free"),
                    0,
                    "{neg} must emit 0 rt_free (jit_lane={jit_lane})"
                );
            }
        })
        .unwrap_or_else(|e| panic!("jit_lane={jit_lane}: {e}"));
        // a = (3+4+5 + 4+5) + 5 = 26
        // b = (2+3+4) + (1+2+3) + (0+1+2) = 9 + 6 + 3 = 18
        // c = ((4+5+6) + (6+7+8)) + (4 + 6) = 36 + 10 = 46
        // d = i=0:(0+1+2) + i=1:(2+3) + i=2:(2+3+2) + i=3:(4+5) = 3 + 5 + 7 + 9 = 24
        // e = 5+6+7 = 18
        // f1+f2 = 6 + (6+7+8) = 27
        // g1+g2 = 7 + (7+8+9) = 31
        // h1+h2 = 8 + (8+9+10) = 35
        // j = (2+3+4) + (3+4+5) = 9 + 12 = 21
        // k1+k2 = 9 + (9+10+11) = 39
        // l = 9
        // m1+m2 = 12 + 12 = 24
        // total = 26+18+46+24+18+27+31+35+21+39+9+24 = 318
        assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 318, "jit_lane={jit_lane}");
    }

    // Shadowing `rt_enum_id` or `rt_enum_payload` in a module that matches a wrapped
    // `Option<Memo>` / `Result<Memo, i64>` and stashes `v` inside the shadowed helper
    // must disable wrapped releases so `SHADOW_W_STASH[0]` remains live and valid.
    for shadow_fn in [
        "fn rt_enum_id(v: any) -> i64:\n    SHADOW_W_STASH.push(v)\n    0\n",
        "fn rt_enum_payload(v: any) -> any:\n    SHADOW_W_STASH.push(v)\n    Memo(a: 100, b: 1, inner: Inner(v: 2))\n",
    ] {
        let shadow_src = format!(
            r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

var SHADOW_W_STASH: [any] = []

{shadow_fn}
fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn probe(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(m): m.a + m.b + m.inner.v
        case None: 0

fn main() -> i64:
    val x = probe(7)
    val saved = SHADOW_W_STASH[0].unwrap() as Memo
    x + saved.a + saved.b + saved.inner.v
"#
        );
        for jit_lane in [true, false] {
            let jit = compile(&shadow_src, jit_lane, |module| {
                let probe_fn = module.functions.iter().find(|f| f.name == "probe").unwrap();
                let enum_rels = probe_fn
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_enum_release_fresh"))
                    .count();
                let frees = probe_fn
                    .blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
                    .count();
                assert_eq!(enum_rels, 0, "shadowed helper must emit 0 rt_enum_release_fresh (jit_lane={jit_lane})");
                assert_eq!(frees, 0, "shadowed helper must emit 0 rt_free (jit_lane={jit_lane})");
            })
            .unwrap();
            // For rt_enum_id shadow: rt_enum_id returns 0 != OPTION_ENUM_ID so match falls back to rt_unwrap_or_self -> x = 7+8+9 = 24; saved = 24 -> 48.
            // For rt_enum_payload shadow: rt_enum_payload returns Memo(100,1,2) -> x = 103; saved = 7+8+9 = 24 -> 127.
            let expected = if shadow_fn.contains("rt_enum_id") { 48 } else { 127 };
            assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), expected, "jit_lane={jit_lane}");
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn wrapped_if_val_while_val_match_200k_bound_memory() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: 1, inner: Inner(v: 2))

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    var opt: Option<Memo> = None
    var res: Result<Memo, i64> = Result.Err(0)
    while i < 200000:
        opt = if (i % 3) == 0:
            Some(make_memo(1))
        else:
            None
        if val m = opt:
            total = total + m.a + m.b + m.inner.v
        res = if (i % 2) == 0:
            Result.Ok(make_memo(2))
        else:
            Result.Err(1)
        total = total + match res:
            case Ok(rm): rm.a + rm.b + rm.inner.v
            case Err(e): e
        var drain: Option<Memo> = if (i % 4) == 0:
            Some(make_memo(1))
        else:
            None
        while val dm = drain:
            total = total + dm.a + dm.b
            drain = None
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
    // 200,000 iterations:
    // - opt (i % 3 == 0 -> 66,667 times): 66,667 * (1 + 1 + 2) = 266,668
    // - res (i % 2 == 0 -> 100,000 times * 5; odd -> 100,000 times * 1): 500,000 + 100,000 = 600,000
    // - drain (i % 4 == 0 -> 50,000 times): 50,000 * (1 + 1) = 100,000
    // Total = 966,668
    assert_eq!(checksum, 966_668);
    eprintln!("Wave 8 wrapped if-val/while-val/match 200k RSS {before} -> {after} KiB");
    assert!(before > 0 && after > 0);
    assert!(after - before < 32 * 1024, "RSS grew from {before} to {after} KiB");
}

#[test]
fn live_scope_inline_main_loop_reclaims_class_and_struct_objects() {
    let _guard = SERIAL.lock().unwrap();
    for kind in ["class", "struct"] {
        let source = format!(
            r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

{kind} BoxItem:
    a: i64
    b: i64
    c: i64
    d: i64

fn main() -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    var i: i64 = 0
    var acc: i64 = 0
    while i < 500000:
        val item = BoxItem(a: i, b: i + 1, c: i + 2, d: i + 3)
        acc = acc + item.a + item.d
        i = i + 1
    if not rt_transient_array_scope_end():
        return -2
    if acc != 250001000000:
        return -3
    0
"#
        );
        let jit = compile(&source, true, |module| {
            let main = module.functions.iter().find(|f| f.name == "main").unwrap();
            let count = |name: &str| {
                main.blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == name))
                    .count()
            };
            assert_eq!(count("rt_object_unscoped"), 1, "{kind}: rt_object_unscoped");
            assert_eq!(count("rt_object_release_ok"), 1, "{kind}: rt_object_release_ok");
            assert_eq!(count("rt_free"), 1, "{kind}: rt_free");
            assert_eq!(count("rt_array_free"), 0, "{kind}: must not emit unguarded rt_array_free");
        })
        .unwrap();
        let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
        let status = unsafe { jit.call_i64_void("main") }.unwrap();
        let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
        assert_eq!(status, 0, "{kind} checksum");
        assert!(before > 0 && after > 0);
        assert!(
            after - before < 32 * 1024,
            "{kind} inline while-loop RSS grew from {before} to {after} KiB"
        );
    }
}

#[test]
fn scope_ended_mid_block_and_early_exits_in_same_function_stay_safe() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

class BoxItem:
    a: i64
    b: i64

fn main() -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    val outer = BoxItem(a: 10, b: 20)
    var acc: i64 = outer.a + outer.b
    # End the scope while `outer` is still in scope, then reopen a fresh scope
    # before block exit so `rt_object_release_ok` must reject `outer`'s retired token.
    if not rt_transient_array_scope_end():
        return -2
    if not rt_transient_array_scope_begin():
        return -3
    var i: i64 = 0
    while i < 100:
        val item = BoxItem(a: i, b: 1)
        if i % 2 == 0:
            acc = acc + item.a
            i = i + 1
            continue
        if i == 51:
            acc = acc + item.b
            break
        acc = acc + item.b
        i = i + 1
    if not rt_transient_array_scope_end():
        return -4
    acc
"#;
    let jit = compile(source, true, |module| {
        let main = module.functions.iter().find(|f| f.name == "main").unwrap();
        let ok_calls = main
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_object_release_ok"))
            .count();
        assert!(ok_calls >= 3, "expected guarded fallthrough + exit releases, got {ok_calls}");
    })
    .unwrap();
    // outer: 30; evens 0,2,...,50 (26 terms, sum = 26*25 = 650); odds 1,3,...,51 (26 terms * 1 = 26)
    assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 706);
}

#[test]
fn scope_controlling_function_skips_unguarded_array_and_owned_field_frees() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

class Holder:
    xs: [i64]
    tag: i64

fn end_scope_and_tag() -> i64:
    val _ = rt_transient_array_scope_end()
    7

fn main() -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    val tmp = [1, 2, 3]
    val n = tmp.len()
    val h = Holder(xs: [4, 5], tag: end_scope_and_tag())
    n + h.tag
"#;
    let jit = compile(source, true, |module| {
        let main = module.functions.iter().find(|f| f.name == "main").unwrap();
        let array_frees = main
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_array_free"))
            .count();
        assert_eq!(
            array_frees, 0,
            "scope-controlling function must not emit unguarded rt_array_free for locals or owned fields"
        );
    })
    .unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 10);
}

#[test]
fn scope_controlling_function_with_defer_stays_poisoned() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

class BoxItem:
    a: i64

fn main() -> i64:
    val _ = rt_transient_array_scope_begin()
    defer:
        val _e = rt_transient_array_scope_end()
    val item = BoxItem(a: 42)
    item.a
"#;
    let jit = compile(source, true, |module| {
        let main = module.functions.iter().find(|f| f.name == "main").unwrap();
        let frees = main
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
            .count();
        assert_eq!(frees, 0, "defer must still poison block-local object releases");
    })
    .unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 42);
}

#[test]
fn factory_calling_scope_end_helper_is_not_released_in_scope_controlling_function() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

class BoxItem:
    a: i64
    b: i64

class Maker:
    tag: i64

    fn make_and_close() -> BoxItem:
        val b = BoxItem(a: self.tag, b: 20)
        close_scope()
        b

fn close_scope():
    val _ = rt_transient_array_scope_end()

fn make_and_close() -> BoxItem:
    val b = BoxItem(a: 10, b: 20)
    close_scope()
    b

fn run_free_factory() -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    val x = make_and_close()
    0

fn run_method_factory(m: Maker) -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    val x = m.make_and_close()
    0

fn main() -> i64:
    val m = Maker(tag: 10)
    run_free_factory() + run_method_factory(m)
"#;
    let jit = compile(source, true, |module| {
        for fn_name in ["run_free_factory", "run_method_factory"] {
            let f = module.functions.iter().find(|f| f.name == fn_name).unwrap();
            let frees = f
                .blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_free"))
                .count();
            assert_eq!(
                frees, 0,
                "{fn_name}: summarized factory call must not be released in a scope-controlling function"
            );
        }
    })
    .unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 0);
}

#[test]
fn lambda_calling_scope_end_disables_unguarded_array_free() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

fn close_in_lambda() -> i64:
    val tmp = [1, 2, 3]
    val n = tmp.len()
    val closer = \: rt_transient_array_scope_end()
    val _ = closer()
    n

fn close_in_block_lambda() -> i64:
    val tmp = [4, 5, 6, 7]
    val n = tmp.len()
    val closer = \:
        val ok = rt_transient_array_scope_end()
        ok
    val _ = closer()
    n

fn main() -> i64:
    if not rt_transient_array_scope_begin():
        return -1
    val a = close_in_lambda()
    if not rt_transient_array_scope_begin():
        return -2
    val b = close_in_block_lambda()
    a + b
"#;
    let jit = compile(source, true, |module| {
        for fn_name in ["close_in_lambda", "close_in_block_lambda"] {
            let f = module.functions.iter().find(|f| f.name == fn_name).unwrap();
            let array_frees = f
                .blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == "rt_array_free"))
                .count();
            assert_eq!(
                array_frees, 0,
                "{fn_name}: lambda body invoking rt_transient_array_scope_end must mark has_transient_scope"
            );
        }
    })
    .unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main") }.unwrap(), 7);
}

#[test]
fn returned_wide_scalar_option_and_local_wrapped_array_reclaim_in_jit() {
    let _guard = SERIAL.lock().unwrap();
    let source = r#"var STASH_WIDE: [i64?] = []
var G_WIDE: i64? = Some((1 << 62) + 99)
var STASH_FLOAT: [f64?] = []
var G_FLOAT_ANY: any = 3.25
var G_FLOAT_OPT: f64? = Some(4.5)

fn wide(i: i64) -> i64?:
    if i < 0:
        return nil
    Some(i + (1 << 62))

fn wide_u64(i: i64) -> u64?:
    if i < 0:
        return nil
    Some(((1 as u64) << 62) + (i as u64))

fn wide_forward(i: i64) -> i64?:
    val r: i64? = wide(i)
    r

fn wide_stashed(i: i64) -> i64?:
    val o: i64? = Some(i + (1 << 62))
    STASH_WIDE.push(o)
    o

fn wide_param(p: i64?) -> i64?:
    p

fn wide_global() -> i64?:
    G_WIDE

fn float_stashed(i: i64) -> f64?:
    val o: f64? = Some(1.5 + (i as f64))
    STASH_FLOAT.push(o)
    o

fn float_any_wrap() -> f64?:
    Some(G_FLOAT_ANY)

fn float_param(p: f64?) -> f64?:
    p

fn float_global() -> f64?:
    G_FLOAT_OPT

fn pos_returned_wide_loop(n: i64) -> i64:
    var i: i64 = 0
    var hits: i64 = 0
    while i < n:
        val o = wide(i)
        if o.is_some():
            hits = hits + 1
        var r: i64? = None
        r = wide_forward(i)
        if val v = r:
            if (v - (1 << 62)) == i:
                hits = hits + 1
        val uo = wide_u64(i)
        if uo.is_some():
            hits = hits + 1
        val tmp = wide(i).unwrap()
        if (tmp - (1 << 62)) == i:
            hits = hits + 1
        i = i + 1
    hits

fn pos_local_wrapped_array_loop(n: i64) -> i64:
    var i: i64 = 0
    var hits: i64 = 0
    while i < n:
        val lo: [i64]? = Some([i, i + 1, i + 2])
        if lo.is_some():
            hits = hits + 1
        val ro: Result<[i64], text> = Result.Ok([i, i + 2])
        if ro.is_ok():
            hits = hits + 1
        i = i + 1
    hits

fn neg_escaped_returned_wide(n: i64) -> i64:
    val a = wide_stashed(n)
    val b = wide_param(G_WIDE)
    val c = wide_global()
    var acc: i64 = 0
    if a.is_some():
        acc = acc + 1
    if b.is_some():
        acc = acc + 1
    if c.is_some():
        acc = acc + 1
    val s = STASH_WIDE[0]
    if val v = s:
        acc = acc + (v - (1 << 62))
    acc

fn neg_escaped_returned_float() -> i64:
    val sf = float_stashed(10)
    val af = float_any_wrap()
    val pf = float_param(G_FLOAT_OPT)
    val gf = float_global()
    var acc: i64 = 0
    if sf.is_some() and af.is_some() and pf.is_some() and gf.is_some():
        acc = acc + 1
    val stashed = STASH_FLOAT[0]
    if (stashed ?? 0.0) == 11.5 and (G_FLOAT_ANY as f64) == 3.25:
        acc = acc + 1
    acc

fn neg_aliased_and_unwrapped_list_opt() -> i64:
    val xs = [10, 20, 30]
    val aliased: [i64]? = Some(xs)
    var acc: i64 = if aliased.is_some(): 1 else: 0
    val unwrapped: [i64]? = Some([4, 5, 6])
    val got = unwrapped.unwrap()
    acc + xs[2] + got[1]

fn main() -> i64:
    val a = pos_returned_wide_loop(200000)
    val b = pos_local_wrapped_array_loop(200000)
    val c = neg_escaped_returned_wide(7)
    val d = neg_aliased_and_unwrapped_list_opt()
    val e = neg_escaped_returned_float()
    if a != 800000 or b != 400000 or c != 10 or d != 36 or e != 2:
        return -1
    a + b + c + d + e
"#;
    let jit = compile(source, true, |module| {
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
        assert!(
            calls("pos_returned_wide_loop", "rt_option_release_local") >= 4,
            "expected rt_option_release_local for returned wide i64/u64, reassigned, and unwrap temp"
        );
        assert!(
            calls("pos_local_wrapped_array_loop", "rt_enum_release_fresh") >= 2,
            "expected rt_enum_release_fresh for local Option<[i64]> and Result<[i64], text>"
        );
        assert!(
            calls("pos_local_wrapped_array_loop", "rt_array_free") >= 2,
            "expected rt_array_free for local wrapped array literals"
        );
        assert_eq!(
            calls("neg_escaped_returned_wide", "rt_option_release_local"),
            0,
            "stashed/param/global returned options must not be released"
        );
        assert_eq!(
            calls("neg_escaped_returned_float", "rt_float_option_release_word"),
            0,
            "stashed/any-wrapped/param/global returned float options must not be released"
        );
        assert_eq!(
            calls("neg_aliased_and_unwrapped_list_opt", "rt_enum_release_fresh"),
            0,
            "aliased local array or unwrapped list option must not be released"
        );
    })
    .unwrap();
    let before = simple_runtime::mem_snapshot::rt_process_rss_kib();
    let res = unsafe { jit.call_i64_void("main") }.unwrap();
    let after = simple_runtime::mem_snapshot::rt_process_rss_kib();
    assert_eq!(res, 1_200_048);
    assert!(before > 0 && after > 0);
    assert!(
        after - before < 32 * 1024,
        "returned wide + local wrapped array RSS grew from {before} to {after} KiB"
    );
}
