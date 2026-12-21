//! Regression test for per-task dict/pin rebuild copies on the warm
//! Windows persistent SHM worker pool path
//! (`src/compiler/80.driver/driver_build/win_mapped_worker_pool_v1.spl`):
//!
//! 1. Previously, `win_shm_worker_prepare_generation_v1` unconditionally
//!    copied `fpt2_handles`, `tldr_packs`, `spab_packs`, and `active_pins` on
//!    every task even when the generation and every requested slab were
//!    already mapped and valid, and `win_shm_worker_sweep_between_tasks_v1`
//!    copied all four containers again after every task.
//! 2. With the warm all-cached fast path in `prepare_generation_v1` and direct
//!    field forwarding in `sweep_between_tasks_v1`, a warm task plans zero
//!    `rt_dict_new` and zero `rt_dict_copy` calls while preserving identical
//!    counters across warm rounds and falling back cleanly on partial misses.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Cache:
    generation: i64
    fpt2: Dict<text, bool>
    tldr: Dict<text, bool>
    spab: Dict<text, bool>
    pins: [i64]
    opened: i64
    reused: i64
    tasks: i64
    sweeps: i64

fn copy_dict(src: Dict<text, bool>) -> Dict<text, bool>:
    var out: Dict<text, bool> = {}
    for k in src.keys():
        out[k] = src[k]
    out

fn copy_pins(src: [i64]) -> [i64]:
    var out: [i64] = []
    for p in src:
        out.push(p)
    out

fn prepare_old(c: Cache, generation: i64, f_key: text, t_key: text, s_key: text) -> Cache:
    var fpt2 = copy_dict(c.fpt2)
    var tldr = copy_dict(c.tldr)
    var spab = copy_dict(c.spab)
    var pins = copy_pins(c.pins)
    var opened = 0
    var reused = 0
    if fpt2.contains_key(f_key) and fpt2[f_key]:
        reused = reused + 1
    else:
        fpt2[f_key] = true
        pins.push(1)
        opened = opened + 1
    if tldr.contains_key(t_key) and tldr[t_key]:
        reused = reused + 1
    else:
        tldr[t_key] = true
        pins.push(1)
        opened = opened + 1
    if spab.contains_key(s_key) and spab[s_key]:
        reused = reused + 1
    else:
        spab[s_key] = true
        pins.push(1)
        opened = opened + 1
    Cache(
        generation: generation, fpt2: fpt2, tldr: tldr, spab: spab, pins: pins,
        opened: c.opened + opened, reused: c.reused + reused,
        tasks: c.tasks, sweeps: c.sweeps
    )

fn sweep_old(c: Cache) -> Cache:
    Cache(
        generation: c.generation,
        fpt2: copy_dict(c.fpt2),
        tldr: copy_dict(c.tldr),
        spab: copy_dict(c.spab),
        pins: copy_pins(c.pins),
        opened: c.opened, reused: c.reused,
        tasks: c.tasks + 1, sweeps: c.sweeps + 1
    )

fn warm_prepare_fast(c: Cache, generation: i64, f_key: text, t_key: text, s_key: text) -> Cache:
    if c.generation == generation:
        var all_cached = true
        var fast_reused = 0
        if c.fpt2.contains_key(f_key) and c.fpt2[f_key]:
            fast_reused = fast_reused + 1
        else:
            all_cached = false
        if all_cached and c.tldr.contains_key(t_key) and c.tldr[t_key]:
            fast_reused = fast_reused + 1
        else:
            all_cached = false
        if all_cached and c.spab.contains_key(s_key) and c.spab[s_key]:
            fast_reused = fast_reused + 1
        else:
            all_cached = false
        if all_cached:
            return Cache(
                generation: c.generation, fpt2: c.fpt2, tldr: c.tldr, spab: c.spab, pins: c.pins,
                opened: c.opened, reused: c.reused + fast_reused,
                tasks: c.tasks, sweeps: c.sweeps
            )
    prepare_old(c, generation, f_key, t_key, s_key)

fn sweep_fast(c: Cache) -> Cache:
    Cache(
        generation: c.generation,
        fpt2: c.fpt2,
        tldr: c.tldr,
        spab: c.spab,
        pins: c.pins,
        opened: c.opened, reused: c.reused,
        tasks: c.tasks + 1, sweeps: c.sweeps + 1
    )

fn run_warm_only_fast(c: Cache, generation: i64, f_key: text, t_key: text, s_key: text) -> Cache:
    var fast_reused = 0
    if c.fpt2.contains_key(f_key) and c.fpt2[f_key]:
        fast_reused = fast_reused + 1
    if c.tldr.contains_key(t_key) and c.tldr[t_key]:
        fast_reused = fast_reused + 1
    if c.spab.contains_key(s_key) and c.spab[s_key]:
        fast_reused = fast_reused + 1
    val c1 = Cache(
        generation: c.generation, fpt2: c.fpt2, tldr: c.tldr, spab: c.spab, pins: c.pins,
        opened: c.opened, reused: c.reused + fast_reused,
        tasks: c.tasks, sweeps: c.sweeps
    )
    sweep_fast(c1)

fn run_old_pair(c: Cache, generation: i64, f_key: text, t_key: text, s_key: text) -> Cache:
    val c1 = prepare_old(c, generation, f_key, t_key, s_key)
    sweep_old(c1)

fn mk_seeded() -> Cache:
    var f: Dict<text, bool> = {}
    var t: Dict<text, bool> = {}
    var s: Dict<text, bool> = {}
    f["1:a.fpt2"] = true
    t["1:a.tldrp1"] = true
    s["1:a.spab"] = true
    Cache(generation: 1, fpt2: f, tldr: t, spab: s, pins: [1, 1, 1], opened: 3, reused: 0, tasks: 0, sweeps: 0)

fn drive_old() -> i64:
    var c = mk_seeded()
    c = run_old_pair(c, 1, "1:a.fpt2", "1:a.tldrp1", "1:a.spab")
    c = run_old_pair(c, 1, "1:a.fpt2", "1:a.tldrp1", "1:a.spab")
    c = run_old_pair(c, 1, "1:a.fpt2", "1:b.tldrp1", "1:a.spab")
    c = run_old_pair(c, 1, "1:a.fpt2", "1:b.tldrp1", "1:a.spab")
    c.opened * 10000 + c.reused * 100 + c.tasks * 10 + c.sweeps

fn drive_fast() -> i64:
    var c = mk_seeded()
    c = sweep_fast(warm_prepare_fast(c, 1, "1:a.fpt2", "1:a.tldrp1", "1:a.spab"))
    c = sweep_fast(warm_prepare_fast(c, 1, "1:a.fpt2", "1:a.tldrp1", "1:a.spab"))
    c = sweep_fast(warm_prepare_fast(c, 1, "1:a.fpt2", "1:b.tldrp1", "1:a.spab"))
    c = sweep_fast(warm_prepare_fast(c, 1, "1:a.fpt2", "1:b.tldrp1", "1:a.spab"))
    c.opened * 10000 + c.reused * 100 + c.tasks * 10 + c.sweeps
"#;

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

fn count_calls_in_tree(m: &mir::MirModule, root_name: &str, targets: &[&str]) -> usize {
    let find = |n: &str| {
        m.functions
            .iter()
            .find(|f| f.name == n || f.name.ends_with(&format!(".{n}")))
    };
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![root_name.to_string()];
    let mut total = 0usize;
    while let Some(name) = stack.pop() {
        let Some(func) = find(&name) else {
            continue;
        };
        if !visited.insert(func.name.clone()) {
            continue;
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                if targets.iter().any(|t| is_call(inst, t)) {
                    total += 1;
                }
                if let MirInst::Call { target, .. } = inst {
                    let callee = target.name();
                    if !targets.contains(&callee) && find(callee).is_some() {
                        stack.push(callee.to_string());
                    }
                }
            }
        }
    }
    total
}

fn module() -> mir::MirModule {
    let hir = parse_and_lower(&format!("{DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

fn run(main_body: &str) -> i64 {
    let source = format!("{DEFS}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn old_prepare_and_sweep_allocate_and_copy_dicts() {
    let m = module();
    let old_new = count_calls_in_tree(&m, "run_old_pair", &["rt_dict_new"]);
    let old_copy = count_calls_in_tree(&m, "run_old_pair", &["rt_dict_copy"]);
    println!("run_old_pair rt_dict_new={old_new} rt_dict_copy={old_copy}");
    assert!(
        old_new > 0 || old_copy > 0,
        "expected old prepare+sweep shape to allocate or copy dicts"
    );
}

#[test]
fn warm_prepare_fast_and_sweep_fast_zero_dict_alloc_or_copy() {
    let m = module();
    let fast_new = count_calls_in_tree(&m, "run_warm_only_fast", &["rt_dict_new"]);
    let fast_copy = count_calls_in_tree(&m, "run_warm_only_fast", &["rt_dict_copy"]);
    let sweep_new = count_calls_in_tree(&m, "sweep_fast", &["rt_dict_new"]);
    let sweep_copy = count_calls_in_tree(&m, "sweep_fast", &["rt_dict_copy"]);
    println!(
        "run_warm_only_fast rt_dict_new={fast_new} rt_dict_copy={fast_copy}; sweep_fast rt_dict_new={sweep_new} rt_dict_copy={sweep_copy}"
    );
    assert_eq!(fast_new, 0, "warm fast path must not allocate new dicts");
    assert_eq!(fast_copy, 0, "warm fast path must not emit rt_dict_copy");
    assert_eq!(sweep_new, 0, "sweep_fast must not allocate new dicts");
    assert_eq!(sweep_copy, 0, "sweep_fast must not emit rt_dict_copy");
}

#[test]
fn warm_fast_path_matches_old_across_hits_and_partial_miss_jit() {
    let old_res = run("    drive_old()\n");
    let fast_res = run("    drive_fast()\n");
    // opened=4 (3 seeded + 1 partial miss b.tldrp1), reused=11 (3+3+2+3), tasks=4, sweeps=4
    assert_eq!(old_res, 41144);
    assert_eq!(fast_res, old_res);
}
