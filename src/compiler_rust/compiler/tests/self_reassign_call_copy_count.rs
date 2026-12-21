//! stage2_compiler_cli_build_exceeds_14400s_row_timeout_aarch64_2026-12-20:
//! the seed copy planner (src/mir/lower/stored_array_copy.rs) gave the
//! argument of `x = f(x)` private copies of every array field whenever the
//! NEW `x` was used afterwards (`mir_fn = pass(mir_fn)`: one whole MirFunction
//! per pass), and `xs = xs.push(v)` in a loop overflowed the holder-name set
//! so every pushed struct was copied (`funcs = funcs.push(f)` in
//! mir_module_functions_sorted). `x = f(x)` is now planned as its two-statement
//! spelling `val t = f(x); x = t`, and an array `push` keeps what its receiver
//! holds at the same path.
//!
//! Counts include every copy helper (`rt_array_copy`, `rt_dict_copy`, the
//! generated `__spl_copy_container_ty_*`). Negative cases run on the JIT: a
//! value still observable through another holder must keep its own buffer.
//! The rules are opt-in (`SIMPLE_SEED_COPY_MOVE=1`, set by `module`/`run`);
//! `self_reassign_call_copy_move_off.rs` pins the default.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::MirInst;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Fnc:
    blocks: [i64]
    names: [text]
    n: i64

fn bump(f: Fnc) -> Fnc:
    Fnc(blocks: f.blocks, names: f.names, n: f.n + 1)

fn grow(f: Fnc) -> Fnc:
    var g = f
    g.blocks.push(g.n)
    g.n = g.n + 1
    g

fn mk() -> Fnc:
    Fnc(blocks: [1, 2], names: ["a"], n: 0)

fn reassign_once() -> i64:
    var x = mk()
    x = bump(x)
    x.blocks.push(7)
    x.names.push("b")
    x.blocks.len() * 100 + x.names.len() * 10 + x.n

fn fresh_once() -> i64:
    var x = mk()
    val t = bump(x)
    x = t
    x.blocks.push(7)
    x.names.push("b")
    x.blocks.len() * 100 + x.names.len() * 10 + x.n

fn reassign_loop() -> i64:
    var x = mk()
    var i = 0
    while i < 3:
        x = bump(x)
        x.blocks.push(i)
        i = i + 1
    x.blocks.len() * 10 + x.n

fn fresh_loop() -> i64:
    var x = mk()
    var i = 0
    while i < 3:
        val t = bump(x)
        x = t
        x.blocks.push(i)
        i = i + 1
    x.blocks.len() * 10 + x.n

fn reassign_grow() -> i64:
    var x = mk()
    x = grow(x)
    x = grow(x)
    x.blocks.push(9)
    x.blocks.len() * 10 + x.n

fn aliased_before() -> i64:
    var x = mk()
    val h = x
    x = bump(x)
    x.blocks.push(9)
    h.blocks.len() * 10 + x.blocks.len()

fn other_target() -> i64:
    var x = mk()
    val y = bump(x)
    x.blocks.push(9)
    y.blocks.len() * 10 + x.blocks.len()

fn pass_twice(a: Fnc, b: Fnc) -> Fnc:
    Fnc(blocks: a.blocks, names: b.names, n: a.n + b.n)

fn reassign_same_arg_twice() -> i64:
    var x = mk()
    x = pass_twice(x, x)
    x.blocks.push(9)
    x.blocks.len()

struct Mdl:
    fns: [Fnc]

fn sorted_push(m: Mdl) -> [Fnc]:
    var funcs: [Fnc] = []
    var i = 0
    while i < m.fns.len():
        val f = m.fns[i]
        funcs = funcs.push(f)
        i = i + 1
    var out: [Fnc] = []
    var j = funcs.len() - 1
    while j >= 0:
        out = out.push(funcs[j])
        j = j - 1
    out

fn sorted_push_then_write(m: Mdl) -> [Fnc]:
    var funcs: [Fnc] = []
    var i = 0
    while i < m.fns.len():
        val f = m.fns[i]
        funcs = funcs.push(f)
        i = i + 1
    funcs[0].blocks.push(99)
    funcs

fn drive_sorted() -> i64:
    val m = Mdl(fns: [mk(), Fnc(blocks: [5], names: [], n: 3)])
    val out = sorted_push(m)
    out.len() * 100 + out[0].n * 10 + m.fns[0].blocks.len()

fn drive_sorted_write() -> i64:
    val m = Mdl(fns: [mk(), Fnc(blocks: [5], names: [], n: 3)])
    val out = sorted_push_then_write(m)
    out[0].blocks.len() * 10 + m.fns[0].blocks.len()

class CB:
    insts: [i64]
    n: i64

impl CB:
    me emit(v: i64):
        self.insts.push(v)
        self.n = self.n + 1

struct LowC:
    builder: CB
    tag: i64

impl LowC:
    fn peek() -> i64:
        self.builder.insts.len()

    me windows(c: bool) -> i64:
        var b = self.builder
        b.emit(1)
        if c:
            self.builder = b
            return self.peek()
        b.emit(2)
        self.builder = b
        val k = self.peek()
        b = self.builder
        b.emit(k)
        self.builder = b
        self.builder.insts.len() * 10 + self.builder.n

struct SB:
    insts: [i64]
    n: i64

impl SB:
    me emit(v: i64):
        self.insts.push(v)
        self.n = self.n + 1

struct LowS:
    builder: SB

impl LowS:
    fn peek() -> i64:
        self.builder.insts.len()

    me mid_window_peek() -> i64:
        var b = self.builder
        b.emit(1)
        val k = self.peek()
        b.emit(k)
        self.builder = b
        self.builder.insts.len() * 10 + k

fn drive_class_windows(c: bool) -> i64:
    var l = LowC(builder: CB(insts: [], n: 0), tag: 0)
    l.windows(c)

fn drive_class_windows_early() -> i64:
    drive_class_windows(true)

fn drive_class_windows_late() -> i64:
    drive_class_windows(false)

fn drive_mid_window_peek() -> i64:
    var l = LowS(builder: SB(insts: [], n: 0))
    l.mid_window_peek()
"#;

fn module() -> mir::MirModule {
    std::env::set_var("SIMPLE_SEED_COPY_MOVE", "1");
    let hir = parse_and_lower(&format!("{DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

/// Calls to any copy helper planned in `name`.
fn copies(m: &mir::MirModule, name: &str) -> usize {
    let f = m
        .functions
        .iter()
        .find(|f| f.name == name || f.name.ends_with(&format!(".{name}")))
        .unwrap_or_else(|| panic!("no {name}"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| match i {
            MirInst::Call { target, .. } => {
                let n = target.name();
                n == "rt_array_copy" || n == "rt_dict_copy" || n.contains("__spl_copy_container_ty_")
            }
            _ => false,
        })
        .count()
}

fn run(entry: &str) -> i64 {
    std::env::set_var("SIMPLE_SEED_COPY_MOVE", "1");
    let source = format!("{DEFS}\nfn main() -> i64:\n    {entry}()\n");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn self_reassign_plans_like_its_fresh_binding_spelling() {
    let m = module();
    assert_eq!(copies(&m, "reassign_once"), copies(&m, "fresh_once"));
    assert_eq!(copies(&m, "reassign_loop"), copies(&m, "fresh_loop"));
}

#[test]
fn self_reassign_copies_nothing_when_the_old_value_is_dead() {
    let m = module();
    assert_eq!(copies(&m, "reassign_once"), 0);
    assert_eq!(copies(&m, "reassign_loop"), 0);
}

#[test]
fn self_reassign_values_match_the_interpreter() {
    // [1, 2] + 7 -> 3 blocks, ["a", "b"] -> 2 names, n 1.
    assert_eq!(run("reassign_once"), 321);
    assert_eq!(run("fresh_once"), 321);
    // [1, 2, 0, 1, 2], n 3.
    assert_eq!(run("reassign_loop"), 53);
    assert_eq!(run("fresh_loop"), 53);
    // grow pushes n each call: [1, 2, 0, 1] + 9 -> 5 blocks, n 2.
    assert_eq!(run("reassign_grow"), 52);
}

#[test]
fn old_value_kept_by_an_earlier_holder_keeps_its_copy() {
    // `val h = x` still holds the old buffer, and the new `x` (which `bump`
    // built from it) is written: h must not see the push.
    let m = module();
    assert!(copies(&m, "aliased_before") > 0);
    assert_eq!(run("aliased_before"), 23);
}

#[test]
fn old_value_read_after_a_different_target_keeps_its_copy() {
    // Not a self reassignment: `x` is written after `bump` kept it in `y`.
    let m = module();
    assert!(copies(&m, "other_target") > 0);
    assert_eq!(run("other_target"), 23);
}

#[test]
fn same_local_passed_twice_keeps_its_copy() {
    // One buffer kept twice by the same call is copied after its first use.
    let m = module();
    assert!(copies(&m, "reassign_same_arg_twice") > 0);
    assert_eq!(run("reassign_same_arg_twice"), 3);
}

#[test]
fn push_self_reassign_loop_plans_no_copy() {
    let m = module();
    assert_eq!(copies(&m, "sorted_push"), 0);
    // 2 functions, out[0] is the second (n 3), the source keeps [1, 2].
    assert_eq!(run("drive_sorted"), 232);
}

// Take windows (`var b = self.builder .. self.builder = b`) with an early
// put-back and return, a put-back / re-take around a `self` call: with the
// builder a class (MirBuilder since 4b5a7648ae2) `b` is the same object, so
// no window plans a copy. A value-struct builder read through `self` inside
// the window must keep its copy: `peek` sees the builder as it was taken.
#[test]
fn class_builder_take_windows_plan_no_copy() {
    let m = module();
    assert_eq!(copies(&m, "windows"), 0);
    assert_eq!(run("drive_class_windows_early"), 1);
    // emit 1, 2; peek 2; emit 2 -> 3 insts, n 3.
    assert_eq!(run("drive_class_windows_late"), 33);
}

#[test]
fn value_builder_read_mid_window_keeps_its_copy() {
    let m = module();
    assert!(copies(&m, "mid_window_peek") > 0);
    // peek sees the untouched builder (0 insts); emit 1, 0 -> 2 insts.
    assert_eq!(run("drive_mid_window_peek"), 20);
}

#[test]
fn push_holder_written_keeps_its_copy() {
    // `funcs[0].blocks` is written after the push: the module's function must
    // keep its own blocks.
    let m = module();
    assert!(copies(&m, "sorted_push_then_write") > 0);
    assert_eq!(run("drive_sorted_write"), 32);
}
