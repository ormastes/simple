//! Coordinated regression tests for `todo #1221` and its 4 target bug items:
//! 1. `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`
//! 2. `seed_native_struct_copy_lost_when_type_not_imported_2026-12-25`
//! 3. `seed_returned_struct_field_is_not_copied_2026-12-25`
//! 4. `seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25`

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::MirInst;
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, interpreter};
use simple_parser::Parser;
use std::path::PathBuf;
use std::process::Command;

fn run_interp_i64(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let full = format!("{source}\nmain = main()\n");
    let module = Parser::new(&full).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit_i64(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = simple_compiler::mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn build_and_run_native_project(files: &[(&str, &str)], backend: &str) -> (i32, String, String) {
    let temp = tempfile::tempdir().expect("tempdir");
    let src_dir = temp.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("create src");
    for (rel_path, content) in files {
        let full_path = src_dir.join(rel_path);
        if let Some(parent) = full_path.parent() {
            std::fs::create_dir_all(parent).expect("create parent");
        }
        std::fs::write(&full_path, content).expect("write source");
    }
    let bin_path = temp.path().join(format!("probe_{backend}"));
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let result = NativeProjectBuilder::new(repo, bin_path.clone())
        .config(NativeBuildConfig {
            backend: backend.to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temp.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir.clone())
        .entry_file(src_dir.join("main.spl"))
        .build()
        .unwrap_or_else(|e| panic!("native project ({backend}) build failed: {e}"));
    assert_eq!(result.failed, 0, "{backend} units failed: {:?}", result.failures);
    let output = Command::new(&bin_path)
        .output()
        .unwrap_or_else(|e| panic!("failed to run {bin_path:?}: {e}"));
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn returned_struct_field_list_elem_optional_and_lambda_copy_without_double_copying_locals() {
    let src = r#"
struct D:
    n: i64

struct Wrap:
    d: D

class B:
    d: D
    list: [D]
    wrap: Wrap
    opt: Option<D>

    fn get_field() -> D:
        self.d

    fn get_elem(i: i64) -> D:
        self.list[i]

    fn get_nested() -> D:
        self.wrap.d

    fn get_if(flag: bool) -> D:
        if flag:
            self.d
        else:
            D(n: 77)

    fn get_match() -> D:
        match self.opt:
            case Some(x): x
            case None: D(n: 0)

    fn get_some() -> Option<D>:
        Some(self.d)

    fn get_ok() -> Result<D, text>:
        Ok(self.d)

var G_D: D = D(n: 30)

fn get_global() -> D:
    G_D

fn get_from_param(b: B) -> D:
    b.d

fn get_from_dict(m: {text: D}, k: text) -> D:
    m[k]

fn get_from_for(xs: [D]) -> D:
    for item in xs:
        return item
    D(n: 0)

fn return_owned_local() -> D:
    val t = D(n: 5)
    t

fn main() -> i64:
    val b = B(
        d: D(n: 1),
        list: [D(n: 10), D(n: 20)],
        wrap: Wrap(d: D(n: 40)),
        opt: Some(D(n: 50))
    )

    var x1 = b.get_field()
    x1.n = 9
    if b.d.n != 1 or x1.n != 9:
        return 1

    var x2 = b.get_elem(0)
    x2.n = 99
    if b.list[0].n != 10 or x2.n != 99:
        return 2

    var x3 = get_from_param(b)
    x3.n = 88
    if b.d.n != 1:
        return 3

    var x4 = b.get_nested()
    x4.n = 77
    if b.wrap.d.n != 40:
        return 4

    var x5 = b.get_if(true)
    x5.n = 66
    if b.d.n != 1:
        return 5

    var x6 = b.get_match()
    x6.n = 55
    match b.opt:
        case Some(orig):
            if orig.n != 50:
                return 6
        case None:
            return 60

    var x7 = get_global()
    x7.n = 333
    if G_D.n != 30:
        return 7

    var dmap: {text: D} = {}
    dmap["k"] = D(n: 12)
    var x8 = get_from_dict(dmap, "k")
    x8.n = 999
    if dmap["k"].n != 12:
        return 8

    var xs = [D(n: 21)]
    var x9 = get_from_for(xs)
    x9.n = 222
    if xs[0].n != 21:
        return 9

    var sopt = b.get_some().unwrap()
    sopt.n = 444
    if b.d.n != 1:
        return 10

    match b.get_ok():
        case Ok(rok):
            var rmut = rok
            rmut.n = 555
        case Err(_):
            return 110
    if b.d.n != 1:
        return 11

    var captured = D(n: 71)
    val lam = \: captured
    var lout = lam()
    lout.n = 81
    if captured.n != 71 or lout.n != 81:
        return 12

    0
"#;
    assert_eq!(run_interp_i64(src), 0);
    assert_eq!(run_jit_i64(src), 0);

    // Returning an owned local or fresh literal must NOT emit an AggregateCopy.
    let mir = lower_to_mir(&parse_and_lower(src), None).expect("MIR");
    let ret_local_fn = mir.functions.iter().find(|f| f.name == "return_owned_local").unwrap();
    let copies = ret_local_fn
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count();
    assert_eq!(copies, 0, "return_owned_local must not double-copy an owned local");
}

/// SimpleOS lost its network: `g_netstack!.poll_at(..)` changed a copy.
#[test]
fn force_unwrap_is_a_place_for_writes_and_a_copy_for_bindings() {
    let src = r#"
struct Driver:
    last: i64
    me receive() -> i64:
        self.last = self.last + 1
        self.last

struct Service:
    driver: Driver
    n: i64
    me poll() -> i64:
        self.driver.receive()
    me set(n: i64, last: i64):
        self.n = n
        self.driver.last = last

struct Holder:
    service: Service?

var g_service: Service? = nil

fn fresh() -> Service:
    Service(driver: Driver(last: 0), n: 0)

fn taken() -> Service:
    g_service!

fn main() -> i64:
    g_service = Some(fresh())
    g_service!.poll()
    if g_service!.poll() != 2: return 1
    g_service!.set(5, 40)
    if g_service!.n != 5 or g_service!.driver.last != 40: return 2
    var local: Service? = Some(fresh())
    local!.poll()
    if local!.poll() != 2: return 3
    var h = Holder(service: Some(fresh()))
    h.service!.poll()
    if h.service!.poll() != 2: return 4
    # A binding, a stored element and a returned value are copies.
    var bound = g_service!
    bound.n = 9
    bound.driver.last = 9
    var list = [g_service!]
    list[0].n = 8
    var back = taken()
    back.driver.last = 7
    var wrapped = Holder(service: Some(g_service!))
    wrapped.service!.set(6, 6)
    if g_service!.n != 5 or g_service!.driver.last != 40: return 5
    if bound.n != 9 or list[0].n != 8 or back.driver.last != 7 or wrapped.service!.n != 6: return 6
    0
"#;
    assert_eq!(run_interp_i64(src), 0, "interpreter");
    assert_eq!(run_jit_i64(src), 0, "cranelift JIT");
}

/// `x?` gives a value: a method on it does not write to `x`.
#[test]
fn try_operator_is_not_a_place_for_writes() {
    let src = r#"
struct Service:
    n: i64
    me poll() -> i64:
        self.n = self.n + 1
        self.n

fn twice(s: Result<Service, text>) -> Result<i64, text>:
    (s?).poll()
    Ok((s?).poll())

fn main() -> i64:
    twice(Ok(Service(n: 0))).unwrap()
"#;
    assert_eq!(run_interp_i64(src), 1, "interpreter");
    assert_eq!(run_jit_i64(src), 1, "cranelift JIT");
}

/// A class field of a copied struct stays the same object, also when a module
/// imported later has a struct of the same name. The SimpleOS desktop got a
/// kernel scheduler with the size of `std.ecs.system.Scheduler`.
#[test]
fn class_field_is_shared_when_another_module_has_a_struct_of_that_name() {
    let kernel = "pub class Scheduler:
    tasks: [i64]
    slot: i64
    last: i64
    static fn new() -> Scheduler:
        Scheduler(tasks: [1], slot: 2, last: 3)
    me set(v: i64):
        self.slot = v
        self.last = v
export Scheduler
";
    let context = "use kernel.{Scheduler}
pub struct Context:
    scheduler: Scheduler
    n: i64
pub fn publish(s: Scheduler) -> Context?:
    Some(Context(scheduler: s, n: 5))
export Context, publish
";
    let library = "struct Scheduler:
    systems: [i64]
    tick: i64
export Scheduler
";
    let window = "use library.{Scheduler}
pub struct Window:
    scheduler: Scheduler
    id: i64
    static fn new() -> Window:
        Window(scheduler: Scheduler(systems: [], tick: 0), id: 4)
export Window
";
    let main = "use kernel.{Scheduler}
use context.{publish}
use window.{Window}

fn main() -> i64:
    val w = Window.new()
    val made = publish(Scheduler.new())
    if not made.?: return 1
    val first = made.unwrap()
    val second = made.unwrap()
    first.scheduler.set(9)
    print \"{w.id} {second.scheduler.slot} {second.scheduler.last}\"
    0
";
    let (code, stdout, stderr) = build_and_run_native_project(
        &[
            ("kernel.spl", kernel),
            ("context.spl", context),
            ("library.spl", library),
            ("window.spl", window),
            ("main.spl", main),
        ],
        "cranelift",
    );
    assert_eq!((code, stdout.trim()), (0, "4 9 9"), "stderr: {stderr}");
}

#[test]
fn struct_in_list_tuple_and_optional_copies_on_store_and_extract() {
    let src = r#"
struct D:
    a: i64

fn main() -> i64:
    var p = D(a: 1)
    val q = [p]
    p.a = 9
    if q[0].a != 1 or p.a != 9:
        return 1

    var p2 = D(a: 2)
    val tup = (p2, 100)
    p2.a = 8
    if tup.0.a != 2 or p2.a != 8:
        return 2

    var p3 = D(a: 3)
    val opt = Some(p3)
    p3.a = 7
    var u1 = opt.unwrap()
    if u1.a != 3:
        return 3
    u1.a = 55
    if opt.unwrap().a != 3:
        return 4

    var u2 = opt!
    u2.a = 66
    if (opt!).a != 3:
        return 5

    var fallback = D(a: 40)
    var u3 = opt ?? fallback
    u3.a = 77
    if (opt ?? fallback).a != 3:
        return 6

    val none_opt: Option<D> = None
    var u4 = none_opt ?? fallback
    fallback.a = 49
    if u4.a != 40:
        return 7

    val lst = [D(a: 15)]
    var fb2 = D(a: 90)
    var u5 = lst.first() ?? fb2
    u5.a = 88
    if lst[0].a != 15:
        return 8

    0
"#;
    assert_eq!(run_interp_i64(src), 0);
    assert_eq!(run_jit_i64(src), 0);
}

#[test]
fn native_unimported_struct_copy_and_struct_dict_keys_pass_on_cranelift() {
    let mod_m = r#"
struct Pair:
    a: i64
    b: i64

pub class BoxPair:
    p: Pair
    xs: [Pair]

pub fn pair(n: i64) -> Pair:
    Pair(a: n, b: n + 10)

pub fn box_pair(n: i64) -> BoxPair:
    BoxPair(p: Pair(a: n, b: 1), xs: [Pair(a: n + 2, b: 3)])

pub fn read_a(x: Pair) -> i64:
    x.a
"#;
    let main_spl = r#"use m.{pair, box_pair, read_a}

class NodeKey:
    id: i64

fn main():
    var p = pair(1)
    var q = p
    q.a = 9

    val holder = box_pair(5)
    var from_field = holder.p
    from_field.a = 50
    var from_elem = holder.xs[0]
    from_elem.a = 70

    var d = {}
    val k1 = pair(42)
    d[k1] = 100
    var k2 = k1
    val hit_copy = d.contains_key(k2)
    val hit_fresh = d.contains_key(pair(42))
    d[pair(42)] = 250

    var dc = {}
    val c1 = NodeKey(id: 7)
    val c2 = NodeKey(id: 7)
    dc[c1] = 11
    dc[c2] = 22

    print "{p.a} {q.a} {holder.p.a} {holder.xs[0].a} {read_a(p)} {hit_copy} {hit_fresh} {d.len()} {d[k1]} {dc.len()}"
"#;
    let (code, stdout, stderr) =
        build_and_run_native_project(&[("m.spl", mod_m), ("main.spl", main_spl)], "cranelift");
    assert_eq!(code, 0, "cranelift native exit={code} stderr={stderr}");
    assert_eq!(stdout.trim(), "1 9 5 7 1 true true 1 250 2");

    #[cfg(feature = "llvm")]
    {
        let (lcode, lstdout, lstderr) =
            build_and_run_native_project(&[("m.spl", mod_m), ("main.spl", main_spl)], "llvm");
        assert_eq!(lcode, 0, "llvm native exit={lcode} stderr={lstderr}");
        assert_eq!(lstdout.trim(), "1 9 5 7 1 true true 1 250 2");
    }
}
