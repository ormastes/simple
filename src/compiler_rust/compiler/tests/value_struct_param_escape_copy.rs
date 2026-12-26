//! Regression and copy-count tests for `seed_param_struct_escape_shares_array_buffer_2026-12-16`:
//! escaping by-value value-struct parameters (`f_id`, `f_ret`, `f_tup`, `me set_direct`,
//! `put`, `wrap_put`, `pair(x) -> [x, x]`, `mk2(x, x)`) isolate the caller's and sibling
//! array buffers when the caller still observes them afterwards, while `lex_next`-shaped
//! calls (`slot_store(loaded)` followed by scalar-only reads/calls) keep zero per-token
//! `rt_array_copy` emissions.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const ESCAPE_DEFS: &str = r#"
struct Lx:
    chars: [text]
    pos: i64
    kind: i64
    cur_start: i64
    cur_text: text

struct Holder:
    lx: Lx

var g_slot: [Lx] = []

fn f_id(l: Lx) -> Lx:
    l

fn f_ret(l: Lx) -> Lx:
    return l

fn f_tup(l: Lx) -> (Lx, i64):
    (l, 1)

impl Holder:
    me set_direct(l: Lx):
        self.lx = l

fn put(l: Lx):
    g_slot[0] = l

fn wrap_put(l: Lx):
    put(l)

fn mk2(a: Lx, b: Lx) -> (Lx, Lx):
    (a, b)

struct V:
    data: [i64]

fn pair(x: V) -> [V]:
    [x, x]

var scalar_sink: [i64] = [0]

fn save_scalars(l: Lx):
    scalar_sink[0] = l.pos + l.kind + l.cur_start

fn lex_next_with_scalar_reads() -> i64:
    var loaded: Lx = g_slot[0]
    loaded.pos = loaded.pos + 1
    loaded.kind = 7
    put(loaded)
    save_scalars(loaded)
    val p = loaded.pos
    val s = loaded.cur_start
    val t = loaded.cur_text
    if t == "ok":
        return p + s + loaded.kind
    p + loaded.kind
"#;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

fn per_token_copies(m: &mir::MirModule, name: &str) -> usize {
    let root = m
        .functions
        .iter()
        .find(|f| f.name == name || f.name.ends_with(&format!(".{name}")))
        .unwrap_or_else(|| panic!("no {name}"));
    let count = |func: &mir::MirFunction| {
        func.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| is_call(i, "rt_array_copy"))
            .count()
    };
    let callees: Vec<&str> = root
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::Call { target, .. } => Some(target.name()),
            _ => None,
        })
        .collect();
    count(root)
        + callees
            .iter()
            .filter_map(|c| m.functions.iter().find(|f| f.name == *c))
            .map(count)
            .sum::<usize>()
}

#[test]
fn f_id_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    var m = f_id(a)\n    m.chars.push(\"z\")\n    a.chars.len() * 10 + m.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn f_ret_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    var m = f_ret(a)\n    m.chars.push(\"z\")\n    a.chars.len() * 10 + m.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn f_tup_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    val p = f_tup(a)\n    var q = p.0\n    q.chars.push(\"z\")\n    a.chars.len() * 10 + q.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn set_direct_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    var h = Holder(lx: Lx(chars: [], pos: 0, kind: 0, cur_start: 0, cur_text: \"\"))\n    h.set_direct(a)\n    h.lx.chars.push(\"z\")\n    a.chars.len() * 10 + h.lx.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn put_and_transitive_wrap_put_isolate_caller_array_buffer() {
    let src_put = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    g_slot = [Lx(chars: [], pos: 0, kind: 0, cur_start: 0, cur_text: \"\")]\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    put(a)\n    var popped: Lx = g_slot[0]\n    popped.chars.push(\"z\")\n    a.chars.len() * 10 + popped.chars.len()\n"
    );
    assert_eq!(run_jit(&src_put), 34);

    let src_wrap = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    g_slot = [Lx(chars: [], pos: 0, kind: 0, cur_start: 0, cur_text: \"\")]\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    wrap_put(a)\n    var popped: Lx = g_slot[0]\n    popped.chars.push(\"z\")\n    a.chars.len() * 10 + popped.chars.len()\n"
    );
    assert_eq!(run_jit(&src_wrap), 34);
}

#[test]
fn pair_repeated_array_element_isolates_caller_and_siblings() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val v = V(data: [101])\n    var r = pair(v)\n    r[0].data[0] = 909\n    v.data[0] * 1000000 + r[1].data[0] * 1000 + r[0].data[0]\n"
    );
    assert_eq!(run_jit(&src), 101101909);
}

#[test]
fn mk2_duplicate_escaping_args_isolate_caller_and_each_other() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val x = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    val res = mk2(x, x)\n    var r0 = res.0\n    var r1 = res.1\n    r0.chars.push(\"z\")\n    x.chars.len() * 100 + r1.chars.len() * 10 + r0.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 334);
}

#[test]
fn lex_next_with_scalar_reads_keeps_zero_array_copies() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    g_slot = [Lx(chars: [\"a\", \"b\"], pos: 2, kind: 0, cur_start: 4, cur_text: \"ok\")]\n    val r = lex_next_with_scalar_reads()\n    r * 10 + scalar_sink[0]\n"
    );
    let hir = parse_and_lower(&src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    assert_eq!(per_token_copies(&mir, "lex_next_with_scalar_reads"), 0);
    // loaded.pos 2->3, cur_start 4, kind 7 => r = 3 + 4 + 7 = 14; scalar_sink[0] = 3 + 7 + 4 = 14 => 154
    assert_eq!(run_jit(&src), 154);
}

#[test]
fn imported_transient_promote_emits_zero_copies_and_preserves_pointer_identity() {
    use simple_compiler::hir::Lowerer;
    use simple_compiler::module_resolver::ModuleResolver;

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).expect("create src dir");

    let transient_api_path = src.join("transient_api.spl");
    let transient_api_src = r#"
extern fn rt_transient_heap_promote<T>(value: T) -> bool
extern fn rt_transient_heap_adopt<T>(value: T) -> bool

pub fn transient_promote<T>(mut value: T) -> bool:
    rt_transient_heap_promote(value)

pub fn transient_heap_promote_v1<T>(mut value: T) -> bool:
    rt_transient_heap_promote(value)

pub fn transient_adopt<T>(mut value: T) -> bool:
    rt_transient_heap_adopt(value)

pub fn transient_heap_adopt_v1<T>(mut value: T) -> bool:
    rt_transient_heap_adopt(value)
"#;
    std::fs::write(&transient_api_path, transient_api_src).expect("write transient_api.spl");

    let main_path = src.join("main.spl");
    let main_src = r#"
use transient_api.{transient_promote, transient_heap_promote_v1, transient_adopt, transient_heap_adopt_v1}

extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool
extern fn rt_transient_heap_promote<T>(value: T) -> bool

struct Payload:
    items: [i64]
    meta: {text: i64}

fn build_and_promote_one(x: i64, k_val: i64) -> Payload:
    val b = rt_transient_array_scope_begin()
    val p = Payload(items: [x], meta: {"k": k_val})
    val pause = rt_transient_array_scope_pause()
    val ok = transient_promote(p)
    val e = rt_transient_array_scope_end()
    if not b or not pause or not ok or not e:
        return Payload(items: [-1], meta: {"k": -1})
    p

fn build_and_promote_v1(x: i64, k_val: i64) -> Payload:
    val b = rt_transient_array_scope_begin()
    val p = Payload(items: [x], meta: {"k": k_val})
    val pause = rt_transient_array_scope_pause()
    val ok = transient_heap_promote_v1(p)
    val e = rt_transient_array_scope_end()
    if not b or not pause or not ok or not e:
        return Payload(items: [-1], meta: {"k": -1})
    p

fn exercise_adopt_and_rt(mut p: Payload) -> i64:
    val _a1 = transient_adopt(p)
    val _a2 = transient_heap_adopt_v1(p)
    val _r1 = rt_transient_heap_promote(p)
    p.items[0] + p.meta["k"]

fn main() -> i64:
    val p1 = build_and_promote_one(41, 7)
    val p2 = build_and_promote_v1(53, 9)
    # Open and close a fresh transient scope to overwrite any unpromoted slots.
    val _sb = rt_transient_array_scope_begin()
    val _junk1 = [111, 222, 333]
    val _junk2 = {"x": 999}
    val _se = rt_transient_array_scope_end()
    val _p1_sum = exercise_adopt_and_rt(p1)
    p1.items[0] * 100000 + p1.meta["k"] * 10000 + p2.items[0] * 100 + p2.meta["k"]
"#;
    std::fs::write(&main_path, main_src).expect("write main.spl");

    let api_ast = Parser::new(transient_api_src).parse().expect("parse api");
    let mut api_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root.clone(), src.clone()), transient_api_path);
    api_lowerer.set_strict_mode(false);
    let api_hir = api_lowerer.lower_module(&api_ast).expect("HIR api");
    let api_mir = mir::lower_to_mir(&api_hir).expect("MIR api");

    let main_ast = Parser::new(main_src).parse().expect("parse main");
    let mut main_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root, src), main_path);
    main_lowerer.set_strict_mode(false);
    let main_hir = main_lowerer.lower_module(&main_ast).expect("HIR main");
    assert!(main_hir.imported_function_names.contains("transient_promote"));
    assert!(main_hir.imported_function_names.contains("transient_heap_promote_v1"));
    assert!(main_hir.imported_function_names.contains("transient_adopt"));
    assert!(main_hir.imported_function_names.contains("transient_heap_adopt_v1"));

    let main_mir = mir::lower_to_mir(&main_hir).expect("MIR main");

    for fn_name in ["build_and_promote_one", "build_and_promote_v1", "exercise_adopt_and_rt"] {
        let func = main_mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name}"));
        let insts: Vec<&MirInst> = func.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        let agg_copies = insts
            .iter()
            .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
            .count();
        let array_copies = insts.iter().filter(|i| is_call(i, "rt_array_copy")).count();
        let alloc_calls = insts.iter().filter(|i| is_call(i, "rt_alloc")).count();
        assert_eq!(agg_copies, 0, "{fn_name} must emit 0 AggregateCopy instructions: {insts:#?}");
        assert_eq!(array_copies, 0, "{fn_name} must emit 0 rt_array_copy calls: {insts:#?}");
        assert_eq!(alloc_calls, 0, "{fn_name} must emit 0 rt_alloc calls: {insts:#?}");
    }

    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&api_mir).expect("compile api_mir");
    jit.compile_module(&main_mir).expect("compile main_mir");
    let got = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(got, 41 * 100000 + 7 * 10000 + 53 * 100 + 9);
}

#[test]
fn spab_source_reader_with_imported_scalar_read_and_slice_emits_zero_copies() {
    use simple_compiler::hir::Lowerer;
    use simple_compiler::module_resolver::ModuleResolver;

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).expect("create src dir");

    let dep_path = src.join("dep_io.spl");
    let dep_src = r#"
pub fn bytes_read_le_at(bytes: [u8], offset: i64, width: i64) -> u64:
    var acc: u64 = 0
    var i: i64 = 0
    while i < width and (offset + i) < bytes.len():
        val b = bytes[offset + i] as u64
        acc = acc + (b * ((i + 1) as u64))
        i = i + 1
    acc

pub fn bytes_to_text_stub(bytes: [u8]) -> text:
    if bytes.len() == 0:
        return ""
    "ok"

pub fn read_mapped_u32(map_handle: i64, size: i64, open: bool, offset: u64) -> i64:
    if not open or map_handle < 0:
        return -1
    (offset as i64) + size

pub fn read_mapped_slice(map_handle: i64, open: bool, offset: u64, width: u64) -> [u8]:
    if not open or map_handle < 0:
        return []
    var out: [u8] = []
    out.push(((offset + width) as i64) as u8)
    out

pub fn imported_struct_scalar_query(bytes: [u8]) -> i64:
    bytes.len()
"#;
    std::fs::write(&dep_path, dep_src).expect("write dep_io.spl");

    let main_path = src.join("main.spl");
    let main_src = r#"
use dep_io.{bytes_read_le_at, bytes_to_text_stub, read_mapped_u32, read_mapped_slice, imported_struct_scalar_query}

class MappedView:
    map_handle: i64
    size: i64
    open: bool

struct PackPort:
    read_slice_fn: fn(MappedView, u64, u64) -> [u8]

struct Src:
    mapped: bool
    view: MappedView
    bytes: [u8]
    size: i64
    base_offset: i64
    port: PackPort?

fn _get_le(bytes: [u8], at: i64, width: i64) -> i64:
    bytes_read_le_at(bytes, at, width) as i64

fn _slice(bytes: [u8], at: i64, len: i64) -> [u8]:
    bytes[at:at + len]

fn _le(src: Src, at: i64, width: i64) -> i64:
    if not src.mapped:
        return _get_le(src.bytes, src.base_offset + at, width)
    match src.port:
        case Some(p):
            val part = (p.read_slice_fn)(src.view, at.to_u64(), width.to_u64())
            return _get_le(part, 0, width)
        case None:
            pass_do_nothing
    if width == 4:
        return read_mapped_u32(src.view.map_handle, src.view.size, src.view.open, at.to_u64())
    val part = read_mapped_slice(src.view.map_handle, src.view.open, at.to_u64(), width.to_u64())
    _get_le(part, 0, width)

fn _txt(src: Src, at: i64, len: i64) -> text:
    if at < 0 or len <= 0 or at + len > src.size:
        return ""
    bytes_to_text_stub(_slice(src.bytes, src.base_offset + at, len))

fn _string_in(src: Src, off: i64) -> text:
    val start = _le(src, off, 4)
    val end = _le(src, off + 4, 4)
    _txt(src, start, end - start)

class Render:
    src: Src
    parts: [text]

    me pool(n: i64):
        var i = 0
        while i < n:
            val v = _le(self.src, i, 4)
            self.parts.push(_string_in(self.src, v % 2))
            i = i + 1

fn main() -> i64:
    val data: [u8] = [0u8, 2u8, 1u8, 2u8, 3u8, 4u8]
    val q = imported_struct_scalar_query(data)
    val view = MappedView(map_handle: 1, size: data.len(), open: false)
    val s = Src(mapped: false, view: view, bytes: data, size: data.len(), base_offset: 0, port: None)
    var r = Render(src: s, parts: [])
    r.pool(2)
    q * 10 + r.parts.len()
"#;
    std::fs::write(&main_path, main_src).expect("write main.spl");

    let dep_ast = Parser::new(dep_src).parse().expect("parse dep_io");
    let mut dep_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root.clone(), src.clone()), dep_path);
    dep_lowerer.set_strict_mode(false);
    let dep_hir = dep_lowerer.lower_module(&dep_ast).expect("HIR dep_io");
    let dep_mir = mir::lower_to_mir(&dep_hir).expect("MIR dep_io");

    let main_ast = Parser::new(main_src).parse().expect("parse main");
    let mut main_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root, src), main_path);
    main_lowerer.set_strict_mode(false);
    let main_hir = main_lowerer.lower_module(&main_ast).expect("HIR main");
    assert!(main_hir.imported_function_names.contains("bytes_read_le_at"));
    assert!(main_hir.imported_function_names.contains("bytes_to_text_stub"));
    assert!(main_hir.imported_function_names.contains("read_mapped_u32"));
    assert!(main_hir.imported_function_names.contains("read_mapped_slice"));
    assert!(main_hir.imported_function_names.contains("imported_struct_scalar_query"));

    let main_mir = mir::lower_to_mir(&main_hir).expect("MIR main");

    for fn_name in ["_string_in", "Render.pool"] {
        let func = main_mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name}"));
        let insts: Vec<&MirInst> = func.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        let array_copies = insts.iter().filter(|i| is_call(i, "rt_array_copy")).count();
        assert_eq!(
            array_copies, 0,
            "{fn_name} must emit 0 rt_array_copy calls: {insts:#?}"
        );
    }

    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&dep_mir).expect("compile dep_mir");
    jit.compile_module(&main_mir).expect("compile main_mir");
    let got = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(got, 62);
}

#[test]
fn imported_non_scalar_or_void_callee_still_isolates_value_struct() {
    use simple_compiler::hir::Lowerer;
    use simple_compiler::module_resolver::ModuleResolver;

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).expect("create src dir");

    let ext_path = src.join("ext_api.spl");
    let ext_src = r#"
pub struct Lx:
    chars: [text]
    pos: i64

var ext_slot: [Lx] = []

pub fn ext_id(l: Lx) -> Lx:
    l

pub fn ext_put(l: Lx):
    ext_slot = [l]

pub fn ext_pop_push() -> i64:
    var p = ext_slot[0]
    p.chars.push("w")
    p.chars.len()
"#;
    std::fs::write(&ext_path, ext_src).expect("write ext_api.spl");

    let main_path = src.join("main.spl");
    let main_src = r#"
use ext_api.{Lx, ext_id, ext_put, ext_pop_push}

fn call_ext_id() -> i64:
    val a = Lx(chars: ["a", "b", "c"], pos: 1)
    var m = ext_id(a)
    m.chars.push("z")
    a.chars.len() * 10 + m.chars.len()

fn call_ext_put() -> i64:
    val a = Lx(chars: ["a", "b", "c"], pos: 2)
    ext_put(a)
    val n = ext_pop_push()
    a.chars.len() * 10 + n

fn main() -> i64:
    call_ext_id() * 100 + call_ext_put()
"#;
    std::fs::write(&main_path, main_src).expect("write main.spl");

    let ext_ast = Parser::new(ext_src).parse().expect("parse ext_api");
    let mut ext_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root.clone(), src.clone()), ext_path);
    ext_lowerer.set_strict_mode(false);
    let ext_hir = ext_lowerer.lower_module(&ext_ast).expect("HIR ext_api");
    let ext_mir = mir::lower_to_mir(&ext_hir).expect("MIR ext_api");

    let main_ast = Parser::new(main_src).parse().expect("parse main");
    let mut main_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root, src), main_path);
    main_lowerer.set_strict_mode(false);
    let main_hir = main_lowerer.lower_module(&main_ast).expect("HIR main");
    assert!(main_hir.imported_function_names.contains("ext_id"));
    assert!(main_hir.imported_function_names.contains("ext_put"));

    let mut main_mir = mir::lower_to_mir(&main_hir).expect("MIR main");

    for fn_name in ["call_ext_id", "call_ext_put"] {
        let func = main_mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name}"));
        let insts: Vec<&MirInst> = func.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        let array_copies = insts.iter().filter(|i| is_call(i, "rt_array_copy")).count();
        assert!(
            array_copies >= 1,
            "{fn_name} must emit at least 1 rt_array_copy to isolate caller buffer: {insts:#?}"
        );
    }

    main_mir.functions.retain(|f| f.name != "Lx");
    main_mir.globals.retain(|(name, _, _)| name != "Lx");
    main_mir.global_init_functions.remove("Lx");
    main_mir.local_globals.remove("Lx");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&ext_mir).expect("compile ext_mir");
    jit.compile_module(&main_mir).expect("compile main_mir");
    let got = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(got, 3434);
}

#[test]
fn imported_result_fn_is_not_enum_ctor_and_emits_zero_dict_copies() {
    use simple_compiler::hir::Lowerer;
    use simple_compiler::module_resolver::ModuleResolver;

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).expect("create src dir");

    let dep_path = src.join("vis_mod.spl");
    let dep_src = r#"
pub class Evidence:
    items: [i64]

pub fn visibility_reads(inv: Dict<text, text>, sel: Dict<text, text>, k: text) -> Result<Evidence, text>:
    var xs: [i64] = []
    if inv.contains_key(k) and sel.contains_key(k):
        if inv[k] == sel[k]:
            xs.push(1)
    Ok(Evidence(items: xs))
"#;
    std::fs::write(&dep_path, dep_src).expect("write vis_mod.spl");

    let main_path = src.join("main.spl");
    let main_src = r#"
use vis_mod.{Evidence, visibility_reads}

fn driver(inv: Dict<text, text>, sel: Dict<text, text>, keys: [text]) -> i64:
    var total = 0
    for k in keys:
        val observed = visibility_reads(inv, sel, k)
        if observed.is_ok():
            var ev = observed.unwrap()
            ev.items.push(1)
            total = total + ev.items.len()
    total

fn enum_ctor_still_copies() -> i64:
    var inv: Dict<text, text> = {"k": "v"}
    val wrapped = Result.Ok(inv)
    var inner = wrapped.unwrap()
    inner["k"] = "mutated"
    inv.len()
"#;
    std::fs::write(&main_path, main_src).expect("write main.spl");

    let dep_ast = Parser::new(dep_src).parse().expect("parse vis_mod");
    let mut dep_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root.clone(), src.clone()), dep_path);
    dep_lowerer.set_strict_mode(false);
    let _dep_hir = dep_lowerer.lower_module(&dep_ast).expect("HIR vis_mod");

    let main_ast = Parser::new(main_src).parse().expect("parse main");
    let mut main_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root, src), main_path);
    main_lowerer.set_strict_mode(false);
    let main_hir = main_lowerer.lower_module(&main_ast).expect("HIR main");
    assert!(main_hir.imported_function_names.contains("visibility_reads"));

    let main_mir = mir::lower_to_mir(&main_hir).expect("MIR main");

    let driver_fn = main_mir
        .functions
        .iter()
        .find(|f| f.name == "driver")
        .expect("missing driver");
    let driver_insts: Vec<&MirInst> = driver_fn.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let driver_dict_copies = driver_insts.iter().filter(|i| is_call(i, "rt_dict_copy")).count();
    assert_eq!(
        driver_dict_copies, 0,
        "driver calling imported Result-returning fn must emit 0 rt_dict_copy calls: {driver_insts:#?}"
    );

    let ctor_fn = main_mir
        .functions
        .iter()
        .find(|f| f.name == "enum_ctor_still_copies")
        .expect("missing enum_ctor_still_copies");
    let ctor_insts: Vec<&MirInst> = ctor_fn.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let ctor_dict_copies = ctor_insts.iter().filter(|i| is_call(i, "rt_dict_copy")).count();
    assert!(
        ctor_dict_copies >= 1,
        "genuine Result.Ok ctor wrapping mutated dict must still emit >= 1 rt_dict_copy: {ctor_insts:#?}"
    );
}

#[test]
fn transient_promotion_carrier_enums_do_not_copy_array_payloads() {
    let src = r#"
enum HirPhaseMemoRoot:
    Texts([text])
    Ints([i64])

enum ModuleSurfaceRoot:
    Texts([text])

enum RegularRoot:
    Ints([i64])

fn hir_phase_memo_promote_roots(roots: [HirPhaseMemoRoot]) -> bool:
    true

fn module_surface_promote_roots(roots: [ModuleSurfaceRoot]) -> bool:
    true

class MemoHolder:
    buckets: [i64]
    keys: [text]

    me promote_memo() -> bool:
        var roots: [HirPhaseMemoRoot] = []
        roots.push(HirPhaseMemoRoot.Ints(self.buckets))
        roots.push(HirPhaseMemoRoot.Texts(self.keys))
        self.buckets.push(-1)
        hir_phase_memo_promote_roots(roots)

struct SurfaceHolder:
    composite_names: [text]

fn promote_surface_fields(surface: SurfaceHolder) -> bool:
    var fields: [ModuleSurfaceRoot] = []
    fields.push(ModuleSurfaceRoot.Texts(surface.composite_names))
    module_surface_promote_roots(fields)

fn regular_enum_still_copies() -> i64:
    var xs: [i64] = [1, 2]
    val wrapped = RegularRoot.Ints(xs)
    xs.push(3)
    match wrapped:
        case RegularRoot.Ints(ys): ys.len()
"#;
    let ast = Parser::new(src).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");

    let promote_memo = mir
        .functions
        .iter()
        .find(|f| f.name == "MemoHolder.promote_memo" || f.name.ends_with(".promote_memo"))
        .expect("missing MemoHolder.promote_memo");
    let promote_memo_insts: Vec<&MirInst> = promote_memo.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let promote_memo_copies = promote_memo_insts.iter().filter(|i| is_call(i, "rt_array_copy")).count();
    assert_eq!(
        promote_memo_copies, 0,
        "HirPhaseMemoRoot carrier must not emit rt_array_copy: {promote_memo_insts:#?}"
    );

    let promote_surface = mir
        .functions
        .iter()
        .find(|f| f.name == "promote_surface_fields" || f.name.ends_with(".promote_surface_fields"))
        .expect("missing promote_surface_fields");
    let promote_surface_insts: Vec<&MirInst> =
        promote_surface.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let promote_surface_copies = promote_surface_insts
        .iter()
        .filter(|i| is_call(i, "rt_array_copy"))
        .count();
    assert_eq!(
        promote_surface_copies, 0,
        "ModuleSurfaceRoot carrier must not emit rt_array_copy: {promote_surface_insts:#?}"
    );

    let regular = mir
        .functions
        .iter()
        .find(|f| f.name == "regular_enum_still_copies")
        .expect("missing regular_enum_still_copies");
    let regular_insts: Vec<&MirInst> = regular.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let regular_copies = regular_insts.iter().filter(|i| is_call(i, "rt_array_copy")).count();
    assert!(
        regular_copies >= 1,
        "regular enum wrapping mutated array must still emit >= 1 rt_array_copy: {regular_insts:#?}"
    );
}
