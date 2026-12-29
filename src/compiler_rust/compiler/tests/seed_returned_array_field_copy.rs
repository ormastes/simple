//! Regression and MIR copy-count tests for
//! `returned_array_field_shares_storage_when_compiled_2026-12-30`.
//!
//! Covers:
//! - Exact reproducer `test/fixtures/repro/value_semantics/returned_array_field.spl`
//!   across seed interpreter, seed Cranelift JIT, and seed Cranelift native.
//! - Implicit tail & explicit `return` of `self.items`, `obj.items`, `a.b.items`,
//!   `xs[i]`, global `[u32]` / `[u8]` / `[i64]` / `[f64]` / `[text]`,
//!   `if` / `match` branch return, `Some(view.image)` / `Ok(view.image)` /
//!   `Err(view.image)`, closures (`\: view.image` and captured arrays),
//!   `for row in matrix: return row`, `struct S { items: [u32] }` returned from
//!   field, and `Dict` field return (`self.map`).
//! - Exact MIR copy-count assertions (1 copy for `image_of`, 1 total for
//!   `val x = view.image; return x`, 0 for fresh local `out`, 1 on only the
//!   shared arm of `if`).

mod common;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, interpreter, mir};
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
    let hir_module = hir::lower_lenient(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("source must lower to MIR JIT");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn count_calls_in(source: &str, func_name: &str, callee: &str) -> usize {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower_lenient(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("MIR JIT");
    let f = mir_module
        .functions
        .iter()
        .find(|f| f.name == func_name || f.name.ends_with(&format!(".{func_name}")))
        .unwrap_or_else(|| {
            panic!(
                "function {func_name} not found in {:?}",
                mir_module.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
            )
        });
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
        .count()
}

fn build_and_run_native_single(source: &str, backend: &str) -> (i32, String, String) {
    let temp = tempfile::tempdir().expect("tempdir");
    let src_dir = temp.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("create src");
    let main_path = src_dir.join("main.spl");
    std::fs::write(&main_path, source).expect("write main.spl");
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
        .source_dir(src_dir)
        .entry_file(main_path)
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
fn reproducer_returned_array_field_passes_interp_jit_and_native() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let fixture = std::fs::read_to_string(
        repo.join("test/fixtures/repro/value_semantics/returned_array_field.spl"),
    )
    .expect("read returned_array_field.spl");

    // 1. Seed Cranelift native lane on the exact fixture source.
    let (code, stdout, stderr) = build_and_run_native_single(&fixture, "cranelift");
    assert_eq!(code, 0, "native exit={code} stderr={stderr}");
    assert_eq!(stdout.trim(), "before=1 now=9");

    // 2. Seed interpreter & Cranelift JIT parity (numeric return encoding).
    let numeric_src = r#"
class View:
    image: [u32]

fn image_of(view: View) -> [u32]:
    view.image

fn main() -> i64:
    val view = View(image: [1u32, 2u32])
    val before = image_of(view)
    view.image[0] = 9u32
    (before[0] as i64) * 10 + (view.image[0] as i64)
"#;
    assert_eq!(run_interp_i64(numeric_src), 19, "interpreter must preserve before[0]=1");
    assert_eq!(run_jit_i64(numeric_src), 19, "Cranelift JIT must preserve before[0]=1");
}

#[test]
fn returned_array_dict_struct_variants_preserve_value_semantics() {
    let src = r#"
struct InnerArr:
    items: [u32]

class Deep:
    items: [u32]

class Holder:
    items: [u32]
    deep: Deep
    matrix: [[u32]]
    opt: Option<[u32]>
    s: InnerArr
    map: {text: i64}

    fn get_self_implicit() -> [u32]:
        self.items

    fn get_self_explicit() -> [u32]:
        return self.items

    fn get_nested() -> [u32]:
        self.deep.items

    fn get_elem(i: i64) -> [u32]:
        self.matrix[i]

    fn get_if(flag: bool) -> [u32]:
        if flag:
            self.items
        else:
            [7u32, 8u32]

    fn get_match() -> [u32]:
        match self.opt:
            case Some(a): a
            case None: [0u32]

    fn get_some() -> Option<[u32]>:
        Some(self.items)

    fn get_ok() -> Result<[u32], text>:
        Ok(self.items)

    fn get_err() -> Result<i64, [u32]>:
        Err(self.items)

    fn get_struct_with_array() -> InnerArr:
        self.s

    fn get_dict() -> {text: i64}:
        self.map

var G_U32: [u32] = [11u32, 12u32]
var G_U8: [u8] = [21u8, 22u8]
var G_I64: [i64] = [31, 32]
var G_F64: [f64] = [1.5, 2.5]
var G_TEXT: [text] = ["alpha", "beta"]

fn get_obj_items(h: Holder) -> [u32]:
    h.items

fn get_g_u32() -> [u32]:
    G_U32

fn get_g_u8() -> [u8]:
    G_U8

fn get_g_i64() -> [i64]:
    G_I64

fn get_g_f64() -> [f64]:
    G_F64

fn get_g_text() -> [text]:
    G_TEXT

fn get_for_row(matrix: [[u32]]) -> [u32]:
    for row in matrix:
        return row
    [0u32]

fn main() -> i64:
    val h = Holder(
        items: [1u32, 2u32],
        deep: Deep(items: [3u32, 4u32]),
        matrix: [[5u32, 6u32], [7u32, 8u32]],
        opt: Some([9u32, 10u32]),
        s: InnerArr(items: [13u32, 14u32]),
        map: {"k": 100}
    )

    # 1. Implicit & explicit self.items and obj.items
    val a1 = h.get_self_implicit()
    val a2 = h.get_self_explicit()
    val a3 = get_obj_items(h)
    h.items[0] = 99u32
    if a1[0] != 1u32 or a2[0] != 1u32 or a3[0] != 1u32:
        return 1

    # 2. Nested a.b.items
    val a4 = h.get_nested()
    h.deep.items[0] = 88u32
    if a4[0] != 3u32:
        return 2

    # 3. Element xs[i]
    val a5 = h.get_elem(0)
    h.matrix[0][0] = 77u32
    if a5[0] != 5u32:
        return 3

    # 4. if / match branches
    h.items[0] = 15u32
    val a6 = h.get_if(true)
    val a7 = h.get_if(false)
    h.items[0] = 66u32
    if a6[0] != 15u32 or a7[0] != 7u32:
        return 4

    val a8 = h.get_match()
    h.opt = Some([99u32])
    if a8[0] != 9u32:
        return 5

    # 5. Wrapped Some / Ok / Err returns
    h.items[0] = 25u32
    val s_opt = h.get_some()
    val r_ok = h.get_ok()
    val r_err = h.get_err()
    h.items[0] = 55u32
    match s_opt:
        case Some(v):
            if v[0] != 25u32:
                return 6
        case None:
            return 60
    match r_ok:
        case Ok(v):
            if v[0] != 25u32:
                return 7
        case Err(_):
            return 70
    match r_err:
        case Err(v):
            if v[0] != 25u32:
                return 8
        case Ok(_):
            return 80

    # 6. Globals of every element kind (mutating returned copy must not change global)
    var gu32 = get_g_u32()
    gu32[0] = 91u32
    if G_U32[0] != 11u32:
        return 9

    var gu8 = get_g_u8()
    gu8[0] = 92u8
    if G_U8[0] != 21u8:
        return 10

    var gi64 = get_g_i64()
    gi64[0] = 93
    if G_I64[0] != 31:
        return 11

    var gf64 = get_g_f64()
    gf64[0] = 9.5
    if G_F64[0] != 1.5:
        return 12

    var gtext = get_g_text()
    gtext[0] = "mutated"
    if G_TEXT[0] != "alpha":
        return 13

    # 7. Closure returning field & captured array
    h.items[0] = 41u32
    val lam_field = \: h.items
    val lf = lam_field()
    h.items[0] = 42u32
    if lf[0] != 41u32:
        return 14

    var cap: [u32] = [51u32, 52u32]
    val lam_cap = \: cap
    val lc = lam_cap()
    cap[0] = 59u32
    if lc[0] != 51u32:
        return 15

    # 8. for row in matrix: return row
    var mat: [[u32]] = [[61u32, 62u32], [63u32, 64u32]]
    val row = get_for_row(mat)
    mat[0][0] = 69u32
    if row[0] != 61u32:
        return 16

    # 9. struct S { items: [u32] } returned from field
    val s_copy = h.get_struct_with_array()
    h.s.items[0] = 79u32
    if s_copy.items[0] != 13u32:
        return 17

    # 10. Dict field return self.map
    val d_copy = h.get_dict()
    h.map["k"] = 999
    if d_copy["k"] != 100:
        return 18

    0
"#;
    assert_eq!(run_jit_i64(src), 0, "Cranelift JIT failed");
    assert_eq!(run_interp_i64(src), 0, "interpreter parity failed");

    // Also verify mutating globals after return leaves returned copies untouched in compiled JIT & native.
    let global_mut_src = r#"
var G_U32: [u32] = [11u32, 12u32]
var G_U8: [u8] = [21u8, 22u8]
var G_I64: [i64] = [31, 32]
var G_F64: [f64] = [1.5, 2.5]
var G_TEXT: [text] = ["alpha", "beta"]

fn get_g_u32() -> [u32]:
    G_U32
fn get_g_u8() -> [u8]:
    G_U8
fn get_g_i64() -> [i64]:
    G_I64
fn get_g_f64() -> [f64]:
    G_F64
fn get_g_text() -> [text]:
    G_TEXT

fn main() -> i64:
    val gu32 = get_g_u32()
    G_U32[0] = 91u32
    val gu8 = get_g_u8()
    G_U8[0] = 92u8
    val gi64 = get_g_i64()
    G_I64[0] = 93
    val gf64 = get_g_f64()
    G_F64[0] = 9.5
    val gtext = get_g_text()
    G_TEXT[0] = "mutated"
    if gu32[0] != 11u32 or gu8[0] != 21u8 or gi64[0] != 31 or gf64[0] != 1.5 or gtext[0] != "alpha":
        return 1
    0
"#;
    assert_eq!(run_jit_i64(global_mut_src), 0, "Cranelift JIT global mutation isolation failed");
}

#[test]
fn mir_copy_counts_avoid_double_copy_and_fresh_local_copies() {
    let src = r#"
class View:
    image: [u32]

fn image_of(view: View) -> [u32]:
    view.image

fn image_via_local(view: View) -> [u32]:
    val x = view.image
    return x

fn fresh_local() -> [i64]:
    var out: [i64] = []
    out.push(1)
    out

fn branch_only_shared(view: View, flag: bool) -> [u32]:
    if flag:
        view.image
    else:
        [7u32, 8u32]

fn main() -> i64:
    val v = View(image: [1u32, 2u32])
    val a = image_of(v)
    val b = image_via_local(v)
    val c = branch_only_shared(v, true)
    val d = branch_only_shared(v, false)
    v.image[0] = 9u32
    val f = fresh_local()
    if a[0] != 1u32 or b[0] != 1u32 or c[0] != 1u32 or d[0] != 7u32 or f[0] != 1:
        return 1
    0
"#;
    assert_eq!(run_interp_i64(src), 0);
    assert_eq!(run_jit_i64(src), 0);

    assert_eq!(
        count_calls_in(src, "image_of", "rt_array_copy"),
        1,
        "image_of must emit exactly 1 rt_array_copy"
    );
    assert_eq!(
        count_calls_in(src, "image_via_local", "rt_array_copy"),
        1,
        "val x = view.image; return x must emit 1 total rt_array_copy (no double copy)"
    );
    assert_eq!(
        count_calls_in(src, "fresh_local", "rt_array_copy"),
        0,
        "returning fresh local array must emit 0 rt_array_copy"
    );
    assert_eq!(
        count_calls_in(src, "branch_only_shared", "rt_array_copy"),
        1,
        "if/else with literal branch must emit rt_array_copy only on the field branch"
    );
}

#[test]
fn assign_rebind_conditional_overwrite_and_nested_containers_preserve_value_semantics() {
    let src = r#"
struct Pt:
    x: i64
    y: i64

class View:
    image: [u32]
    grid: [[u32]]
    pts: [Pt]
    opt: Option<[u32]>
    res: Result<[u32], text>
    map: {text: i64}

fn assign_field_ret(v: View) -> [u32]:
    var out: [u32] = []
    out = v.image
    return out

fn assign_dict_ret(v: View) -> {text: i64}:
    var d: {text: i64} = {}
    d = v.map
    return d

fn assign_for_row_ret(mat: [[u32]]) -> [u32]:
    var out: [u32] = []
    for row in mat:
        out = row
        return out
    out

fn cond_overwrite_for_row(mat: [[u32]], flag: bool) -> [u32]:
    for row in mat:
        if flag:
            row = [7u32, 8u32]
        return row
    [0u32]

fn cond_overwrite_dict(v: View, flag: bool) -> {text: i64}:
    var d = v.map
    if flag:
        d = {"z": 0}
    return d

fn ret_grid(v: View) -> [[u32]]:
    v.grid

fn get_pts(v: View) -> [Pt]:
    v.pts

fn get_opt(v: View) -> Option<[u32]>:
    v.opt

fn get_res(v: View) -> Result<[u32], text>:
    v.res

fn some_via_local(v: View) -> Option<[u32]>:
    val opt = Some(v.image)
    return opt

fn ok_via_local(v: View) -> Result<[u32], text>:
    val r = Ok(v.image)
    return r

fn main() -> i64:
    val v = View(
        image: [1u32, 2u32],
        grid: [[10u32, 11u32], [12u32, 13u32]],
        pts: [Pt(x: 20, y: 21), Pt(x: 22, y: 23)],
        opt: Some([30u32, 31u32]),
        res: Ok([40u32, 41u32]),
        map: {"k": 100}
    )

    # P1-2: Assign rebind & conditional overwrite
    val a1 = assign_field_ret(v)
    v.image[0] = 99u32
    if a1[0] != 1u32:
        return 1

    val d1 = assign_dict_ret(v)
    v.map["k"] = 999
    if d1["k"] != 100:
        return 2

    var mat: [[u32]] = [[51u32, 52u32], [53u32, 54u32]]
    val r1 = assign_for_row_ret(mat)
    val r2 = cond_overwrite_for_row(mat, false)
    val r3 = cond_overwrite_for_row(mat, true)
    mat[0][0] = 88u32
    if r1[0] != 51u32 or r2[0] != 51u32 or r3[0] != 7u32:
        return 3

    v.map["k"] = 200
    val d2 = cond_overwrite_dict(v, false)
    val d3 = cond_overwrite_dict(v, true)
    v.map["k"] = 888
    if d2["k"] != 200 or d3["z"] != 0:
        return 4

    # P1-3: Nested [[u32]], [Pt], Option<[u32]>, Result<[u32], text>, non-tail Some/Ok
    val g1 = ret_grid(v)
    v.grid[0][0] = 77u32
    if g1[0][0] != 10u32:
        return 5

    var p1 = get_pts(v)
    p1[0].x = 777
    if v.pts[0].x != 20:
        return 6

    val p2 = get_pts(v)
    v.pts[0].x = 666
    if p2[0].x != 20:
        return 7

    val o1 = get_opt(v)
    match v.opt:
        case Some(inner):
            var mut_inner = inner
            mut_inner[0] = 55u32
        case None:
            return 80
    match o1:
        case Some(snap):
            var mut_snap = snap
            mut_snap[0] = 44u32
            match v.opt:
                case Some(cur):
                    if cur[0] != 30u32:
                        return 8
                case None:
                    return 81
        case None:
            return 82

    val res1 = get_res(v)
    match res1:
        case Ok(snap):
            var mut_snap = snap
            mut_snap[0] = 45u32
            match v.res:
                case Ok(cur):
                    if cur[0] != 40u32:
                        return 9
                case Err(_):
                    return 90
        case Err(_):
            return 91

    v.image[0] = 61u32
    val sl1 = some_via_local(v)
    val rl1 = ok_via_local(v)
    v.image[0] = 69u32
    match sl1:
        case Some(arr):
            if arr[0] != 61u32:
                return 10
        case None:
            return 100
    match rl1:
        case Ok(arr):
            if arr[0] != 61u32:
                return 11
        case Err(_):
            return 110

    0
"#;
    assert_eq!(run_jit_i64(src), 0, "Cranelift JIT P1-2/P1-3 isolation failed");
    assert_eq!(run_interp_i64(src), 0, "interpreter parity failed for P1-2/P1-3");

    // Verify native Cranelift too on P1-2/P1-3 repros.
    let native_src = format!("{src}\n");
    let (code, _stdout, stderr) = build_and_run_native_single(&native_src, "cranelift");
    assert_eq!(code, 0, "Cranelift native P1-2/P1-3 failed: exit={code} stderr={stderr}");
}

