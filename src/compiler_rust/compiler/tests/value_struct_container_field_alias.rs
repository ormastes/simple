//! Container field & extracted-binding isolation under Cranelift JIT
//! (bug value_struct_container_field_aliasing_2026-12-16).

use simple_compiler::{codegen::JitCompiler, hir, mir};
use simple_parser::Parser;

fn run(source: &str) -> i64 {
    let ast = Parser::new(source).parse().unwrap();
    let hir = hir::lower_lenient(&ast).unwrap();
    let module = mir::lower_to_mir_jit(&hir).unwrap();
    let mut jit = JitCompiler::new_static().unwrap();
    jit.compile_module(&module).unwrap();
    unsafe { jit.call_i64_void("main").unwrap() }
}

#[test]
fn value_struct_dict_and_option_field_writes_keep_original() {
    let answer = run(r#"
struct DictBox:
    entries: Dict<text, i64>

struct OptBox:
    items: [i64]?

struct ArrBox:
    items: [i64]

fn dict_field_write() -> i64:
    var original = DictBox(entries: {"a": 11})
    var copy = original
    copy.entries["a"] = 91
    original.entries["a"]

fn option_field_write() -> i64:
    var original = OptBox(items: Some([11, 22]))
    var copy = original
    if val Some(items) = copy.items:
        items[0] = 91
    match original.items:
        case Some(items): items[0]
        case nil: -1

fn array_push_write() -> i64:
    var rows: [ArrBox] = []
    var row = ArrBox(items: [11, 22])
    rows.push(row)
    row.items[0] = 27
    rows[0].items[0]

fn main() -> i64:
    dict_field_write() * 10000 + option_field_write() * 100 + array_push_write()
"#);
    assert_eq!(answer, 111111);
}

#[test]
fn standalone_dict_optional_and_enum_tuple_fields_isolate_mutations() {
    let answer = run(r#"
enum BoxedArr:
    Arr([i64])
    Empty

struct EnumBox:
    e: BoxedArr

struct TupBox:
    t: ([i64], i64)

fn standalone_dict() -> i64:
    var d = {"k": 11}
    var d2 = d
    d2["k"] = 91
    d["k"]

fn standalone_opt() -> i64:
    val opt: [i64]? = Some([11, 22])
    if val Some(a) = opt:
        a[0] = 91
    (opt ?? [0])[0]

fn enum_field() -> i64:
    val s = EnumBox(e: BoxedArr.Arr([11, 22]))
    var s2 = s
    match s2.e:
        case Arr(a):
            a[0] = 91
        case Empty:
            pass
    match s.e:
        case Arr(b):
            return b[0]
        case Empty:
            return 0

fn tuple_field() -> i64:
    val s = TupBox(t: ([11, 22], 3))
    var s2 = s
    s2.t.0[0] = 91
    s.t.0[0]

fn main() -> i64:
    standalone_dict() * 1000000 + standalone_opt() * 10000 + enum_field() * 100 + tuple_field()
"#);
    assert_eq!(answer, 11111111);
}

#[test]
fn optional_none_and_dict_empty_copy_safely() {
    let answer = run(r#"
struct OptDictBox:
    d: Dict<text, i64>?
    arr: [i64]?

fn main() -> i64:
    var a = OptDictBox(d: nil, arr: nil)
    var b = a
    b.d = Some({"x": 7})
    b.arr = Some([9])
    val x = match b.d:
        case Some(m): m["x"]
        case nil: 0
    val y = (a.arr ?? [11])[0]
    x * 100 + y
"#);
    assert_eq!(answer, 711);
}

#[test]
fn extracted_dict_containers_and_field_assign_isolate_mutations() {
    let answer = run(r#"
struct DictBox:
    entries: Dict<text, i64>

struct ResBox:
    r: Result<Dict<text, i64>, text>

fn dict_option_extract() -> i64:
    val opt: Dict<text, i64>? = Some({"k": 11})
    if val Some(m) = opt:
        m["k"] = 91
    val d_unwrap = opt.unwrap()
    d_unwrap["k"] = 77
    match opt:
        case Some(m): m["k"]
        case nil: 0

fn dict_tuple_extract() -> i64:
    val t = ({"k": 11}, 1)
    val (m, _) = t
    m["k"] = 91
    val n = t.0
    n["k"] = 88
    t.0["k"]

fn dict_result_extract() -> i64:
    val res: Result<Dict<text, i64>, text> = Ok({"k": 11})
    match res:
        case Ok(m): m["k"] = 91
        case Err(_): pass
    val u = res.unwrap()
    u["k"] = 77
    res.unwrap()["k"]

fn dict_field_assign() -> i64:
    var d = {"k": 11}
    var box = DictBox(entries: {"k": 0})
    box.entries = d
    d["k"] = 91
    var d_src = {"k": 11}
    var box_dest = DictBox(entries: {"k": 0})
    box_dest.entries = d_src
    box_dest.entries["k"] = 88
    var box2 = DictBox(entries: {"k": 0})
    box2.entries = box.entries
    box2.entries["k"] = 55
    if d_src["k"] != 11:
        return 0
    box.entries["k"]

fn res_struct_field_copy() -> i64:
    val r: Result<Dict<text, i64>, text> = Ok({"k": 11})
    var a = ResBox(r: r)
    var b = a
    match b.r:
        case Ok(m): m["k"] = 91
        case Err(_): pass
    match a.r:
        case Ok(m): m["k"]
        case Err(_): 0

fn main() -> i64:
    dict_option_extract() * 100000000 + dict_tuple_extract() * 1000000 + dict_result_extract() * 10000 + dict_field_assign() * 100 + res_struct_field_copy()
"#);
    assert_eq!(answer, 1111111111);
}

#[test]
fn recursive_struct_enum_container_copy_isolates_non_cyclic_leaf() {
    let answer = run(r#"
struct ExprNode:
    kind: ExprKind
    tags: [i64]

enum ExprKind:
    Leaf([i64])
    Unary(ExprNode)
    Pair(ExprNode, [i64])

fn main() -> i64:
    var a = ExprNode(kind: ExprKind.Leaf([1, 2]), tags: [10, 20])
    var b = a
    match b.kind:
        case ExprKind.Leaf(xs): xs[0] = 99
        case ExprKind.Unary(_): pass
        case ExprKind.Pair(_, ys): ys[0] = 99
    b.tags[0] = 88
    val leaf_val = match a.kind:
        case ExprKind.Leaf(xs): xs[0]
        case _: -1
    leaf_val * 100 + a.tags[0]
"#);
    assert_eq!(answer, 110);
}

#[test]
fn push_unmutated_struct_index_preserves_dict_identity_and_mutated_isolates() {
    let answer = run(r#"
struct Key:
    id: i64

fn reorder(keys: [Key]) -> [Key]:
    var out: [Key] = []
    var i = keys.len() - 1
    while i >= 0:
        out.push(keys[i])
        i = i - 1
    out

fn mutated_src() -> i64:
    var keys = [Key(id: 1), Key(id: 2)]
    var out: [Key] = []
    out.push(keys[0])
    keys[0].id = 9
    out[0].id

fn main() -> i64:
    var d: Dict<Key, i64> = {}
    d[Key(id: 1)] = 10
    d[Key(id: 2)] = 20
    val reordered = reorder(d.keys())
    var sum = 0
    var i = 0
    while i < reordered.len():
        sum = sum + (d[reordered[i]] ?? 0)
        i = i + 1
    sum * 10 + mutated_src()
"#);
    assert_eq!(answer, 301);
}

#[test]
fn alloc_merge_slot_in_parameterized_for_loop_does_not_clobber_loop_index() {
    let answer = run(r#"
struct Key:
    id: i64

enum PayloadKind:
    Empty
    List([i64])

struct FnRec:
    name: text
    kind: PayloadKind

struct Mod:
    funcs: Dict<Key, FnRec>

fn collect_count(m: Mod) -> i64:
    var names: [text] = []
    var funcs: [FnRec] = []
    for sym in m.funcs.keys():
        val f = m.funcs[sym]
        names = names.push(f.name)
        funcs = funcs.push(f)
    funcs.len()

fn main() -> i64:
    var d: Dict<Key, FnRec> = {}
    d[Key(id: 1)] = FnRec(name: "f1", kind: PayloadKind.List([1]))
    d[Key(id: 2)] = FnRec(name: "f2", kind: PayloadKind.List([2]))
    d[Key(id: 3)] = FnRec(name: "f3", kind: PayloadKind.List([3]))
    d[Key(id: 4)] = FnRec(name: "f4", kind: PayloadKind.List([4]))
    d[Key(id: 5)] = FnRec(name: "f5", kind: PayloadKind.List([5]))
    collect_count(Mod(funcs: d))
"#);
    assert_eq!(answer, 5);
}
