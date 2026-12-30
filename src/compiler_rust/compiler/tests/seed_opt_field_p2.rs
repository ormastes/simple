//! Regression and audit tests for W2-SEED-JIT-OPT-FIELD-P2:
//! 1. seed_jit_insert_into_field_array_lost_2026-12-23
//! 2. seed_jit_optional_class_method_after_none_check_garbage_2026-12-23
//! 3. seed_optional_struct_local_method_write_lost_2026-12-23

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn try_run_jit(source: &str) -> Result<i64, String> {
    let ast = Parser::new(source).parse().map_err(|e| format!("parse: {e}"))?;
    let hir_module = hir::Lowerer::with_lenient_mode()
        .lower_module(&ast)
        .map_err(|e| format!("hir: {e}"))?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("mir: {e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("jit_new: {e}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("compile: {e}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("exec: {e}")) }
}

fn try_run_interp(source: &str) -> Result<i32, String> {
    let ast = Parser::new(source).parse().map_err(|e| format!("parse: {e}"))?;
    simple_compiler::interpreter::evaluate_module(&ast.items).map_err(|e| format!("interp: {e}"))
}

fn assert_both_ok(source: &str, expected: i64, label: &str) {
    let interp = try_run_interp(source).unwrap_or_else(|e| panic!("{label}: interp failed: {e}"));
    let jit = try_run_jit(source).unwrap_or_else(|e| panic!("{label}: JIT failed: {e}"));
    assert_eq!(interp as i64, expected, "{label}: interp mismatch");
    assert_eq!(jit, expected, "{label}: JIT mismatch");
}

// ============================================================================
// Bug 1: seed_jit_insert_into_field_array_lost_2026-12-23
// ============================================================================

#[test]
fn b1_field_and_element_array_insert_both_engines() {
    let src = r#"
struct Buf:
    data: [i64]

class Owner:
    names: [text]
    me add(n: text):
        self.names.insert(0, n)

fn main() -> i64:
    var b = Buf(data: [1])
    b.data.push(2)
    b.data.insert(0, 3)
    if b.data.len() != 3: return 1
    if b.data[0] != 3 or b.data[1] != 1 or b.data[2] != 2: return 2
    val o = Owner(names: ["b", "c"])
    o.add("a")
    if o.names.len() != 3: return 3
    if o.names[0] != "a" or o.names[1] != "b" or o.names[2] != "c": return 4
    var rows: [[i64]] = [[1], [2]]
    rows[1].insert(0, 9)
    if rows[1].len() != 2 or rows[1][0] != 9 or rows[1][1] != 2: return 5
    if rows[0].len() != 1 or rows[0][0] != 1: return 6
    var xs = [1, 3]
    val changed = xs.insert(1, 2)
    xs.push(4)
    if changed.len() != 3 or xs.len() != 4: return 7
    0
"#;
    assert_both_ok(src, 0, "b1_field_and_element_array_insert");
}

// ============================================================================
// Bug 2: seed_jit_optional_class_method_after_none_check_garbage_2026-12-23
// ============================================================================

#[test]
fn b2_optional_class_local_and_field_method_after_none_check_both_engines() {
    let src = r#"
class Counter:
    n: i64
    fn value() -> i64:
        self.n
    me bump():
        self.n = self.n + 1

class Holder:
    c: Counter?

fn find(k: i64) -> Counter?:
    if k > 0:
        return Some(Counter(n: k))
    None

fn after_return(k: i64) -> i64:
    val c = find(k)
    if c == None:
        return -1
    c.value()

fn main() -> i64:
    val c = find(4)
    if c != None:
        c.bump()
        if c.value() != 5: return 1
    if None != c:
        if c.value() != 5: return 2
    if c == None:
        return 3
    else:
        if c.value() != 5: return 4
    if after_return(7) != 7 or after_return(0) != -1: return 5
    var d: Counter? = Some(Counter(n: 7))
    if d.?:
        d.bump()
        if d.value() != 8: return 6
    var h = Holder(c: find(10))
    if h.c != None:
        h.c.bump()
        if h.c.value() != 11: return 7
    0
"#;
    assert_both_ok(src, 0, "b2_optional_class_method_after_none");
}

// ============================================================================
// Bug 3: seed_optional_struct_local_method_write_lost_2026-12-23
// ============================================================================

#[test]
fn b3_optional_struct_local_me_method_write_lanes_both_engines() {
    let src = r#"
struct Point:
    x: i64
    me shift():
        self.x = self.x + 1

fn bare(n: i64) -> Point?:
    Point(x: n)

fn some(n: i64) -> Point?:
    Some(Point(x: n))

fn branch(n: i64) -> Point?:
    if n > 0: Point(x: n) else: None

fn main() -> i64:
    var a = bare(1)
    if a != None: a.shift()
    if a.x != 2: return 1
    var b = some(1)
    if b != None: b.shift()
    if b.x != 2: return 2
    var c = branch(1)
    if c != None: c.shift()
    if c.x != 2: return 3
    var d: Point? = Some(Point(x: 1))
    if d != None: d.shift()
    if d.x != 2: return 4
    0
"#;
    assert_both_ok(src, 0, "b3_optional_struct_local_write_lanes");
}

#[test]
fn b3_optional_struct_places_expr_loop_nested_and_global_both_engines() {
    let src = r#"
struct Point:
    x: i64
    fn get() -> i64:
        self.x
    me shift():
        self.x = self.x + 1
    me add_and_get(delta: i64) -> i64:
        self.x = self.x + delta
        self.x

struct Holder:
    p: Point?

class Owner:
    p: Point?
    me bump() -> i64:
        if self.p != None:
            self.p.shift()
            return self.p.get()
        -1

var g: Point? = Some(Point(x: 40))

fn make_some(n: i64) -> Point?:
    Some(Point(x: n))

fn main() -> i64:
    # Expression-position return value + write-back + nested optional arg call
    var a = make_some(10)
    var b = make_some(3)
    if a != None and b != None:
        val sum = a.add_and_get(b.add_and_get(2))
        if sum != 15: return 1
    if a.x != 15: return 2
    if b.x != 5: return 3

    # Struct field holding Some(Point)
    var h = Holder(p: Some(Point(x: 20)))
    if h.p != None:
        h.p.shift()
        if h.p.get() != 21: return 4
    if h.p.x != 21: return 5

    # Class field holding Some(Point)
    var o = Owner(p: Some(Point(x: 30)))
    if o.bump() != 31: return 6
    if o.bump() != 32: return 7
    if Owner(p: None).bump() != -1: return 8

    # Array element holding Some(Point)
    var many: [Point?] = [Some(Point(x: 50)), None]
    if many[0] != None:
        many[0].shift()
        if many[0].get() != 51: return 9
    if many[1] != None: return 10

    # Loop mutations on optional struct local
    var p = make_some(1)
    var i = 0
    while i < 3:
        if p != None:
            p.shift()
        i = i + 1
    if p.get() != 4: return 11

    # Module global optional struct
    if g != None:
        g.shift()
    if g.x != 41: return 12

    # Option presence methods stay intact after mutation
    if not p.is_some(): return 13
    if p.is_none(): return 14
    0
"#;
    assert_both_ok(src, 0, "b3_optional_struct_places_expr_loop_nested_and_global");
}
