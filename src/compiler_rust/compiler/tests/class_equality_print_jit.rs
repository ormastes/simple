//! Regression: jit_class_equality_false_and_invalid_heap_print_2026-11-06 and
//! Decision 38 (seed_class_equality_by_content_in_the_interpreter_2026-12-25):
//! Under the Cranelift JIT, value `struct`s compare field-by-field (including
//! runtime-built text fields and narrow fields), reference `class` instances
//! compare by identity (pointer equality), and rendering either produces its
//! fields rather than `<invalid-heap:0x..>`. Both engines must agree.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn equal_struct_values_compare_equal_and_classes_compare_by_identity() {
    let source = r#"
struct P:
    x: i64

class C:
    x: i64

class CustomEq:
    x: i64
    fn __eq__(other: CustomEq) -> bool:
        self.x == other.x

class InferredEq:
    x: i64
    fn __eq__(other: InferredEq):
        self.x == other.x

fn main() -> i64:
    val a = P(x: 1)
    val b = P(x: 1)
    if not (a == b): return 1
    if a != b: return 2
    val c1 = C(x: 1)
    val c2 = C(x: 1)
    if not (c1 == c1): return 3
    if c1 != c1: return 4
    if c1 == c2: return 5
    if not (c1 != c2): return 6
    val ce1 = CustomEq(x: 7)
    val ce2 = CustomEq(x: 7)
    val ce3 = CustomEq(x: 8)
    if not (ce1 == ce2): return 7
    if ce1 != ce2: return 8
    if ce1 == ce3: return 9
    if not (ce1 != ce3): return 10
    val ie1 = InferredEq(x: 5)
    val ie2 = InferredEq(x: 5)
    val ie3 = InferredEq(x: 6)
    if not (ie1 == ie2): return 11
    if ie1 != ie2: return 12
    if ie1 == ie3: return 13
    if not (ie1 != ie3): return 14
    return 42
"#;
    assert_eq!(run(source), 42, "value structs compare by content; classes compare by identity under JIT");
}

#[test]
fn unequal_struct_values_compare_unequal() {
    let source = r#"
struct P:
    x: i64
    y: text

fn main() -> i64:
    val a = P(x: 1, y: "a")
    val b = P(x: 2, y: "a")
    val c = P(x: 1, y: "b")
    if a == b: return 1
    if a == c: return 2
    if not (a != b): return 3
    if not (a == a): return 4
    return 42
"#;
    assert_eq!(run(source), 42);
}

#[test]
fn class_object_renders_fields_not_invalid_heap() {
    let source = r#"
class P:
    x: i64

fn main() -> i64:
    val a = P(x: 1)
    val s = "{a}"
    if s.contains("invalid-heap"): return 1
    if s != "P(x: 1)": return 2
    return 42
"#;
    assert_eq!(run(source), 42, "class object must render as P(x: 1) under JIT");
}

#[test]
fn print_class_object_and_text_field_render_without_crash() {
    let source = r#"
class P:
    x: i64
    y: text

fn main() -> i64:
    val a = P(x: 1, y: "s")
    print(a)
    val s = "{a}"
    if s != "P(x: 1, y: s)": return 1
    return 42
"#;
    assert_eq!(run(source), 42);
}

/// Text fields built at RUNTIME from distinct allocations (not interned
/// literals) must compare by content, never by pointer.
#[test]
fn runtime_built_text_fields_compare_by_content() {
    let source = r#"
struct P:
    x: i64
    y: text

fn main() -> i64:
    val p = "a"
    val q = "b"
    val a = P(x: 1, y: p + q)
    val b = P(x: 1, y: "ab")
    val c = P(x: 1, y: "a" + "b")
    val d = P(x: 1, y: p + "c")
    if not (a == b): return 1
    if a != b: return 2
    if not (a == c): return 3
    if a == d: return 4
    if not (a != d): return 5
    return 42
"#;
    assert_eq!(run(source), 42, "runtime-built equal text fields must compare equal, differing must not");
}

/// Pins the 8-byte-slot-per-field layout assumption for narrow fields.
#[test]
fn mixed_narrow_field_struct_equality_and_print() {
    let source = r#"
struct N:
    a: u8
    b: i64
    c: bool

fn main() -> i64:
    val x = N(a: 200, b: 123456789012, c: true)
    val y = N(a: 200, b: 123456789012, c: true)
    val z = N(a: 200, b: 123456789012, c: false)
    val w = N(a: 7, b: 123456789012, c: true)
    if not (x == y): return 1
    if x != y: return 2
    if x == z: return 3
    if x == w: return 4
    if not (x != w): return 5
    val s = "{x}"
    if s != "N(a: 200, b: 123456789012, c: true)": return 6
    return 42
"#;
    assert_eq!(run(source), 42, "narrow fields must keep 8-byte slots under field-wise eq/print");
}

/// Regression: jit_class_with_enum_or_optional_field_prints_invalid_heap_2026-12-25.
/// Classes containing enum, optional, nested class, float, or char fields fall
/// through MIR's inline scalar formatter to runtime `rt_value_to_string`; they
/// must still format their fields (never `<invalid-heap:...>`) while preserving
/// reference-identity equality (Decision 38).
#[test]
fn class_with_enum_and_optional_fields_renders_fields_and_keeps_identity_eq() {
    let source = r#"
class OptInner:
    n: i64

class OptHolder:
    n: i64
    source: OptInner?

enum IoKind:
    NotFound
    TimedOut

class EnumHolder:
    kind: IoKind
    s: text

class IoLikeError:
    kind: IoKind
    message: text
    source: OptInner?

class EmptyBox:
    pass

fn main() -> i64:
    val inner = OptInner(n: 1)
    val s_plain = "{inner}"
    if s_plain != "OptInner(n: 1)": return 1

    val d_none = OptHolder(n: 1, source: None)
    val s_none = "{d_none}"
    if s_none.contains("invalid-heap"): return 2
    if s_none != "OptHolder(n: 1, source: Option::None)": return 3

    val d_some = OptHolder(n: 1, source: Some(OptInner(n: 2)))
    val s_some = "{d_some}"
    if s_some.contains("invalid-heap"): return 4
    if s_some != "OptHolder(n: 1, source: Option::Some(OptInner(n: 2)))": return 5

    val h1 = EnumHolder(kind: IoKind.NotFound, s: "x")
    val s_h1 = "{h1}"
    if s_h1.contains("invalid-heap"): return 6
    if s_h1 != "EnumHolder(kind: IoKind::NotFound, s: x)": return 7

    val h2 = EnumHolder(kind: IoKind.TimedOut, s: "")
    val s_h2 = "{h2}"
    if s_h2 != "EnumHolder(kind: IoKind::TimedOut, s: )": return 8

    val io_err = IoLikeError(kind: IoKind.NotFound, message: "missing", source: Some(OptInner(n: 9)))
    val s_io = "{io_err}"
    if s_io.contains("invalid-heap"): return 9
    if s_io != "IoLikeError(kind: IoKind::NotFound, message: missing, source: Option::Some(OptInner(n: 9)))": return 10

    # Reference identity equality must remain unchanged for classes (Decision 38),
    # both statically and when erased to `any`.
    val d_none_2 = OptHolder(n: 1, source: None)
    if d_none == d_none_2: return 11
    if not (d_none == d_none): return 12
    val a1: any = d_none
    val a2: any = d_none_2
    val a1_same: any = d_none
    if a1 == a2: return 13
    if not (a1 == a1_same): return 14
    val s_any = "{a1}"
    if s_any != "OptHolder(n: 1, source: Option::None)": return 15

    # Classes nested inside collections must also render fields via runtime display.
    val arr = [OptInner(n: 7), OptInner(n: 8)]
    val s_arr = "{arr}"
    if s_arr.contains("invalid-heap"): return 16
    if s_arr != "[OptInner(n: 7), OptInner(n: 8)]": return 17

    val eb = EmptyBox()
    val s_eb = "{eb}"
    if s_eb != "EmptyBox()": return 18

    return 42
"#;
    assert_eq!(
        run(source),
        42,
        "class with enum/optional fields must render fields under JIT while preserving identity equality"
    );
}

/// Cyclic class references (through `Option<Self>`) must terminate cleanly with
/// `CycleNode(...)` instead of overflowing the stack during string formatting.
#[test]
fn cyclic_class_optional_reference_renders_without_stack_overflow() {
    let source = r#"
class CycleNode:
    id: i64
    next: CycleNode?

fn main() -> i64:
    var n = CycleNode(id: 5, next: None)
    n.next = Some(n)
    val s = "{n}"
    if s.contains("invalid-heap"): return 1
    if s != "CycleNode(id: 5, next: Option::Some(CycleNode(...)))": return 2
    return 42
"#;
    assert_eq!(
        run(source),
        42,
        "cyclic class reference via Option<Self> must break cycles cleanly"
    );
}

/// Classes implementing a trait carry an 8-byte vtable pointer at offset 0;
/// display layout must apply `vtable_shift` so fields are read at the right offset.
#[test]
fn trait_impl_class_with_optional_field_respects_vtable_shift() {
    let source = r#"
trait NamedTag:
    fn tag() -> i64

class VtableBox:
    code: i64
    extra: i64?

impl NamedTag for VtableBox:
    fn tag() -> i64:
        self.code

fn main() -> i64:
    val b = VtableBox(code: 17, extra: Some(33))
    val s = "{b}"
    if s.contains("invalid-heap"): return 1
    if s != "VtableBox(code: 17, extra: Option::Some(33))": return 2
    if b.tag() != 17: return 3
    return 42
"#;
    assert_eq!(
        run(source),
        42,
        "trait-implementing class with optional field must account for vtable slot"
    );
}

/// Trait implemented via a type alias populates `vtable_type_ids` under the
/// underlying `TypeId` while `MirInst::StructInit` allocates the real class
/// without a vtable slot (`vtable_data_ids` only keys the alias name).
/// Display layout must match `StructInit` (`vtable_shift = 0`) and never read
/// past the end of the allocation.
#[test]
fn trait_impl_on_type_alias_does_not_shift_real_class_display_offsets() {
    let source = r#"
trait AliasTag:
    fn tag() -> i64

class RealAliasBox:
    code: i64
    extra: i64?

type BoxAlias = RealAliasBox

impl AliasTag for BoxAlias:
    fn tag() -> i64:
        self.code

fn main() -> i64:
    val b = RealAliasBox(code: 17, extra: Some(33))
    val s = "{b}"
    if s.contains("invalid-heap"): return 1
    if s != "RealAliasBox(code: 17, extra: Option::Some(33))": return 2
    return 42
"#;
    assert_eq!(
        run(source),
        42,
        "type-alias trait impl must not shift display offsets past RealAliasBox allocation"
    );
}

/// `char` fields on classes and value structs (ASCII and multi-byte UTF-8) must
/// decode `RuntimeString`, `TAG_SPECIAL` char, or raw codepoint slots cleanly
/// for both display and `any`-erased structural equality/hashing.
#[test]
fn char_fields_and_explicit_generic_option_fields_render_and_compare_cleanly() {
    let source = r#"
class CharBox:
    ch: char
    tag: i64

struct CharStruct:
    ch: char

class GenOptInner:
    n: i64

class ExplicitGenericOpt:
    g1: Option<GenOptInner>
    g2: Option<i64>

fn main() -> i64:
    val cb = CharBox(ch: 120 as char, tag: 7)
    val s_cb = "{cb}"
    if s_cb != "CharBox(ch: x, tag: 7)": return 1

    val s1 = CharStruct(ch: 233 as char)
    val s2 = CharStruct(ch: 233 as char)
    val s3 = CharStruct(ch: 120 as char)
    if "{s1}" != "CharStruct(ch: é)": return 2
    val a1: any = s1
    val a2: any = s2
    val a3: any = s3
    if not (a1 == a2): return 3
    if a1 == a3: return 4

    val eo = ExplicitGenericOpt(g1: None, g2: None)
    val s_eo = "{eo}"
    if s_eo.contains("invalid-heap"): return 5
    if s_eo != "ExplicitGenericOpt(g1: Option::None, g2: Option::None)": return 6

    val eo_some = ExplicitGenericOpt(g1: Some(GenOptInner(n: 4)), g2: Some(9))
    if "{eo_some}" != "ExplicitGenericOpt(g1: Option::Some(GenOptInner(n: 4)), g2: Option::Some(9))": return 7

    return 42
"#;
    assert_eq!(
        run(source),
        42,
        "char fields (ASCII + multi-byte UTF-8) and explicit Option<T> fields must render and compare cleanly"
    );
}
