//! Regression tests for todo rows 939/940 (FR-INTERP-001 / FR-INTERP-002,
//! filed from .spipe/fs-opt-general/state.md:260/262 against the seed
//! interpreter).
//!
//! FR-INTERP-001 — a `me fn` that calls another `self.method()` must not lose
//! the outer method's self-field mutations: mutations made before AND after
//! the nested call survive, nesting composes to two levels, collection
//! (array/dict) mutations inside the nested call persist, and the nested call
//! keeps working from inside `if`/`while` bodies and in value position.
//!
//! FR-INTERP-002 — deeply nested field assignment
//! (`self.arr[i].field.subfield = x`) must persist; struct-of-struct patterns
//! (inode / extent-map updates in the FS driver) depend on it.
//!
//! Structs are used deliberately: they are the value-type (`Value::Object`,
//! copy-on-write) carriers the FS driver is built from, and the rows name
//! that lane. One `class` case pins the reference-carrier lane as a control.

use simple_compiler::interpreter::{clear_interpreter_state, clear_module_cache, evaluate_module};
use simple_parser::Parser;

fn eval(source: &str) -> i32 {
    clear_module_cache();
    clear_interpreter_state();
    let module = Parser::new(source).parse().expect("parse");
    evaluate_module(&module.items).expect("eval")
}

/// FR-INTERP-001, scalar fields: the outer `me fn`'s mutations BEFORE and
/// AFTER a nested `self.method()` call must both survive, alongside the
/// nested call's own mutation (1 + 10 + 100 = 111).
#[test]
fn me_nested_call_preserves_outer_scalar_mutations() {
    let source = "struct Acc:
    count: i64

    static fn new() -> Acc:
        Acc(count: 0)

    me fn bump_inner():
        self.count = self.count + 10

    me fn bump_outer():
        self.count = self.count + 1
        self.bump_inner()
        self.count = self.count + 100

fn main() -> i64:
    var a = Acc.new()
    a.bump_outer()
    if a.count != 111:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, two-level nesting: level0 -> level1 -> level2, each level
/// mutating its own field before AND after the nested call.
#[test]
fn me_nested_call_two_levels_all_mutations_survive() {
    let source = "struct Acc:
    a: i64
    b: i64
    c: i64

    static fn new() -> Acc:
        Acc(a: 0, b: 0, c: 0)

    me fn level2():
        self.c = self.c + 1

    me fn level1():
        self.b = self.b + 1
        self.level2()
        self.b = self.b + 10

    me fn level0():
        self.a = self.a + 1
        self.level1()
        self.a = self.a + 10

fn main() -> i64:
    var x = Acc.new()
    x.level0()
    if x.a != 11:
        return 1
    if x.b != 11:
        return 2
    if x.c != 1:
        return 3
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, collections: array pushes (order-sensitive) and a dict
/// insert inside the nested `me fn` must persist next to the outer method's
/// own collection mutations.
#[test]
fn me_nested_call_preserves_collection_mutations() {
    let source = "struct Bag:
    items: [i64]
    tags: Dict<text, i64>

    static fn new() -> Bag:
        Bag(items: [], tags: Dict.new())

    me fn fill_inner():
        self.items.push(2)
        self.tags[\"inner\"] = 20

    me fn fill_outer():
        self.items.push(1)
        self.fill_inner()
        self.items.push(3)
        self.tags[\"outer\"] = 30

fn main() -> i64:
    var b = Bag.new()
    b.fill_outer()
    if b.items.len() != 3:
        return 1
    if b.items[0] != 1 or b.items[1] != 2 or b.items[2] != 3:
        return 2
    if b.tags[\"inner\"] != 20 or b.tags[\"outer\"] != 30:
        return 3
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, control-flow shapes: the nested call must thread self
/// through `while` loop bodies and `if` branches inside the outer `me fn`.
#[test]
fn me_nested_call_inside_loop_and_branch() {
    let source = "struct Acc:
    count: i64

    static fn new() -> Acc:
        Acc(count: 0)

    me fn step():
        self.count = self.count + 1

    me fn fill(n: i64):
        var i: i64 = 0
        while i < n:
            self.step()
            i = i + 1
        if self.count > 0:
            self.step()

fn main() -> i64:
    var a = Acc.new()
    a.fill(5)
    if a.count != 6:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, value position: `val x = self.inner()` inside a `me fn`
/// must both bind the result and keep the receiver's mutations.
#[test]
fn me_nested_call_result_usable_in_value_position() {
    let source = "struct Acc:
    count: i64

    static fn new() -> Acc:
        Acc(count: 0)

    me fn add_inner(v: i64) -> i64:
        self.count = self.count + v
        self.count

    me fn add_outer():
        self.count = self.count + 1
        val doubled = self.add_inner(10) * 2
        self.count = self.count + doubled

fn main() -> i64:
    var a = Acc.new()
    a.add_outer()
    if a.count != 33:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-002: `self.arr[i].field.subfield = x` inside a `me fn` — the
/// inode / extent-map update shape from the FS driver.
#[test]
fn me_deep_nested_field_assignment_persists() {
    let source = "struct ExtentMeta:
    flags: i64

struct Extent:
    start: i64
    meta: ExtentMeta

struct Inode:
    extents: [Extent]

    static fn new() -> Inode:
        Inode(extents: [Extent(start: 0, meta: ExtentMeta(flags: 0))])

    me fn update():
        self.extents[0].start = 42
        self.extents[0].meta.flags = 7

fn main() -> i64:
    var node = Inode.new()
    node.update()
    if node.extents[0].start != 42:
        return 1
    if node.extents[0].meta.flags != 7:
        return 2
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-002 outside methods: the same deep write on a module-global
/// array of structs and on a `main` local, the FS driver's side-table shape.
#[test]
fn deep_nested_field_assignment_on_locals_and_globals_persists() {
    let source = "struct ExtentMeta:
    flags: i64

struct Extent:
    start: i64
    meta: ExtentMeta

var g_extents: [Extent] = []

fn main() -> i64:
    g_extents.push(Extent(start: 0, meta: ExtentMeta(flags: 0)))
    g_extents[0].meta.flags = 5
    if g_extents[0].meta.flags != 5:
        return 1
    var local_extents: [Extent] = [Extent(start: 1, meta: ExtentMeta(flags: 0))]
    local_extents[0].meta.flags = 9
    local_extents[0].start = 100
    if local_extents[0].meta.flags != 9:
        return 2
    if local_extents[0].start != 100:
        return 3
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, place receiver: a nested `me fn` call on a STRUCT-TYPED
/// FIELD (`self.sub.bump()`) must land in the outer receiver, with the outer
/// method's own mutations around it intact.
#[test]
fn me_nested_call_on_struct_field_receiver_persists() {
    let source = "struct Inner:
    n: i64

    me fn bump():
        self.n = self.n + 10

struct Outer:
    count: i64
    sub: Inner

    static fn new() -> Outer:
        Outer(count: 0, sub: Inner(n: 0))

    me fn run():
        self.count = self.count + 1
        self.sub.bump()
        self.count = self.count + 100

fn main() -> i64:
    var o = Outer.new()
    o.run()
    if o.count != 101:
        return 1
    if o.sub.n != 10:
        return 2
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, element receiver: a nested `me fn` call on an ARRAY ELEMENT
/// (`self.extents[0].bump()`) inside another `me fn` must persist — the FS
/// driver's inode-table shape.
#[test]
fn me_nested_call_on_array_element_receiver_persists() {
    let source = "struct Extent:
    start: i64

    me fn bump():
        self.start = self.start + 10

struct Inode:
    extents: [Extent]
    tag: i64

    static fn new() -> Inode:
        Inode(extents: [Extent(start: 1), Extent(start: 2)], tag: 0)

    me fn run():
        self.tag = self.tag + 1
        self.extents[0].bump()
        self.extents[1].bump()
        self.tag = self.tag + 10

fn main() -> i64:
    var node = Inode.new()
    node.run()
    if node.tag != 11:
        return 1
    if node.extents[0].start != 11:
        return 2
    if node.extents[1].start != 12:
        return 3
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-002, pure-field chain: `self.a.b.c = x` (three field hops, no
/// index) inside a `me fn`.
#[test]
fn me_triple_field_assignment_persists() {
    let source = "struct C:
    v: i64

struct B:
    c: C

struct A:
    b: B

    static fn new() -> A:
        A(b: B(c: C(v: 0)))

    me fn set():
        self.b.c.v = 77

fn main() -> i64:
    var a = A.new()
    a.set()
    if a.b.c.v != 77:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-002, dict-of-struct: `self.imap[k].meta.flags = x` inside a
/// `me fn` — the extent-map-by-key shape.
#[test]
fn me_dict_of_struct_deep_assignment_persists() {
    let source = "struct Meta:
    flags: i64

struct Extent:
    meta: Meta

struct Inode:
    imap: Dict<text, Extent>

    static fn new() -> Inode:
        Inode(imap: Dict.new())

    me fn run():
        self.imap[\"e1\"] = Extent(meta: Meta(flags: 0))
        self.imap[\"e1\"].meta.flags = 7

fn main() -> i64:
    var node = Inode.new()
    node.run()
    if node.imap[\"e1\"].meta.flags != 7:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001, tail position: the nested call as the outer method's LAST
/// statement must still thread self back.
#[test]
fn me_nested_call_in_tail_position_preserves_mutations() {
    let source = "struct Acc:
    count: i64

    static fn new() -> Acc:
        Acc(count: 0)

    me fn bump_inner():
        self.count = self.count + 10

    me fn bump_outer():
        self.count = self.count + 1
        self.bump_inner()

fn main() -> i64:
    var a = Acc.new()
    a.bump_outer()
    if a.count != 11:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// FR-INTERP-001 through a TRAIT impl: the FS driver's conformance shape
/// (`impl BlockDevice for MemBlockDevice` with `me fn` methods). A nested
/// trait-method call inside another `me fn` must thread self the same way.
#[test]
fn me_nested_call_through_trait_impl_preserves_mutations() {
    let source = "trait Bumpable:
    me fn bump()

struct Acc:
    count: i64

impl Bumpable for Acc:
    me fn bump():
        self.count = self.count + 10

impl Acc:
    static fn new() -> Acc:
        Acc(count: 0)

    me fn run():
        self.count = self.count + 1
        self.bump()
        self.count = self.count + 100

fn main() -> i64:
    var a = Acc.new()
    a.run()
    if a.count != 111:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}

/// Control case on the reference-carrier lane: `class` receivers share one
/// cell, so a nested `me fn` call cannot strand the outer mutations there.
#[test]
fn class_me_nested_call_preserves_outer_mutations() {
    let source = "class Acc:
    count: i64

    static fn new() -> Acc:
        Acc(count: 0)

    me fn bump_inner():
        self.count = self.count + 10

    me fn bump_outer():
        self.count = self.count + 1
        self.bump_inner()
        self.count = self.count + 100

fn main() -> i64:
    var a = Acc.new()
    a.bump_outer()
    if a.count != 111:
        return 1
    0
";
    assert_eq!(eval(source), 0);
}
