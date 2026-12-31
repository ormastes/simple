//! JIT: the "take" idiom on an array field,
//!
//! ```text
//! var surface = self.buf
//! self.buf = []
//! surface.write_span(...)
//! self.buf = surface
//! ```
//!
//! must move the buffer out and back, not copy it twice. The `Let` from a
//! place emitted `rt_array_copy` and the store back emitted a second one, and
//! the JIT never frees either, so each call leaked two whole buffers. The
//! engine2d software backend uses this idiom once per span; at device scale 4
//! (3600x3040 surface) every web catalog page was OOM-killed at 8 GB.
//! Bug: doc/08_tracking/bug/jit_take_field_array_idiom_copies_and_leaks_surface_2026-11-23.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::rt_heap_aux_live_bytes;

/// Returns (main's result, live aux bytes retained, rt_array_copy sites in `fn_name`).
fn run(src: &str, fn_name: &str) -> (i64, i64, usize) {
    let ast = Parser::new(src).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let copies = mir_module
        .functions
        .iter()
        .find(|f| f.name.ends_with(fn_name))
        .map(|f| format!("{:?}", f.blocks).matches("\"rt_array_copy\"").count())
        .expect("function must exist in MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    let before = rt_heap_aux_live_bytes();
    let v = unsafe { jit.call_i64_void("main").expect("main must execute") };
    (v, rt_heap_aux_live_bytes() - before, copies)
}

const BACK: &str = "class Back:
    buf: [i64]

    me put(src: [i64], off: i64):
        var surface = self.buf
        self.buf = []
        surface.write_span(src, off, 0, src.len())
        self.buf = surface

";

#[test]
fn take_idiom_moves_without_copy_and_is_flat() {
    let src = format!(
        "{BACK}fn main() -> i64:
    var b = Back(buf: [0; 4096])
    val src: [i64] = [7, 8, 9]
    var i = 0
    while i < 2000:
        b.put(src, i)
        i = i + 1
    b.buf[0] * 1000 + b.buf[1999 + 2] * 10 + b.buf.len() - 4096
"
    );
    let (v, live, copies) = run(&src, ".put");
    assert_eq!(v, 7 * 1000 + 9 * 10);
    assert_eq!(copies, 0, "take idiom must not copy the field buffer");
    // 2000 calls x 2 copies x 4096 slots x 8 B would retain ~131 MB.
    assert!(live < 4 * 1024 * 1024, "take idiom leaked buffers: live={live}");
}

#[test]
fn take_idiom_result_matches_direct_write() {
    let src = format!(
        "{BACK}fn main() -> i64:
    var b = Back(buf: [1, 2, 3, 4, 5])
    b.put([40, 50], 3)
    b.put([9], 0)
    var s = 0
    for x in b.buf:
        s = s * 100 + x
    s
"
    );
    // 9 2 3 40 50
    assert_eq!(run(&src, ".put").0, 902034050);
}

#[test]
fn let_from_field_without_take_still_copies() {
    // No `self.buf = []` right after the `Let`: the field still holds the
    // buffer, so the local must get a private copy (value semantics).
    let src = "class Back:
    buf: [i64]

    me peek() -> i64:
        var c = self.buf
        c[0] = 99
        self.buf[0]

fn main() -> i64:
    var b = Back(buf: [5, 6])
    b.peek()
";
    let (v, _, copies) = run(src, ".peek");
    assert_eq!(v, 5);
    assert!(copies >= 1, "a non-take Let from a field must keep its copy");
}

#[test]
fn conditional_assign_take_store_back_does_not_copy() {
    // `SoftwareBackend.draw_image_blend` shape: the take is an `Assign`
    // inside an `if`, the store back is guarded by the same flag.
    let src = "class Back:
    buf: [i64]

    me blit(src: [i64], masked: bool):
        var b: [i64] = []
        if not masked:
            b = self.buf
            self.buf = []
        var i = 0
        while i < src.len():
            if not masked:
                b[i] = src[i] + b[i]
            i = i + 1
        if not masked:
            self.buf = b

fn main() -> i64:
    var bk = Back(buf: [0; 4096])
    val src: [i64] = [1, 2, 3]
    var n = 0
    while n < 2000:
        bk.blit(src, false)
        n = n + 1
    bk.blit(src, true)
    bk.buf[0] * 10000 + bk.buf[2] + bk.buf.len() - 4096
";
    let (v, live, copies) = run(src, ".blit");
    assert_eq!(v, 2000 * 10000 + 6000);
    assert_eq!(copies, 0, "conditional take must hand the buffer back without a copy");
    assert!(live < 4 * 1024 * 1024, "conditional take leaked buffers: live={live}");
}

#[test]
fn take_that_escapes_before_store_back_keeps_copy() {
    // `x` is shared with another field before the store back: the store must
    // keep its private copy, or both fields would hold one buffer.
    let src = "class Two:
    a: [i64]
    b: [i64]

    me swap_in():
        var x = self.a
        self.a = []
        self.b = x
        x[0] = 7
        self.a = x

fn main() -> i64:
    var t = Two(a: [1, 2], b: [])
    t.swap_in()
    t.a[0] * 10 + t.b[0]
";
    let (v, _, copies) = run(src, ".swap_in");
    assert_eq!(v, 7 * 10 + 1);
    assert!(copies >= 1, "an escaping take must keep the store-back copy");
}

#[test]
fn take_reassigned_from_parameter_keeps_store_copy() {
    // `x` later holds the caller's array: storing it must copy, or the field
    // and the caller's local would share one buffer.
    let src = "class Back:
    buf: [i64]

    me swap(other: [i64]):
        var x = self.buf
        self.buf = []
        x = other
        self.buf = x

fn main() -> i64:
    var b = Back(buf: [1])
    var o: [i64] = [5, 6]
    b.swap(o)
    b.buf[0] = 9
    o[0] * 10 + b.buf[0]
";
    let (v, _, copies) = run(src, ".swap");
    assert_eq!(v, 5 * 10 + 9);
    assert!(copies >= 1, "a take later re-bound to a parameter must keep the store copy");
}

#[test]
fn take_store_back_inside_loop_keeps_copy() {
    let src = "class Back:
    buf: [i64]
    keep: [i64]

    me twice():
        var x = self.buf
        self.buf = []
        var i = 0
        while i < 2:
            x[0] = x[0] + 1
            self.keep = x
            i = i + 1

fn main() -> i64:
    var b = Back(buf: [0], keep: [])
    b.twice()
    b.keep[0]
";
    let (v, _, copies) = run(src, ".twice");
    assert_eq!(v, 2);
    assert!(copies >= 1, "a store back inside a loop must keep its copy");
}

#[test]
fn conditional_assign_without_empty_overwrite_keeps_copy() {
    // Without `self.buf = []` right after `b = self.buf`, `self.buf` still
    // holds the buffer so mutating `b` must not mutate `self.buf`.
    let src = "class Back:
    buf: [i64]

    me peek(masked: bool) -> i64:
        var b: [i64] = []
        if not masked:
            b = self.buf
            b[0] = 99
        self.buf[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.peek(false)
";
    let (v, _, copies) = run(src, ".peek");
    assert_eq!(v, 5, "mutating b without clearing self.buf must not corrupt self.buf");
    assert!(copies >= 1, "non-take conditional assign from field must keep its copy");
}

#[test]
fn conditional_assign_with_different_field_overwrite_keeps_copy() {
    // Clearing a DIFFERENT field (`self.other = []`) does not detach `self.buf`,
    // so `b = self.buf` must keep its copy.
    let src = "class TwoBuf:
    buf: [i64]
    other: [i64]

    me peek(masked: bool) -> i64:
        var b: [i64] = []
        if not masked:
            b = self.buf
            self.other = []
            b[0] = 99
        self.buf[0]

fn main() -> i64:
    var bk = TwoBuf(buf: [5, 6], other: [1])
    bk.peek(false)
";
    let (v, _, copies) = run(src, ".peek");
    assert_eq!(v, 5, "clearing a different field must not alias self.buf");
    assert!(copies >= 1, "different-field overwrite must keep its copy");
}

#[test]
fn conditional_assign_with_non_empty_overwrite_keeps_copy() {
    // Overwriting `self.buf = [self.buf[0]]` reads `self.buf` and is not an
    // empty-literal field take, so `b = self.buf` must keep its copy.
    let src = "class Back:
    buf: [i64]

    me peek(masked: bool) -> i64:
        var b: [i64] = []
        if not masked:
            b = self.buf
            self.buf = [self.buf[0]]
            b[0] = 99
        self.buf[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.peek(false)
";
    let (v, _, copies) = run(src, ".peek");
    assert_eq!(v, 5, "non-empty overwrite reading self.buf must preserve value semantics");
    assert!(copies >= 1, "non-empty overwrite must keep its copy");
}

#[test]
fn compound_call_with_self_and_field_then_empty_keeps_copy() {
    // `make(self.buf, self)` reads `self.buf` again via `bk.buf` BEFORE
    // `self.buf = []` executes; must copy so `p.a` and `p.b` stay isolated.
    let src = "struct Pair:
    a: [i64]
    b: [i64]

fn make(xs: [i64], bk: Back) -> Pair:
    Pair(a: xs, b: bk.buf)

class Back:
    buf: [i64]

    me take_pair() -> i64:
        var p = make(self.buf, self)
        self.buf = []
        p.a[0] = 99
        p.b[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.take_pair()
";
    let (v, _, copies) = run(src, ".take_pair");
    assert_eq!(v, 5, "compound call reading self.buf via self must not alias p.a and p.b");
    assert!(copies >= 1, "compound call before self.buf = [] must keep its copy");
}

#[test]
fn compound_struct_lit_with_mutating_sibling_then_empty_keeps_copy() {
    // Sibling `self.touch()` mutates `self.buf[0]` before `self.buf = []` runs;
    // `arr: self.buf` must keep its copy so `w.arr[0]` stays 5.
    let src = "struct Wrap:
    arr: [i64]
    tag: i64

class Back:
    buf: [i64]

    me touch() -> i64:
        self.buf[0] = 99
        1

    me bug() -> i64:
        var w = Wrap(arr: self.buf, tag: self.touch())
        self.buf = []
        w.arr[1] = 77
        w.arr[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.bug()
";
    let (v, _, copies) = run(src, ".bug");
    assert_eq!(v, 5, "sibling self.touch() must not corrupt w.arr[0]");
    assert!(copies >= 1, "compound struct literal before self.buf = [] must keep its copy");
}

#[test]
fn class_alias_earlier_read_before_conditional_take_keeps_copy() {
    // `other` aliases `self` (same class type `Back`): `a = other.buf` holds
    // the buffer read-only, so `b = self.buf; self.buf = []` must keep its copy
    // or mutating `b[0]` would corrupt `a[0]`.
    let src = "class Back:
    buf: [i64]

    me alias_take(other: Back, flag: bool) -> i64:
        var a: [i64] = []
        a = other.buf
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        a[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.alias_take(bk, true)
";
    let (v, _, copies) = run(src, ".alias_take");
    assert_eq!(v, 5, "class alias other.buf must stay isolated from conditional take of self.buf");
    assert!(copies >= 1, "conditional take with a class-typed sibling param must keep its copy");
}

#[test]
fn id_call_alias_before_conditional_take_keeps_copy() {
    // `id_back(self).buf` creates a class alias via a call result; `b = self.buf`
    // must keep its copy so `b[0] = 99` does not corrupt `a[0]`.
    let src = "fn id_back(bk: Back) -> Back:
    bk

class Back:
    buf: [i64]

    me call_alias_take(flag: bool) -> i64:
        var a: [i64] = []
        a = id_back(self).buf
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        a[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.call_alias_take(true)
";
    let (v, _, copies) = run(src, ".call_alias_take");
    assert_eq!(v, 5, "call-returned class alias must stay isolated from conditional take of self.buf");
    assert!(copies >= 1, "conditional take when self escapes to a call must keep its copy");
}

#[test]
fn global_array_store_before_conditional_take_keeps_copy() {
    // Module-global array store (`G = self.buf`) retains `self.buf` raw without
    // registering a local holder in `self.stores[r]`; conditional take must keep
    // its copy so `b[0] = 99` does not corrupt `G[0]`.
    let src = "var G: [i64] = []

class Back:
    buf: [i64]

    me leak_global(flag: bool) -> i64:
        G = self.buf
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        G[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.leak_global(true)
";
    let (v, _, copies) = run(src, ".leak_global");
    assert_eq!(v, 5, "global array store before conditional take must stay isolated");
    assert!(copies >= 1, "conditional take after G = self.buf must keep its copy");
}

#[test]
fn method_call_retaining_field_before_conditional_take_keeps_copy() {
    // A user method call (`f.wrap(self.buf)`) before the conditional take can
    // store `self.buf` raw; conditional take must keep its copy.
    let src = "struct Boxed:
    arr: [i64]

class Factory:
    tag: i64

    fn wrap(xs: [i64]) -> Boxed:
        Boxed(arr: xs)

class Back:
    buf: [i64]

    me method_retain_take(f: Factory, flag: bool) -> i64:
        val bx = f.wrap(self.buf)
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        bx.arr[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    val f = Factory(tag: 1)
    bk.method_retain_take(f, true)
";
    let (v, _, copies) = run(src, ".method_retain_take");
    assert_eq!(v, 5, "user method retaining self.buf before conditional take must stay isolated");
    assert!(copies >= 1, "conditional take after f.wrap(self.buf) must keep its copy");
}

#[test]
fn caller_closure_alias_before_conditional_take_keeps_copy() {
    // A caller-supplied closure (`\: bk.buf`) captures `bk` by reference and
    // returns `bk.buf` raw; `self` is NOT unaliased and conditional take must copy.
    let src = "class Back:
    buf: [i64]

    me closure_alias_take(get_buf: fn() -> [i64], flag: bool) -> i64:
        var a: [i64] = []
        a = get_buf()
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        a[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.closure_alias_take(\\: bk.buf, true)
";
    let (v, _, copies) = run(src, ".closure_alias_take");
    assert_eq!(v, 5, "caller closure capturing bk must stay isolated from conditional take");
    assert!(copies >= 1, "conditional take with a closure parameter must keep its copy");
}

#[test]
fn indirect_call_retaining_field_before_conditional_take_keeps_copy() {
    // An indirect closure call (`cb(self.buf)`) before the conditional take can
    // retain `self.buf`; conditional take must keep its copy.
    let src = "struct Boxed:
    arr: [i64]

class Back:
    buf: [i64]

    me indirect_retain_take(cb: fn([i64]) -> Boxed, flag: bool) -> i64:
        val bx = cb(self.buf)
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        bx.arr[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.indirect_retain_take(\\xs: Boxed(arr: xs), true)
";
    let (v, _, copies) = run(src, ".indirect_retain_take");
    assert_eq!(v, 5, "indirect call retaining self.buf must stay isolated");
    assert!(copies >= 1, "conditional take after cb(self.buf) must keep its copy");
}

#[test]
fn trait_typed_alias_before_conditional_take_keeps_copy() {
    // A trait-typed parameter (`other: HasBuf`) can alias `self`; `type_may_alias_class`
    // and prefix call rejection must keep the copy on `b = self.buf`.
    let src = "trait HasBuf:
    fn get_buf() -> [i64]

class Back:
    buf: [i64]

    me trait_alias_take(other: HasBuf, flag: bool) -> i64:
        var a: [i64] = []
        a = other.get_buf()
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        a[0]

impl HasBuf for Back:
    fn get_buf() -> [i64]:
        self.buf

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.trait_alias_take(bk, true)
";
    let (v, _, copies) = run(src, ".trait_alias_take");
    assert_eq!(v, 5, "trait-typed alias must stay isolated from conditional take of self.buf");
    assert!(copies >= 1, "conditional take with a trait-typed alias must keep its copy");
}

#[test]
fn cast_store_to_field_before_conditional_take_keeps_copy() {
    // Overwriting `self.buf = c as [i64]` in the prefix can store a non-copied
    // array handle into `self.buf`; conditional take must keep its copy so
    // mutating `b[0] = 99` does not corrupt `c[0]`.
    let src = "class Back:
    buf: [i64]

    me cast_store_take(c: [i64], flag: bool) -> i64:
        self.buf = c as [i64]
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        c[0]

fn main() -> i64:
    var bk = Back(buf: [1, 2])
    val c: [i64] = [5, 6]
    bk.cast_store_take(c, true)
";
    let (v, _, copies) = run(src, ".cast_store_take");
    assert_eq!(v, 5, "cast store to self.buf before conditional take must not corrupt c[0]");
    assert!(copies >= 1, "conditional take after overwriting self.buf in prefix must keep its copy");
}

#[test]
fn contract_old_capture_before_conditional_take_keeps_copy() {
    // Entry contract `old(self.buf)` captures `self.buf`'s raw array pointer at
    // function entry (`ContractOldCapture`); conditional take must keep its copy
    // so `b[0] = 99` does not mutate `old(self.buf)[0]` and violate postcondition.
    let src = "class Back:
    buf: [i64]

    pub me old_take(flag: bool) -> i64:
        out(ret):
            old(self.buf)[0] == 5
        var b: [i64] = []
        if flag:
            b = self.buf
            self.buf = []
            b[0] = 99
        return b[0]

fn main() -> i64:
    var bk = Back(buf: [5, 6])
    bk.old_take(true)
";
    let (v, _, copies) = run(src, ".old_take");
    assert_eq!(v, 99, "old(self.buf) postcondition must pass when b[0] is mutated");
    assert!(copies >= 1, "conditional take in function with contract must keep its copy");
}
