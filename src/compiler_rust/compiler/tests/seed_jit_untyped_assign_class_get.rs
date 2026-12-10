//! Untyped (tagged) values in `op=` and in erased-receiver method calls, run
//! on the Cranelift JIT. Each check sets one bit of the result on a mismatch;
//! 0 means every shape answered like the interpreter.
//!
//! - compiled_compound_add_assign_untyped_rhs_tagged_2026-12-09: `i += k`
//!   with an untyped `k` stored the tagged `rt_any_add` result (1 + 7 << 3);
//! - erased_receiver_class_get_routed_to_rt_get_2026-12-09: a class's own
//!   `get` through an untyped receiver answered `rt_get` (nil, read as 3);
//! - erased_receiver_trait_and_class_method_vtable_crash_2026-12-09: with a
//!   trait `get` in the unit, the class object took the vtable call.
use simple_parser::Parser;

fn jit_evaluate(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("valid source");
    let mut lowerer = simple_compiler::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir = lowerer.lower_module(&ast).expect("HIR lowering");
    let mir = simple_compiler::mir::lower_to_mir(&hir).expect("MIR lowering");
    let mut jit = simple_compiler::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    unsafe { jit.call_i64_void("main").expect("JIT execution") }
}

const COMPOUND: &str = "fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn add_assign(k) -> i64:
    var i = 1
    i += k
    i

fn sub_assign(k) -> i64:
    var i = 9
    i -= k
    i

fn mul_assign(k) -> i64:
    var i = 2
    i *= k
    i

fn div_assign(k) -> i64:
    var i = 16
    i /= k
    i

fn mod_assign(k) -> i64:
    var i = 17
    i %= k
    i

fn loop_sum(k) -> i64:
    var s = 0
    var j = 0
    while j < 3:
        s += k
        j += 1
    s

fn main() -> i64:
    var r = bit(add_assign(7) == 8, 1)
    r = r + bit(sub_assign(1) == 8, 2)
    r = r + bit(mul_assign(4) == 8, 4)
    r = r + bit(div_assign(2) == 8, 8)
    r = r + bit(mod_assign(9) == 8, 16)
    r = r + bit(loop_sum(3) == 9, 32)
    r
";

const CLASS_GET: &str = "class Bag:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn ug(b, i: i64) -> i64:
    b.get(i)

fn ug_u(b, i) -> i64:
    b.get(i)

fn main() -> i64:
    val bag = Bag(base: 100)
    var r = bit(ug(bag, 3) == 103, 1)
    r = r + bit(ug_u(bag, 5) == 105, 2)
    r
";

const TRAIT_AND_CLASS_GET: &str = "trait Getter:
    fn get(i: i64) -> i64

struct TG:
    base: i64

impl Getter for TG:
    fn get(i: i64) -> i64:
        self.base + i * 2

class Bag:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn ug(b, i: i64) -> i64:
    b.get(i)

fn main() -> i64:
    var r = bit(ug(TG(base: 300), 3) == 306, 1)
    r = r + bit(ug(Bag(base: 100), 3) == 103, 2)
    r
";

#[test]
fn compound_assign_with_an_untyped_rhs_decodes_the_result() {
    assert_eq!(jit_evaluate(COMPOUND), 0);
}

#[test]
fn erased_receiver_calls_a_class_own_get() {
    assert_eq!(jit_evaluate(CLASS_GET), 0);
}

#[test]
fn erased_receiver_picks_the_class_get_or_the_trait_vtable() {
    assert_eq!(jit_evaluate(TRAIT_AND_CLASS_GET), 0);
}
