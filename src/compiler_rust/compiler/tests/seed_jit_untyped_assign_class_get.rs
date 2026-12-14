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

const ARRAY_SUM_GET: &str = "fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn sum_get(b, n: i64) -> i64:
    var s = 0
    var i = 0
    while i < n:
        s = s + b.get(i % 8)
        i = i + 1
    s

fn get_or_default(b, i: i64) -> i64:
    b.get(i) ?? -1

fn match_get(b, i: i64) -> i64:
    match b.get(i):
        Some(v): return v
        None: return -2

fn main() -> i64:
    val arr = [1, 2, 3, 4, 5, 6, 7, 8]
    var r = bit(sum_get(arr, 16) == 72, 1)
    r = r + bit(get_or_default(arr, 2) == 3, 2)
    r = r + bit(get_or_default(arr, 99) == -1, 4)
    r = r + bit(match_get(arr, 4) == 5, 8)
    r = r + bit(match_get(arr, 99) == -2, 16)
    r
";

const CLASS_CONTAINS_AND_FIND: &str = "class SetBox:
    target: i64
    fn contains(x: i64) -> bool:
        self.target == x
    fn find(x: i64) -> i64:
        if self.target == x:
            return 77
        -1

class BoolFinder:
    target: i64
    fn find(x: i64) -> bool:
        self.target == x

fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn has_it(b, x: i64) -> bool:
    b.contains(x)

fn find_it(b, x):
    b.find(x)

fn main() -> i64:
    val s = SetBox(target: 7)
    val bf = BoolFinder(target: 5)
    val arr = [1, 7, 9]
    var r = bit(has_it(s, 7), 1)
    r = r + bit(not has_it(s, 3), 2)
    r = r + bit(has_it(arr, 7), 4)
    r = r + bit(not has_it(arr, 3), 8)
    r = r + bit(find_it(s, 7) == 77, 16)
    r = r + bit(find_it(bf, 5) == true, 32)
    r = r + bit(find_it(bf, 9) == false, 64)
    r = r + bit(find_it(\"hello world\", \"world\") == 6, 128)
    r
";

const TRAIT_AND_ARRAY_GET: &str = "trait Getter:
    fn get(i: i64) -> i64

struct TG:
    base: i64

impl Getter for TG:
    fn get(i: i64) -> i64:
        self.base + i * 2

fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn ug(b, i: i64) -> i64:
    b.get(i)

fn sum_get(b, n: i64) -> i64:
    var s = 0
    var i = 0
    while i < n:
        s = s + b.get(i % 8)
        i = i + 1
    s

fn main() -> i64:
    val arr = [1, 2, 3, 4, 5, 6, 7, 8]
    var r = bit(ug(TG(base: 300), 3) == 306, 1)
    r = r + bit(ug(arr, 2) == 3, 2)
    r = r + bit(sum_get(arr, 16) == 72, 4)
    r
";

const TRAIT_AND_MISMATCHED_RETURN_CLASS: &str = "trait Getter:
    fn get(i: i64) -> i64

class Impl:
    base: i64

impl Getter for Impl:
    fn get(i: i64) -> i64:
        self.base + i

class NonI:
    base: i64
    fn get(i: i64) -> i64:
        self.base * i

class BagStr:
    prefix: text
    fn get(i: i64) -> text:
        \"{self.prefix}{i}\"

class BagF64:
    n: f64
    fn get(i: i64) -> f64:
        self.n + 0.5

fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn g(b, i):
    b.get(i)

fn tp(x: Getter) -> i64:
    x.get(3)

fn main() -> i64:
    val imp = Impl(base: 300)
    val ni = NonI(base: 10)
    val bs = BagStr(prefix: \"k\")
    val bf = BagF64(n: 2.0)
    val nums = [10, 20, 30, 40]
    val strs = [\"a\", \"b\", \"c\", \"d\"]
    var r = bit(g(imp, 3) == 303, 1)
    r = r + bit(g(ni, 3) == 30, 2)
    r = r + bit(g(bs, 3) == \"k3\", 4)
    val fv = g(bf, 3)
    r = r + bit(fv > 2.4 and fv < 2.6, 8)
    r = r + bit(g(nums, 3) == 40, 16)
    r = r + bit(g(strs, 3) == \"d\", 32)
    r = r + bit(tp(imp) == 303, 64)
    r
";

#[test]
fn erased_array_sum_get_returns_exact_sum() {
    assert_eq!(jit_evaluate(ARRAY_SUM_GET), 0);
}

#[test]
fn erased_receiver_calls_class_contains_and_find_and_falls_back_to_collections() {
    assert_eq!(jit_evaluate(CLASS_CONTAINS_AND_FIND), 0);
}

#[test]
fn erased_receiver_with_trait_get_still_reads_arrays_and_trait_impls() {
    assert_eq!(jit_evaluate(TRAIT_AND_ARRAY_GET), 0);
}

#[test]
fn erased_receiver_with_trait_get_supports_classes_returning_other_types() {
    assert_eq!(jit_evaluate(TRAIT_AND_MISMATCHED_RETURN_CLASS), 0);
}
