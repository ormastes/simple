//! Differential (interpreter vs static Cranelift JIT) and MIR tests for:
//! - TODO `#1468`: site-J escape-aware entry copy (immutable `self` methods and
//!   read-before-side-effect prefix elision, keeping mut-sibling/escaping copies).
//! - TODO `#1001`: unbound/returned push-chain alias isolation (`q.push(2).push(3)`)
//!   and linear `h = hp(h, v)` non-regression, plus `fn id(r) -> [i64]: r` probe.
//! - TODO `#1545`: pure-condition hoisting of `if c: break` / `continue` / pure
//!   `return` above `var nx = pack(acc.items, j); nx.items.push(j)` so exit-taken
//!   paths match interpreter while non-exiting accumulator loops stay 0-copy.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn run_interp(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let wrapped = format!("{source}\nmain = main()\n");
    let module = Parser::new(&wrapped).parse().expect("parse wrapped");
    interpreter::evaluate_module(&module.items).expect("interp eval") as i64
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir_jit(&hir).expect("MIR JIT");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

fn assert_parity(name: &str, source: &str, expected: i64) {
    let interp = run_interp(source);
    let jit = run_jit(source);
    assert_eq!(interp, expected, "{name}: interpreter mismatch");
    assert_eq!(jit, expected, "{name}: JIT mismatch (interp={interp}, jit={jit})");
}

fn count_inst_in(source: &str, func_name: &str, pred: &dyn Fn(&MirInst) -> bool) -> usize {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower_lenient(&ast).expect("HIR");
    let mir = mir::lower_to_mir_jit(&hir).expect("MIR JIT");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == func_name || f.name.ends_with(&format!(".{func_name}")))
        .unwrap_or_else(|| panic!("function {func_name} not found in {:?}", mir.functions.iter().map(|f| &f.name).collect::<Vec<_>>()));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| pred(i))
        .count()
}

fn aggregate_copies_of(ty: &str) -> impl Fn(&MirInst) -> bool + '_ {
    move |i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == ty)
}

fn array_copies(i: &MirInst) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy"))
}

// ---------------------------------------------------------------------------
// TODO #1468: Site-J escape-aware entry copy
// ---------------------------------------------------------------------------

const SITE_J_SOURCE: &str = r#"
struct Node:
    n: i64
    tag: i64

struct Holder:
    items: [i64]
    n: i64

struct Reader:
    base: i64

impl Reader:
    fn offset_of(x: Node) -> i64:
        self.base + x.n

    fn double_offset(x: Node) -> i64:
        self.offset_of(x) + x.tag

var G: [Node] = [Node(n: 10, tag: 1)]

fn bump_g():
    G[0].n = G[0].n + 100

fn read_before_call(x: Node) -> i64:
    val v = x.n + x.tag
    bump_g()
    v

fn read_before_mut_sibling(mut a: Node, b: Node) -> i64:
    val v = b.n
    a.n = a.n + 1
    v

fn mut_sibling_before_read(mut a: Node, b: Node) -> i64:
    a.n = a.n + 1
    b.n

fn call_before_read(x: Node) -> i64:
    bump_g()
    x.n

fn non_scalar_alias_before_call(h: Holder) -> i64:
    var a = h.items
    bump_g()
    a[0]

fn escape_return(x: Node) -> Node:
    x

fn closure_escape(x: Node) -> i64:
    val f = \: x.n
    f()

fn main() -> i64:
    val r = Reader(base: 5)
    val n1 = Node(n: 7, tag: 3)
    if r.double_offset(n1) != 15:
        return 1
    G[0] = Node(n: 10, tag: 1)
    if read_before_call(G[0]) != 11:
        return 2
    if G[0].n != 110:
        return 3
    var c1 = Node(n: 100, tag: 2)
    if read_before_mut_sibling(c1, c1) != 100:
        return 4
    if c1.n != 101:
        return 5
    var c2 = Node(n: 100, tag: 2)
    if mut_sibling_before_read(c2, c2) != 100:
        return 6
    if c2.n != 101:
        return 7
    G[0] = Node(n: 20, tag: 0)
    if call_before_read(G[0]) != 20:
        return 8
    val h = Holder(items: [42], n: 1)
    if non_scalar_alias_before_call(h) != 42:
        return 9
    var e = Node(n: 3, tag: 0)
    val back = escape_return(e)
    e.n = 99
    if back.n != 3:
        return 10
    if closure_escape(Node(n: 17, tag: 0)) != 17:
        return 11
    0
"#;

#[test]
fn todo_1468_imm_self_method_and_read_before_side_effect_elide_entry_copy() {
    assert_eq!(
        count_inst_in(SITE_J_SOURCE, "offset_of", &aggregate_copies_of("Node")),
        0,
        "immutable self method leaf must elide Node entry copy"
    );
    assert_eq!(
        count_inst_in(SITE_J_SOURCE, "double_offset", &aggregate_copies_of("Node")),
        0,
        "immutable self method calling immutable self method must elide Node entry copy"
    );
    assert_eq!(
        count_inst_in(SITE_J_SOURCE, "double_offset", &aggregate_copies_of("Reader")),
        0,
        "immutable self method must elide Reader self entry copy"
    );
    assert_eq!(
        count_inst_in(SITE_J_SOURCE, "read_before_call", &aggregate_copies_of("Node")),
        0,
        "read-before-side-effect prefix must elide Node entry copy"
    );
    assert_eq!(
        count_inst_in(SITE_J_SOURCE, "read_before_mut_sibling", &aggregate_copies_of("Node")),
        0,
        "read strictly before mut sibling write must elide Node entry copy"
    );
    assert_parity("todo_1468_parity", SITE_J_SOURCE, 0);
}

#[test]
fn todo_1468_mut_sibling_and_escaping_params_keep_entry_copy() {
    for func in [
        "mut_sibling_before_read",
        "call_before_read",
        "escape_return",
        "closure_escape",
    ] {
        assert!(
            count_inst_in(SITE_J_SOURCE, func, &aggregate_copies_of("Node")) >= 1,
            "{func} must keep Node entry copy"
        );
    }
    assert!(
        count_inst_in(SITE_J_SOURCE, "non_scalar_alias_before_call", &aggregate_copies_of("Holder")) >= 1,
        "non_scalar_alias_before_call must keep Holder entry copy"
    );
}

// ---------------------------------------------------------------------------
// TODO #1001: Push-chain alias parity & linear accumulator non-regression
// ---------------------------------------------------------------------------

#[test]
fn todo_1001_unbound_push_chain_matches_interpreter() {
    let src = r#"
fn main() -> i64:
    var q = [1]
    q.push(2).push(3)
    var p = [1]
    p.push(2).push(3).push(4)
    q.len() * 10 + p.len()
"#;
    // seed_chained_list_change_loses_the_second_2026-12-26: chaining mutating
    // list methods mutates the receiver place in place across every step.
    assert_parity("todo_1001_unbound_push_chain", src, 34);
}

#[test]
fn todo_1001_returned_push_chain_matches_interpreter() {
    let src = r#"
fn push_ret(mut q: [i64]) -> [i64]:
    return q.push(2).push(3)

fn main() -> i64:
    var q = [1]
    val r = push_ret(q)
    q.len() * 10 + r.len()
"#;
    // seed_chained_list_change_loses_the_second_2026-12-26: chaining mutating
    // list methods mutates the receiver place in place across every step.
    assert_parity("todo_1001_returned_push_chain", src, 33);
}

#[test]
fn todo_1001_id_returned_array_alias_check() {
    let src = r#"
fn id(r: [i64]) -> [i64]:
    r

fn main() -> i64:
    var a: [i64] = []
    var b = id(a)
    b.push(1)
    a.len() * 10 + b.len()
"#;
    assert_parity("todo_1001_id_a_b_push", src, 1);

    let src_ro = r#"
fn id(r: [i64]) -> [i64]:
    r

fn main() -> i64:
    var a = [10, 20]
    val b = id(a)
    b.len()
"#;
    assert_eq!(count_inst_in(src_ro, "main", &array_copies), 0, "read-only id(a) must stay copy-free");
    assert_parity("todo_1001_id_a_readonly", src_ro, 2);

    let src_branch = r#"
fn pick(flag: bool, x: [i64], y: [i64]) -> [i64]:
    if flag:
        x
    else:
        y

fn main() -> i64:
    var a = [1]
    var b = [2]
    var c = pick(true, a, b)
    c.push(9)
    a.len() * 100 + b.len() * 10 + c.len()
"#;
    assert_parity("todo_1001_pick_branch", src_branch, 112);

    let src_self = r#"
fn id(r: [i64]) -> [i64]:
    r

fn main() -> i64:
    var a = [1]
    a = id(a)
    a.push(2)
    a.len()
"#;
    // `stored_array_copy.rs` already emits 1 copy on `a = id(a)` (pre-existing);
    // verify exact parity (`interp == jit == 2`). Linear `h = hp(h, v)` is
    // pinned copy-free by `todo_1001_linear_hp_loop_keeps_zero_array_copies`.
    assert_parity("todo_1001_id_self_assign", src_self, 2);
}

#[test]
fn todo_1001_linear_hp_loop_keeps_zero_array_copies() {
    let src = r#"
fn hp(heap: [i64], v: i64) -> [i64]:
    var result = heap.push(v)
    result

fn run(n: i64) -> i64:
    var h: [i64] = []
    var i = 0
    while i < n:
        h = hp(h, i)
        i = i + 1
    h.len()

fn main() -> i64:
    run(2000)
"#;
    assert_eq!(count_inst_in(src, "hp", &array_copies), 0, "hp must stay copy-free");
    assert_eq!(count_inst_in(src, "run", &array_copies), 0, "run loop must stay copy-free");
    assert_parity("todo_1001_linear_hp", src, 2000);
}

// ---------------------------------------------------------------------------
// TODO #1545: Exit-before-overwrite pure-condition hoisting
// ---------------------------------------------------------------------------

#[test]
fn todo_1545_exit_before_overwrite_matches_interpreter_and_stays_zero_copy() {
    let src_break = r#"
struct Acc:
    items: [i64]
    n: i64

fn pack(xs: [i64], n: i64) -> Acc:
    Acc(items: xs, n: n)

fn run_exit(n: i64) -> i64:
    var acc = Acc(items: [], n: 0)
    var j = 0
    while j < n:
        val stop = j == 3
        var nx = pack(acc.items, j)
        nx.items.push(j)
        if stop:
            break
        acc = nx
        j = j + 1
    acc.items.len()

fn main() -> i64:
    run_exit(10)
"#;
    assert_eq!(
        count_inst_in(src_break, "run_exit", &array_copies),
        0,
        "hoisted packbreak loop must emit 0 rt_array_copy calls"
    );
    assert_parity("todo_1545_break", src_break, 3);

    let src_return = r#"
struct Acc:
    items: [i64]
    n: i64

fn pack(xs: [i64], n: i64) -> Acc:
    Acc(items: xs, n: n)

fn run_ret(n: i64) -> i64:
    var acc = Acc(items: [], n: 0)
    var j = 0
    while j < n:
        val stop = j == 3
        var nx = pack(acc.items, j)
        nx.items.push(j)
        if stop:
            return acc.items.len()
        acc = nx
        j = j + 1
    acc.items.len()

fn main() -> i64:
    run_ret(10)
"#;
    assert_eq!(
        count_inst_in(src_return, "run_ret", &array_copies),
        0,
        "hoisted packreturn loop must emit 0 rt_array_copy calls"
    );
    assert_parity("todo_1545_return", src_return, 3);

    let src_cont_simple = r#"
struct Acc:
    items: [i64]
    n: i64

fn pack(xs: [i64], n: i64) -> Acc:
    Acc(items: xs, n: n)

fn run_cont(n: i64) -> i64:
    var acc = Acc(items: [], n: 0)
    var j = 0
    while j < n:
        val skip = j % 2 == 0
        j = j + 1
        var nx = pack(acc.items, j)
        nx.items.push(j)
        if skip:
            continue
        acc = nx
    acc.items.len()

fn main() -> i64:
    run_cont(6)
"#;
    assert_eq!(
        count_inst_in(src_cont_simple, "run_cont", &array_copies),
        0,
        "hoisted packcontinue loop must emit 0 rt_array_copy calls"
    );
    assert_parity("todo_1545_continue", src_cont_simple, 3);
}

#[test]
fn todo_1545_multi_exit_and_non_exiting_loop_linearity() {
    let src = r#"
struct Acc:
    items: [i64]
    n: i64

fn pack(xs: [i64], n: i64) -> Acc:
    Acc(items: xs, n: n)

fn run_multi(n: i64, limit: i64) -> i64:
    var acc = Acc(items: [], n: 0)
    var j = 0
    while j < n:
        val stop1 = j < 0
        val stop2 = j == limit
        var nx = pack(acc.items, j)
        nx.items.push(j)
        if stop1:
            break
        if stop2:
            break
        acc = nx
        j = j + 1
    acc.items.len()

fn main() -> i64:
    run_multi(5000, 10000) * 10 + run_multi(10, 3)
"#;
    assert_eq!(
        count_inst_in(src, "run_multi", &array_copies),
        0,
        "multi-exit hoisted loop must emit 0 rt_array_copy calls"
    );
    assert_parity("todo_1545_multi_and_linear", src, 50003);
}
