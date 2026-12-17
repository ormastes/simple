//! Value-struct store copies (`stored_array_copy.rs` `decide_struct`,
//! `copy_struct_array_fields`) on the compiled lane.
//!
//! (a) native_build_module_level_binding_segv_bind_module_constants_2026-12-16:
//!     `val e = self.env[k]` on a dict miss is nil. The planned
//!     `rt_array_copy` of the struct's array field was emitted right after the
//!     `AggregateCopy`, before any presence test, and loaded field 0 of a nil
//!     block (Stage 2 SEGV in `_bind_module_constants`). The field copies must
//!     sit behind a presence branch. A value struct read from a field or
//!     index place is no longer planned (stored_array_copy.rs `struct_local`),
//!     so the fixture copies the possibly-nil LOCAL: `var found = self.env[k];
//!     val existing = found` with `found` written later.
//! (b) stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16:
//!     `var n = l; n.step(); n` copied `l.chars` on every call because the
//!     owner method merely READS `self.chars[i]` / `self.chars.len()`. A scalar
//!     element read or a length read never writes the buffer, so no copy.
//!     A method that does write the field (`self.chars.push(..)`) keeps it.
//!
//! Expected values are the tree-walk interpreter's.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst, Terminator};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Sch:
    vars: [i64]
    ty: i64

class Ctx:
    env: {text: Sch}

impl Ctx:
    me bind(name: text, s: Sch):
        self.env[name] = s

    me probe(names: [text]) -> i64:
        var bound = 0
        var i = 0
        while i < names.len():
            var found = self.env[names[i]]
            val existing = found
            val bind_name = not existing.?
            if bind_name:
                self.bind(names[i], Sch(vars: [i], ty: i))
                bound = bound + 1
            else:
                found.vars.push(i)
            i = i + 1
        bound

struct Lx:
    chars: [text]
    pos: i64
    hits: i64

impl Lx:
    me step():
        if self.pos < self.chars.len():
            val c: text = self.chars[self.pos]
            if c == "a":
                self.hits = self.hits + 1
            self.pos = self.pos + 1

    me grow():
        self.chars.push("z")
        self.pos = self.pos + 1

    me bump():
        self.pos = self.pos + 1

fn lx_next(l: Lx) -> Lx:
    var n = l
    n.step()
    n

fn lx_grow(l: Lx) -> Lx:
    var n = l
    n.grow()
    n

fn lx_bump(l: Lx) -> Lx:
    var n = l
    n.bump()
    n

fn lx_pair(l: Lx) -> (Lx, i64):
    var n = l
    n.step()
    (n, n.hits)

fn lx_sink(l: Lx, out: [Lx]) -> i64:
    var n = l
    n.step()
    out.push(n)
    0

fn lx_hits(l: Lx) -> i64:
    var n = l
    n.step()
    n.hits

struct Rx:
    chars: [text]
    pos: i64

impl Rx:
    me scan():
        if self.pos < self.chars.len():
            self.pos = self.pos + 1
            if self.chars[self.pos - 1] == " ":
                self.indent()

    me indent():
        if self.pos < self.chars.len() and self.chars[self.pos] == " ":
            self.scan()

    me scan_w():
        if self.pos < self.chars.len():
            self.pos = self.pos + 1
            self.indent_w()

    me indent_w():
        if self.pos == 1:
            self.chars.push("!")
        self.scan_w()

fn rx_next(r: Rx) -> Rx:
    var n = r
    n.scan()
    n

fn rx_pos(r: Rx) -> i64:
    var n = r
    n.scan()
    n.pos

fn rx_next_w(r: Rx) -> Rx:
    var n = r
    n.scan_w()
    n

struct Ct:
    counts: [i64]
    pos: i64

fn bump(mut n: i64):
    n = n + 1

impl Ct:
    me touch():
        bump(self.counts[self.pos])

fn ct_touch(c: Ct) -> Ct:
    var n = c
    n.touch()
    n

struct Acc:
    items: [i64]
    n: i64

fn acc_pack(xs: [i64], n: i64) -> Acc:
    Acc(items: xs, n: n)

fn acc_break_loop(n: i64, c: bool) -> i64:
    var acc = Acc(items: [], n: 0)
    var j = 0
    while j < n:
        var nx = acc_pack(acc.items, j)
        nx.items.push(j)
        if c:
            break
        acc = nx
        j = j + 1
    if acc.items.len() != n:
        return -1
    var sum = 0
    var k = 0
    while k < acc.items.len():
        sum = sum + acc.items[k]
        k = k + 1
    sum
"#;

fn module() -> mir::MirModule {
    let hir = parse_and_lower(&format!("{DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

fn function<'m>(m: &'m mir::MirModule, suffix: &str) -> &'m mir::MirFunction {
    let found: Vec<_> = m.functions.iter().filter(|f| f.name.ends_with(suffix)).collect();
    assert_eq!(
        found.len(),
        1,
        "fixture must lower exactly one *{suffix}: {:?}",
        m.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    found[0]
}

fn array_copies(f: &mir::MirFunction) -> usize {
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| is_call(i, "rt_array_copy"))
        .count()
}

fn run(main_body: &str) -> i64 {
    let source = format!("{DEFS}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn struct_array_field_copy_sits_behind_a_presence_branch() {
    let m = module();
    let f = function(&m, "probe");
    assert!(array_copies(f) > 0, "fixture must plan the `existing` field copy");
    for b in &f.blocks {
        let Some(at) = b
            .instructions
            .iter()
            .position(|i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == "Sch"))
        else {
            continue;
        };
        assert!(
            !b.instructions[at..].iter().any(|i| is_call(i, "rt_array_copy")),
            "rt_array_copy follows the Sch AggregateCopy in the same block, unguarded"
        );
        assert!(
            matches!(b.terminator, Terminator::Branch { .. }),
            "the Sch AggregateCopy block must branch on presence before the field copies"
        );
    }
}

#[test]
fn dict_miss_struct_read_runs() {
    // interpreter: 2 (k, j bound; second k present)
    assert_eq!(run("    var c = Ctx(env: {})\n    c.probe([\"k\", \"j\", \"k\"])\n"), 2);
}

#[test]
fn read_only_owner_method_elides_the_field_copy() {
    let m = module();
    assert_eq!(
        array_copies(function(&m, "lx_hits")),
        0,
        "`var n = l; n.step(); n.hits` must not copy l.chars"
    );
}

#[test]
fn writing_owner_method_keeps_the_field_copy() {
    let m = module();
    assert!(
        array_copies(function(&m, "lx_grow")) > 0,
        "`n.grow()` pushes n.chars: the caller's l.chars needs its own buffer"
    );
}

#[test]
fn elided_and_kept_copies_keep_value_semantics() {
    // interpreter: lx_next leaves l untouched (pos 0), counts one "a";
    // lx_grow must not grow the caller's l.chars (3, not 4).
    assert_eq!(
        run(concat!(
            "    val l = Lx(chars: [\"a\", \"b\", \"c\"], pos: 0, hits: 0)\n",
            "    val n = lx_next(l)\n",
            "    val g = lx_grow(l)\n",
            "    l.pos * 100000 + n.pos * 10000 + n.hits * 1000 + l.chars.len() * 10 + g.chars.len()\n"
        )),
        11034
    );
}

#[test]
fn scalar_element_passed_to_mut_param_keeps_caller_values() {
    // interpreter (SIMPLE_EXECUTION_MODE=interpreter): 55 -- a `mut` scalar
    // parameter does not write back through `self.counts[i]`, and the
    // caller's `c.counts` must not change either way.
    assert_eq!(
        run(concat!(
            "    val c = Ct(counts: [5], pos: 0)\n",
            "    val t = ct_touch(c)\n",
            "    c.counts[0] * 10 + t.counts[0]\n"
        )),
        55
    );
}

#[test]
fn recursive_read_only_owner_methods_elide_the_field_copy() {
    // scan -> indent -> scan only reads `chars` (CoreLexer's
    // scan_token -> handle_indentation -> scan_token shape).
    let m = module();
    assert_eq!(
        array_copies(function(&m, "rx_pos")),
        0,
        "a read-only recursion cycle must not copy r.chars"
    );
}

#[test]
fn recursive_owner_methods_with_a_write_keep_the_field_copy() {
    let m = module();
    assert!(
        array_copies(function(&m, "rx_next_w")) > 0,
        "indent_w pushes chars inside the scan_w cycle"
    );
}

#[test]
fn recursive_owner_methods_keep_value_semantics() {
    // interpreter: r keeps 3 chars; rx_next_w's copy has 4.
    assert_eq!(
        run(concat!(
            "    val r = Rx(chars: [\" \", \" \", \"x\"], pos: 0)\n",
            "    val a = rx_next(r)\n",
            "    val b = rx_next_w(r)\n",
            "    r.chars.len() * 100 + b.chars.len() * 10 + r.pos\n"
        )),
        340
    );
}

/// fable review: the elided copy was returned and the caller wrote it,
/// through the shared buffer into `l` (44, not 34).
const ESCAPED_WRITE: &str = concat!(
    "    val l = Lx(chars: [\"a\", \"b\", \"c\"], pos: 0, hits: 0)\n",
    "    var m = MAKE\n",
    "    m.WRITE\n",
    "    l.chars.len() * 10 + m.chars.len()\n"
);

fn escaped_write(make: &str, write: &str) -> i64 {
    run(&ESCAPED_WRITE.replace("MAKE", make).replace("WRITE", write))
}

#[test]
fn returned_copy_written_by_caller_keeps_the_source() {
    // interpreter: 34 for each
    assert_eq!(escaped_write("lx_next(l)", "grow()"), 34, "read-only method, grow()");
    assert_eq!(
        escaped_write("lx_next(l)", "chars.push(\"q\")"),
        34,
        "read-only method, push"
    );
    assert_eq!(escaped_write("lx_bump(l)", "grow()"), 34, "method never names chars");
}

#[test]
fn copy_returned_in_a_tuple_written_by_caller_keeps_the_source() {
    // interpreter: 34 (CoreLexer's `(next_lexer, kind)` shape)
    assert_eq!(
        run(concat!(
            "    val l = Lx(chars: [\"a\", \"b\", \"c\"], pos: 0, hits: 0)\n",
            "    val p = lx_pair(l)\n",
            "    var m = p.0\n",
            "    m.grow()\n",
            "    l.chars.len() * 10 + m.chars.len()\n"
        )),
        34
    );
}

#[test]
fn returned_copy_keeps_the_field_copy() {
    let m = module();
    for f in ["lx_next", "lx_bump", "lx_pair", "rx_next"] {
        assert!(
            array_copies(function(&m, f)) > 0,
            "{f} returns its copy: it must own its buffers"
        );
    }
}

#[test]
fn copy_passed_to_a_call_written_later_keeps_the_source() {
    // interpreter: 34 (`out.push(n)` hands the copy on mid-function)
    assert_eq!(
        run(concat!(
            "    val l = Lx(chars: [\"a\", \"b\", \"c\"], pos: 0, hits: 0)\n",
            "    var out: [Lx] = []\n",
            "    lx_sink(l, out)\n",
            "    out[0].chars.push(\"q\")\n",
            "    l.chars.len() * 10 + out[0].chars.len()\n"
        )),
        34
    );
}

/// `k` methods that each call all the others; `writer` makes `c0` push.
fn clique_plan(k: usize, writer: bool) -> (usize, std::time::Duration) {
    let mut src = String::from("struct Q:\n    chars: [text]\n    pos: i64\n\nimpl Q:\n");
    for i in 0..k {
        src +=
            &format!("    me c{i}():\n        if self.pos < self.chars.len():\n            self.pos = self.pos + 1\n");
        if writer && i == 0 {
            src += "            self.chars.push(\"!\")\n";
        }
        for j in (0..k).filter(|j| *j != i) {
            src += &format!("            self.c{j}()\n");
        }
    }
    src += "\nfn q_pos(q: Q) -> i64:\n    var n = q\n    n.c1()\n    n.pos\n\nfn main() -> i64:\n    0\n";
    let hir = parse_and_lower(&src);
    let t = std::time::Instant::now();
    let m = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let took = t.elapsed();
    (array_copies(function(&m, "q_pos")), took)
}

#[test]
fn read_only_method_clique_plans_in_linear_time() {
    // fable review: k mutually calling read-only methods took k=10 1.5 s,
    // k=11 14.9 s, k=12 > 3 min (provisional results rescanned).
    let (copies, took) = clique_plan(12, false);
    assert_eq!(copies, 0, "the clique only reads chars");
    assert!(took < std::time::Duration::from_secs(1), "planning took {took:?}");
}

#[test]
fn writing_method_clique_plans_in_linear_time() {
    // One writer: the truncate-on-hit path must not multiply rescans either.
    let (copies, took) = clique_plan(12, true);
    assert!(copies > 0, "c0 pushes chars");
    assert!(took < std::time::Duration::from_secs(1), "planning took {took:?}");
}

#[test]
fn accumulator_break_before_overwrite_runs_in_linear_time() {
    // 16,000 iterations of `var nx = acc_pack(acc.items, j); nx.items.push(j); if c: break; acc = nx`
    // with `c = false`. Aborting `read_after` on non-reading exits forced a copy per iteration
    // (1.6 s / 2 GB at 16k, killed at 32k).
    assert_eq!(array_copies(function(&module(), "acc_break_loop")), 0);
    let t = std::time::Instant::now();
    let res = run("    acc_break_loop(16000, false)\n");
    let took = t.elapsed();
    // len == 16000 (checked inside acc_break_loop), sum(0..16000) = 127992000
    assert_eq!(res, 127_992_000);
    assert!(took < std::time::Duration::from_secs(2), "16k pack-push-break took {took:?}");
}
