//! stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16:
//! `lex_next` (src/compiler/10.frontend/core/lexer.spl) handed the
//! CoreLexer by value to `core_lexer_next_token`, which returned the
//! advanced copy in a tuple. The copy escapes, so the seed copy planner gives
//! it private buffers: every array field was `rt_array_copy`'d per token
//! (and never freed). The in-place shape -- copy the slot out to a named
//! local, advance it with a `me` method, store it back -- crosses no function
//! boundary with a CoreLexer and must plan no array copy.
//!
//! The fixture mirrors both shapes over a struct with the same kinds of
//! array fields (source chars, a scratch buffer, a stack). Expected values
//! are the tree-walk interpreter's.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Lx:
    chars: [text]
    parts: [text]
    stack: [i64]
    pos: i64
    kind: i64

impl Lx:
    me next_kind() -> i64:
        if self.pos < self.chars.len():
            self.parts.clear()
            self.parts.push(self.chars[self.pos])
            if self.chars[self.pos] == " ":
                self.stack.push(self.pos)
            self.pos = self.pos + 1
            self.kind = 1
        else:
            self.kind = 190
        self.kind

fn lx_next_token(l: Lx) -> (Lx, i64):
    var n = l
    val k = n.next_kind()
    (n, k)

var slot: [Lx] = []

fn slot_store(l: Lx):
    slot[0] = l

fn lex_next_tuple() -> i64:
    var loaded: Lx = slot[0]
    val r = lx_next_token(loaded)
    loaded = r[0]
    slot_store(loaded)
    r[1]

fn lex_next_in_place() -> i64:
    var loaded: Lx = slot[0]
    val k = loaded.next_kind()
    slot_store(loaded)
    k
"#;

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

/// `rt_array_copy` calls planned in `name` and every function it calls
/// directly (one level: the per-token path).
fn per_token_copies(m: &mir::MirModule, name: &str) -> usize {
    let f = |n: &str| {
        m.functions
            .iter()
            .find(|f| f.name == n || f.name.ends_with(&format!(".{n}")))
    };
    let root = f(name).unwrap_or_else(|| panic!("no {name}"));
    let count = |func: &mir::MirFunction| {
        func.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| is_call(i, "rt_array_copy"))
            .count()
    };
    let callees: Vec<&str> = root
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::Call { target, .. } => Some(target.name()),
            _ => None,
        })
        .collect();
    count(root)
        + callees
            .iter()
            .filter_map(|c| m.functions.iter().find(|f| f.name == *c))
            .map(count)
            .sum::<usize>()
}

fn module() -> mir::MirModule {
    let hir = parse_and_lower(&format!("{DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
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
fn in_place_advance_plans_no_array_copy_per_token() {
    let m = module();
    assert_eq!(per_token_copies(&m, "lex_next_in_place"), 0);
}

#[test]
fn tuple_handoff_copies_every_written_array_per_token() {
    // The shape lex_next had: the escaping copy owns private buffers.
    let m = module();
    assert!(per_token_copies(&m, "lex_next_tuple") > 0);
}

const DRIVE: &str = concat!(
    "    slot = [Lx(chars: [\"a\", \" \", \"b\", \" \"], parts: [], stack: [0], pos: 0, kind: 0)]\n",
    "    var sum = 0\n",
    "    var k = 0\n",
    "    while k != 190:\n",
    "        k = NEXT()\n",
    "        sum = sum * 3 + k\n",
    "    val l = slot[0]\n",
    "    sum * 1000 + l.pos * 100 + l.stack.len() * 10 + l.parts.len()\n"
);

#[test]
fn both_shapes_produce_the_same_stream_and_state() {
    // interpreter: 310431 for both (kinds 1,1,1,1,190 -> 310; pos 4; stack
    // [0,1,3]; parts of length 1)
    let tuple = run(&DRIVE.replace("NEXT", "lex_next_tuple"));
    let in_place = run(&DRIVE.replace("NEXT", "lex_next_in_place"));
    assert_eq!(tuple, in_place);
    assert_eq!(in_place, 310431);
}

// stage2-compiler-tests RSS 63 GB (2026-12-17): the advice barrier scan
// (src/compiler/80.driver/driver_advice_scan_v1.spl) still drove its own
// lexer through the tuple handoff. Every per-file unit worker scans the
// closure's `pc{` sources, so a 165,674-char file cost ~tokens x file bytes.
// Its loop shape: a named local lexer, `while true`, field reads and a
// helper that takes the chars array by argument.
const SCAN_DEFS: &str = r#"
fn peek_is(chars: [text], pos: i64, want: text) -> bool:
    pos < chars.len() and chars[pos] == want

fn scan_tuple(chars: [text]) -> i64:
    var l = Lx(chars: chars, parts: [], stack: [], pos: 0, kind: 0)
    var hits = 0
    while true:
        val (updated, k) = lx_next_token(l)
        l = updated
        if k == 190:
            break
        if peek_is(l.chars, l.pos, " "):
            hits = hits + 1
    hits * 100 + l.pos

fn scan_in_place(chars: [text]) -> i64:
    var l = Lx(chars: chars, parts: [], stack: [], pos: 0, kind: 0)
    var hits = 0
    while true:
        val k = l.next_kind()
        if k == 190:
            break
        if peek_is(l.chars, l.pos, " "):
            hits = hits + 1
    hits * 100 + l.pos
"#;

fn scan_module() -> mir::MirModule {
    let hir = parse_and_lower(&format!("{DEFS}\n{SCAN_DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

#[test]
fn advice_scan_in_place_loop_plans_no_array_copy_per_token() {
    let m = scan_module();
    assert_eq!(per_token_copies(&m, "scan_in_place"), 0);
}

#[test]
fn advice_scan_tuple_loop_copies_per_token() {
    // The shape driver_advice_scan_v1 had before the fix.
    let m = scan_module();
    assert!(per_token_copies(&m, "scan_tuple") > 0);
}

#[test]
fn advice_scan_shapes_agree() {
    // "a b c ": six one-char tokens, then 190. After each advance the next
    // char is a space at pos 1, 3, 5 -> 3 hits; final pos 6 -> 306.
    let drive = |f: &str| {
        let src = format!(
            "{DEFS}\n{SCAN_DEFS}\nfn main() -> i64:\n    {f}([\"a\", \" \", \"b\", \" \", \"c\", \" \"])\n"
        );
        let ast = Parser::new(&src).parse().expect("parse");
        let hir = hir::lower(&ast).expect("HIR");
        let mir = mir::lower_to_mir(&hir).expect("MIR");
        let mut jit = JitCompiler::new_static().expect("Cranelift");
        jit.compile_module(&mir).expect("compile");
        unsafe { jit.call_i64_void("main").expect("execute main") }
    };
    let tuple = drive("scan_tuple");
    let in_place = drive("scan_in_place");
    assert_eq!(tuple, in_place);
    assert_eq!(in_place, 306);
}

// stage2_lexer_snapshot_restore_copy_quadratic_parse_rss_2026-12-20: after
// lex_next went in place, `lex_snapshot_restore` (lexer.spl) still planned a
// private copy of every CoreLexer array field, source_chars included, on each
// speculative rollback: it handed `lx.indent_stack` to a raw free and stored
// `lx` back before writing it again. One O(file) copy per rollback, never
// freed; the full-CLI Stage 2 build died parsing hir_codec.spl (446 KB).
// The fixed shape writes the fields and stores `lx` once, as its last use.
const RESTORE_DEFS: &str = r#"
extern fn rt_array_free(array: i64)

fn raw_free(array: i64):
    rt_array_free(array)

struct Snap:
    nums: [i64]
    stack: [i64]

fn restore_free_and_double_store(snapshot: Snap):
    val nums: [i64] = snapshot.nums
    var lx: Lx = slot[0]
    lx.pos = nums[0]
    raw_free(lx.stack)
    lx.stack = snapshot.stack
    slot_store(lx)
    lx.kind = nums[1]
    slot_store(lx)

fn restore_single_store(snapshot: Snap):
    val nums: [i64] = snapshot.nums
    var lx: Lx = slot[0]
    lx.pos = nums[0]
    lx.stack = snapshot.stack
    lx.kind = nums[1]
    slot_store(lx)
"#;

fn restore_module() -> mir::MirModule {
    let hir = parse_and_lower(&format!("{DEFS}\n{RESTORE_DEFS}\nfn main() -> i64:\n    0\n"));
    lower_to_mir(&hir, None).expect("MIR lowering failed")
}

/// `rt_array_copy` calls in `name` whose source is an `Lx` field (the
/// lexer-owned arrays: chars, parts, stack). Copies of the snapshot's own
/// small arrays (`Snap` fields) are not counted: they do not grow with the
/// source.
fn lx_field_copies(m: &mir::MirModule, name: &str) -> usize {
    let f = m
        .functions
        .iter()
        .find(|f| f.name == name || f.name.ends_with(&format!(".{name}")))
        .unwrap_or_else(|| panic!("no {name}"));
    let insts: Vec<&MirInst> = f.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let lx_fields: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::FieldGet { dest, owner_name: Some(owner), .. } if owner == "Lx" => Some(*dest),
            _ => None,
        })
        .collect();
    insts
        .iter()
        .filter(|i| matches!(i, MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_array_copy")
                && args.first().is_some_and(|a| lx_fields.contains(a))))
        .count()
}

#[test]
fn snapshot_restore_single_store_copies_no_lexer_array() {
    let m = restore_module();
    assert_eq!(lx_field_copies(&m, "restore_single_store"), 0);
}

#[test]
fn snapshot_restore_free_and_double_store_copies_the_lexer_arrays() {
    // The shape lex_snapshot_restore had before the fix: chars, parts and
    // stack, once per store.
    let m = restore_module();
    assert!(lx_field_copies(&m, "restore_free_and_double_store") >= 3);
}

#[test]
fn snapshot_restore_single_store_restores_the_state() {
    // Advance twice, snapshot {pos 1, kind 1, stack [0]}, advance to the end,
    // restore: pos 1, kind 1, stack [0] (len 1), chars intact (len 4).
    let src = format!(
        "{DEFS}\n{RESTORE_DEFS}\nfn main() -> i64:\n{}",
        concat!(
            "    slot = [Lx(chars: [\"a\", \" \", \"b\", \" \"], parts: [], stack: [0], pos: 0, kind: 0)]\n",
            "    val first = lex_next_in_place()\n",
            "    val snap = Snap(nums: [slot[0].pos, slot[0].kind], stack: [0])\n",
            "    var k = 0\n",
            "    while k != 190:\n",
            "        k = lex_next_in_place()\n",
            "    restore_single_store(snap)\n",
            "    val l = slot[0]\n",
            "    first * 10000 + l.pos * 1000 + l.kind * 100 + l.stack.len() * 10 + l.chars.len()\n"
        )
    );
    let ast = Parser::new(&src).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    let got = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(got, 11114);
}
