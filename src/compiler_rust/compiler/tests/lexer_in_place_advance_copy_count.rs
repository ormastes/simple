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
