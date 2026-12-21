//! Default (flag unset): the `SIMPLE_SEED_COPY_MOVE` rules in
//! src/mir/lower/stored_array_copy.rs stay off and `x = f(x)` keeps its copies.
//! Separate test binary so the process-wide flag is never set here.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::mir::MirInst;

const SRC: &str = r#"
struct Fnc:
    blocks: [i64]
    names: [text]
    n: i64

fn bump(f: Fnc) -> Fnc:
    Fnc(blocks: f.blocks, names: f.names, n: f.n + 1)

fn reassign_once() -> i64:
    var x = Fnc(blocks: [1, 2], names: ["a"], n: 0)
    x = bump(x)
    x.blocks.push(7)
    x.names.push("b")
    x.blocks.len() * 100 + x.names.len() * 10 + x.n

fn main() -> i64:
    0
"#;

#[test]
fn self_reassign_keeps_copies_when_flag_is_off() {
    assert!(std::env::var("SIMPLE_SEED_COPY_MOVE").is_err(), "run without SIMPLE_SEED_COPY_MOVE");
    let m = lower_to_mir(&parse_and_lower(SRC), None).expect("MIR lowering failed");
    let f = m.functions.iter().find(|f| f.name.ends_with("reassign_once")).expect("reassign_once");
    let copies = f
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if {
            let n = target.name();
            n == "rt_array_copy" || n == "rt_dict_copy" || n.contains("__spl_copy_container_ty_")
        }))
        .count();
    assert!(copies > 0, "flag off must keep the previous planner's copies, got {copies}");
}
