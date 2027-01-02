//! Two modules define `touch(i64) -> i64`; one writes the records of the list
//! that is being walked, one writes nothing. The lowering keeps one body per
//! name, so the harmless one must not decide for the other: the loop still sees
//! the records it started with.

use simple_driver::exec_core::ExecCore;
use std::fs;

const BASE: &str = "struct R:
    n: i64

class H:
    rs: [R]

var G: H? = None

fn setg(h: H):
    G = Some(h)

fn mk() -> H:
    val h = H(rs: [R(n: 1), R(n: 2), R(n: 3)])
    setg(h)
    h
";

const WRITES: &str = "    if val g = G:
        g.rs[0].n = 9
        g.rs[1].n = 9
";

fn module(prefix: &str, touch: &str) -> String {
    let walk = |name: &str, call: &str| {
        format!(
            "fn {prefix}_{name}(h: H, ns: [i64]) -> i64:\n    var t = 0\n    for m in h.rs:\n        val z = {call}\n        t = t * 10 + m.n\n    t\n\n"
        )
    };
    format!(
        "use base.{{H, R, G}}\n\nfn touch(k: i64) -> i64:\n{touch}    k + 2\n\n{}{}",
        walk("call", "touch(1)"),
        walk("map", "ns.map(touch)")
    )
}

#[test]
fn a_harmless_function_of_the_same_name_does_not_decide() {
    for order in [["w", "q"], ["q", "w"]] {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("base.spl"), BASE).unwrap();
        fs::write(dir.path().join("w.spl"), module("w", WRITES)).unwrap();
        fs::write(dir.path().join("q.spl"), module("q", "")).unwrap();
        let uses: String = order
            .iter()
            .map(|m| format!("use {m}.{{{m}_call, {m}_map}}\n"))
            .collect();
        for walk in ["w_call", "w_map", "q_call", "q_map"] {
            let entry = dir.path().join(format!("{walk}.spl"));
            fs::write(
                &entry,
                format!("use base.{{H, R, mk}}\n{uses}\nfn main() -> i64:\n    {walk}(mk(), [1])\n"),
            )
            .unwrap();
            assert_eq!(
                ExecCore::new().run_file_jit(&entry),
                Ok(123),
                "{walk}, imports {order:?}"
            );
        }
    }
}
