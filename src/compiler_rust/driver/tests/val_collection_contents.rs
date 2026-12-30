//! `val` fixes the name, not the contents: every method and index store that
//! changes a list or dictionary is allowed on a `val`, `a = other` is not.
//! doc/08_tracking/bug/seed_refuses_mutating_a_local_val_array_2026-12-23.md

use std::process::Command;

fn run(mode: &str, source: &str) -> (Option<i32>, String) {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.spl");
    std::fs::write(&file, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_simple"))
        .env("SIMPLE_EXECUTION_MODE", mode)
        .arg("run")
        .arg(&file)
        .output()
        .expect("run simple");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), text)
}

/// Contents of a `val` list, byte list and dictionary, after every method that
/// changes them and after an index store.
const CONTENTS: &str = r#"val M: [i64] = [1, 2]
fn main():
    val a1: [i64] = [1, 2]
    a1.push(3)
    val a2: [i64] = [1, 2]
    a2.append(3)
    val a3: [i64] = [1, 2]
    val p3 = a3.pop()
    val a4: [i64] = [1, 2]
    a4.insert(0, 3)
    val a5: [i64] = [1, 2]
    a5.remove(0)
    val a6: [i64] = [1, 2]
    a6.extend([3])
    val a7: [i64] = [1, 2]
    a7.clear()
    val a8: [i64] = [1, 2]
    a8.set(0, 3)
    val a9: [i64] = [1, 2]
    a9.write_span([7, 8], 0, 0, 2)
    val a10: [i64] = [1, 2]
    a10.fill_span(0, 2, 5)
    val a11: [i64] = [1, 2]
    a11[1] = 9
    print "{a1} {a2} {p3 ?? 0}{a3} {a4} {a5} {a6} {a7} {a8} {a9} {a10} {a11}"
    M.push(3)
    M[0] = 5
    print "{M}"
    val b: [u8] = [1u8, 2u8]
    b.push(3u8)
    b[0] = 9u8
    print "{b}"
    val d: Dict<text, i64> = {"x": 1}
    d["y"] = 2
    d.set("z", 3)
    d.remove("x")
    print "{d.len()} {d["y"]} {d["z"]}"
    d.clear()
    print "{d.len()}"
"#;

const CONTENTS_AFTER: &str = "[1, 2, 3] [1, 2, 3] 2[1] [3, 1, 2] [2] [1, 2, 3] [] [3, 2] [7, 8] [5, 5] [1, 9]
[5, 2, 3]
[9, 2, 3]
2 2 3
0
";

#[test]
fn the_contents_of_a_val_list_and_dictionary_may_change_in_both_lanes() {
    for mode in ["interpreter", "jit"] {
        let (code, text) = run(mode, CONTENTS);
        assert!(text.contains(CONTENTS_AFTER), "{mode}:\n{text}");
        assert!(!text.contains("jit-fallback"), "{mode}:\n{text}");
        assert_eq!(code, Some(0), "{mode}");
    }
}

#[test]
fn a_val_list_and_dictionary_get_no_new_value_in_either_lane() {
    for (decl, value) in [("a: [i64] = [1, 2]", "[3]"), ("a: Dict<text, i64> = {\"x\": 1}", "{\"y\": 2}")] {
        let source = format!("fn main():\n    val {decl}\n    a = {value}\n    print \"len {{a.len()}}\"\n");
        for mode in ["interpreter", "jit"] {
            let (code, text) = run(mode, &source);
            assert!(!text.contains("len "), "{mode} {decl} ran:\n{text}");
            assert_ne!(code, Some(0), "{mode} {decl}");
        }
    }
}

#[test]
fn a_var_array_and_a_class_with_its_own_pop_stay_allowed() {
    let source = r#"class Stack:
    items: [i64]
    fn pop() -> i64:
        7
    fn clear() -> i64:
        8

fn main():
    var a: [i64] = [1, 2]
    val p = a.pop()
    val s = Stack(items: [1])
    print "var {p ?? 0} {a.len()} class {s.pop()} {s.clear()}"
"#;
    for mode in ["interpreter", "jit"] {
        let (code, text) = run(mode, source);
        assert!(text.contains("var 2 1 class 7 8"), "{mode}:\n{text}");
        assert!(!text.contains("jit-fallback"), "{mode}:\n{text}");
        assert_eq!(code, Some(0), "{mode}");
    }
}
