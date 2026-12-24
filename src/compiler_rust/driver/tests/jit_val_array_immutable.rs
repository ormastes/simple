//! The JIT refuses a mutating method on a `val` array, as the interpreter does.
//! doc/08_tracking/bug/db/seed_jit_accepts_pop_on_immutable_val_array_2026-12-24.sdn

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

#[test]
fn a_mutating_method_on_a_val_array_is_refused_in_both_lanes() {
    for call in [
        "a.pop()",
        "a.push(3)",
        "a.append(3)",
        "a.insert(0, 3)",
        "a.remove(0)",
        "a.extend([3])",
        "a.clear()",
        "a.set(0, 3)",
    ] {
        let method = &call[2..call.find('(').unwrap()];
        let source = format!("fn main():\n    val a: [i64] = [1, 2]\n    {call}\n    print \"len {{a.len()}}\"\n");
        for mode in ["interpreter", "jit"] {
            let (code, text) = run(mode, &source);
            let message = format!("cannot call mutating method '{method}' on immutable array 'a'");
            assert!(text.contains(&message), "{mode} {call}:\n{text}");
            assert!(!text.contains("len "), "{mode} {call} ran:\n{text}");
            assert_ne!(code, Some(0), "{mode} {call}");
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
