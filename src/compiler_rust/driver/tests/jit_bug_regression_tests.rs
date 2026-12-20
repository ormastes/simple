//! End-to-end JIT regressions through `ExecCore` for P2 seed/JIT bugs:
//! - `some_empty_text_presence_differs_interp_vs_jit_2026-11-06`
//! - `jit_lane_ignores_block_local_enum_statics_2026-12-04`
//! - `jit_pattern_same_name_class_identity_unchecked_2026_11_27`

use simple_driver::exec_core::{ExecCore, ExecutionMode};
use std::sync::Mutex;

static JIT_ENV_GUARD: Mutex<()> = Mutex::new(());

fn run_jit_entry(path: &std::path::Path, strict: bool) -> Result<i32, String> {
    let _guard = JIT_ENV_GUARD.lock().unwrap_or_else(|e| e.into_inner());
    let prev = std::env::var_os("SIMPLE_JIT_STRICT");
    if strict {
        std::env::set_var("SIMPLE_JIT_STRICT", "1");
    } else {
        std::env::remove_var("SIMPLE_JIT_STRICT");
    }
    let mut core = ExecCore::new();
    core.set_execution_mode(ExecutionMode::Jit);
    let res = core.run_file_with_args(path, vec![]);
    match prev {
        Some(v) => std::env::set_var("SIMPLE_JIT_STRICT", v),
        None => std::env::remove_var("SIMPLE_JIT_STRICT"),
    }
    res
}

#[test]
fn jit_some_empty_text_and_result_presence_match_interpreter() {
    let dir = tempfile::tempdir().expect("tempdir");
    let entry = dir.path().join("dotq_main.spl");
    std::fs::write(
        &entry,
        "\
fn mk_some_empty() -> text?:
    Some(\"\")

fn mk_ok_empty() -> Result<text, text>:
    Ok(\"\")

fn mk_ok_nonempty() -> Result<text, text>:
    Ok(\"hi\")

fn mk_err() -> Result<text, text>:
    Err(\"no\")

fn main() -> i64:
    val some_cond = if mk_some_empty().?: 1 else: 0
    val some_val = if (mk_some_empty() ?? \"fb\") == \"\": 1 else: 0
    val bare_empty: text? = \"\"
    val bare_cond = if bare_empty.?: 1 else: 0
    val ok_empty_cond = if mk_ok_empty().?: 1 else: 0
    val ok_nonempty_cond = if mk_ok_nonempty().?: 1 else: 0
    val err_cond = if mk_err().?: 1 else: 0
    some_cond * 100000 + some_val * 10000 + bare_cond * 1000 + ok_empty_cond * 100 + ok_nonempty_cond * 10 + err_cond
",
    )
    .unwrap();
    let rc = run_jit_entry(&entry, true);
    assert_eq!(
        rc,
        Ok(110010),
        "Some(\"\") must be present, bare \"\"/Ok(\"\")/Err must be absent, Ok(\"hi\") present"
    );
}

#[test]
fn block_local_enum_statics_demote_jit_to_interpreter() {
    let dir = tempfile::tempdir().expect("tempdir");
    let entry = dir.path().join("main.spl");
    std::fs::write(
        &entry,
        "\
enum Opt:
    Yes
    No
    static fn make() -> i64:
        7000

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn make() -> i64:
            Opt.c() + 10
    var r = Opt.make()
    if true:
        enum Opt:
            A
            B
            static fn c() -> i64:
                2
            static fn make() -> i64:
                Opt.c() + 20
        r = r * 100 + Opt.make()
    r * 100 + Opt.make()

fn main() -> i64:
    local()
",
    )
    .unwrap();
    let rc = run_jit_entry(&entry, false);
    assert_eq!(
        rc,
        Ok(112211),
        "block-local enum statics must return 112211 instead of 70707000"
    );
}

#[test]
fn jit_struct_patterns_enforce_same_name_class_owner_identity() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("qa.spl"),
        "\
pub class P:
    x: i64

pub fn qa_make() -> P:
    P(x: 3)

pub fn qa_any(p: any) -> i64:
    match p:
        case P { x }:
            x
        case _:
            9
",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("qb.spl"),
        "\
pub class P:
    x: i64

pub fn qb_make() -> P:
    P(x: 5)
",
    )
    .unwrap();
    let alias_entry = dir.path().join("alias_main.spl");
    std::fs::write(
        &alias_entry,
        "\
use qa.{P, qa_make, qa_any}
use qb.{P as Q, qb_make}

fn mp(p: any) -> i64:
    match p:
        case P { x }:
            x
        case _:
            7

fn mq(p: any) -> i64:
    match p:
        case Q { x }:
            x
        case _:
            8

fn main() -> i64:
    mp(qa_make()) * 10000 + mp(qb_make()) * 1000 + mq(qa_make()) * 100 + mq(qb_make()) * 10 + qa_any(qb_make())
",
    )
    .unwrap();

    let noimport_entry = dir.path().join("noimport_main.spl");
    std::fs::write(
        &noimport_entry,
        "\
use qa.{qa_make}
use qb.{qb_make}

fn m_noi(p: any) -> i64:
    match p:
        case P { x }:
            x
        case _:
            4

fn main() -> i64:
    m_noi(qa_make()) * 10 + m_noi(qb_make())
",
    )
    .unwrap();

    let rc_alias = run_jit_entry(&alias_entry, true);
    let rc_noimport = run_jit_entry(&noimport_entry, true);
    assert_eq!(
        rc_alias,
        Ok(37859),
        "alias/owner match must accept own owner and reject foreign owner"
    );
    assert_eq!(
        rc_noimport,
        Ok(44),
        "unimported colliding struct pattern must fail closed"
    );
}
