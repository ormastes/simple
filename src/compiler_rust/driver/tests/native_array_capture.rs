//! Hosted seed AOT uses the core-C runtime's private array copies.
use std::path::Path;
use std::process::Command;

#[test]
fn hosted_c_runtime_preserves_captured_arrays_and_releases_iteration_copies() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let dir = tempfile::tempdir().expect("native fixture directory");
    let main = dir.path().join("main.spl");
    std::fs::write(
        &main,
        r#"@extern("runtime", "rt_heap_registry_count")
fn live_objects() -> i64

fn save_length(items: [i64]) -> fn() -> i64:
    \: items.len()

fn main() -> i64:
    var a = [7, 11]
    val read = \: a[0]
    a[0] = 9
    val write = \: a.push(5).len()
    print read()
    print write()
    print write()
    print a.len()
    var total = 0
    var i = 0
    val before = live_objects()
    while i < 256:
        val previous = \: a[0]
        a[0] = i
        total = total + previous() + write()
        i = i + 1
    val after = live_objects()
    print total
    print after - before
    var items = [7, 11]
    val older = save_length(items)
    items.push(5)
    val newer = save_length(items)
    items.push(8)
    print older()
    print newer()
    print items.len()
    0
"#,
    )
    .unwrap();
    let executable = dir.path().join("capture");
    let built = Command::new(env!("CARGO_BIN_EXE_simple"))
        .current_dir(repo)
        .env("SIMPLE_NATIVE_BUILD_RUST", "1")
        .args([
            "native-build",
            "--runtime-bundle",
            "core-c-bootstrap",
            "--threads",
            "1",
            "--source",
        ])
        .arg(dir.path())
        .arg("--entry")
        .arg(&main)
        .arg("--cache-dir")
        .arg(dir.path().join("cache"))
        .arg("--output")
        .arg(&executable)
        .output()
        .expect("run native-build");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let result = Command::new(executable).output().expect("run native fixture");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    // 9 followed by 0..254 as saved values, plus 256 calls returning 3.
    assert_eq!(
        String::from_utf8(result.stdout).unwrap().lines().collect::<Vec<_>>(),
        ["7", "3", "3", "2", "33162", "0", "2", "3", "4"]
    );
}
