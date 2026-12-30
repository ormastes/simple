//! TODO 1384 Wave 9: Native AOT compiled-binary Option/Result ownership
//! parity and bounded-RSS verification against `runtime_native.c`
//! (`core-c-bootstrap`).

use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use std::path::PathBuf;
use std::sync::Mutex;

struct BootstrapEnvironment(Vec<(&'static str, Option<std::ffi::OsString>)>);

impl BootstrapEnvironment {
    fn enter() -> Self {
        let previous = ["SIMPLE_BOOTSTRAP", "SIMPLE_NO_STUB_FALLBACK"]
            .into_iter()
            .map(|name| {
                let value = std::env::var_os(name);
                std::env::set_var(name, "1");
                (name, value)
            })
            .collect();
        Self(previous)
    }
}

impl Drop for BootstrapEnvironment {
    fn drop(&mut self) {
        for (name, previous) in &self.0 {
            match previous {
                Some(value) => std::env::set_var(name, value),
                None => std::env::remove_var(name),
            }
        }
    }
}

static ENV_LOCK: Mutex<()> = Mutex::new(());

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn build_native(backend: &str, source: &str) -> (tempfile::TempDir, PathBuf) {
    let repo = repo_root();
    let temporary = tempfile::tempdir().expect("tempdir");
    let entry = temporary.path().join("main.spl");
    std::fs::write(&entry, source).expect("write main.spl");
    let executable = temporary
        .path()
        .join(if cfg!(windows) { "probe.exe" } else { "probe" });
    let _environment = BootstrapEnvironment::enter();
    let result = NativeProjectBuilder::new(repo, executable.clone())
        .config(NativeBuildConfig {
            backend: backend.to_string(),
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temporary.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(temporary.path().to_path_buf())
        .entry_file(entry)
        .build()
        .unwrap_or_else(|e| panic!("{backend}: native build must succeed: {e:?}"));
    assert_eq!(result.failed, 0, "{backend}: failed units");
    (temporary, executable)
}

fn run_native_with_rss(backend: &str, label: &str, source: &str, expected_stdout: &str) -> u64 {
    let _guard = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (temporary, executable) = build_native(backend, source);
    let rss_file = temporary.path().join("rss_kib.txt");

    let run = if cfg!(target_os = "macos") && std::path::Path::new("/usr/bin/time").exists() {
        std::process::Command::new("/usr/bin/time")
            .arg("-l")
            .arg(&executable)
            .output()
            .expect("run compiled binary via macOS /usr/bin/time -l")
    } else if std::path::Path::new("/usr/bin/time").exists() {
        std::process::Command::new("/usr/bin/time")
            .arg("-f")
            .arg("%M")
            .arg("-o")
            .arg(&rss_file)
            .arg(&executable)
            .output()
            .expect("run compiled binary via /usr/bin/time")
    } else {
        std::process::Command::new(&executable)
            .output()
            .expect("run compiled binary")
    };

    assert!(
        run.status.success(),
        "{backend} {label}: status={} stdout={} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        expected_stdout,
        "{backend} {label}: stdout mismatch"
    );

    if cfg!(target_os = "macos") {
        let stderr = String::from_utf8_lossy(&run.stderr);
        stderr
            .lines()
            .find_map(|line| {
                let trimmed = line.trim();
                if trimmed.ends_with("maximum resident set size") {
                    trimmed
                        .split_whitespace()
                        .next()
                        .and_then(|n| n.parse::<u64>().ok())
                        .map(|bytes| bytes / 1024)
                } else {
                    None
                }
            })
            .unwrap_or(0)
    } else {
        std::fs::read_to_string(&rss_file)
            .ok()
            .and_then(|text| text.trim().parse::<u64>().ok())
            .unwrap_or(0)
    }
}

fn wide_scalar_option_source(iters: usize) -> String {
    format!(
        r#"fn step_wide_i64_resets(i: i64) -> i64:
    var opt: Option<i64> = Some((1 << 62) + i)
    var acc: i64 = 0
    if val v = opt:
        acc = acc + (v - (1 << 62))
    opt = None
    if opt.is_none():
        acc = acc + 1
    opt = Some((1 << 62) + i + 1)
    acc = acc + ((opt ?? 0) - (1 << 62))
    opt = Option.None
    acc

fn step_wide_u64(i: i64) -> i64:
    var opt: Option<u64> = Some(((1 as u64) << 62) + (i as u64))
    var acc: i64 = 0
    match opt:
        case Some(v):
            acc = acc + ((v - ((1 as u64) << 62)) as i64)
        case None:
            acc = acc + 0
    opt = None
    opt = Some(((1 as u64) << 62) + (i as u64) + 2u64)
    while val v2 = opt:
        acc = acc + ((v2 - ((1 as u64) << 62)) as i64)
        opt = None
    acc

fn step_nullable_wide(i: i64) -> i64:
    var qopt: i64? = if (i % 2) == 0:
        Some((1 << 62) + i)
    else:
        nil
    val read = qopt ?? ((1 << 62) + 3)
    qopt = nil
    read - (1 << 62)

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    while i < {iters}:
        val k = i % 7
        total = total + step_wide_i64_resets(k) + step_wide_u64(k) + step_nullable_wide(k)
        i = i + 1
    print "{{total}}"
    0
"#
    )
}

fn wrapped_reassigned_source(iters: usize) -> String {
    format!(
        r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: 1, inner: Inner(v: 2))

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    var opt: Option<Memo> = None
    var res: Result<Memo, i64> = Result.Err(0)
    while i < {iters}:
        opt = if (i % 3) == 0:
            Some(make_memo(1))
        else:
            None
        if val m = opt:
            total = total + m.a + m.b + m.inner.v
        res = if (i % 2) == 0:
            Result.Ok(make_memo(2))
        else:
            Result.Err(1)
        total = total + match res:
            case Ok(rm): rm.a + rm.b + rm.inner.v
            case Err(e): e
        var drain: Option<Memo> = if (i % 4) == 0:
            Some(make_memo(1))
        else:
            None
        while val dm = drain:
            total = total + dm.a + dm.b
            drain = None
        i = i + 1
    print "{{total}}"
    0
"#
    )
}

/// Reads of an `Option` payload that must neither copy it nor keep the wrapper.
fn payload_read_source(iters: usize, read: &str) -> String {
    format!(
        r#"struct Memo:
    a: i64
    b: i64
    name: text

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: 1, name: "m")

fn main() -> i64:
    var i: i64 = 0
    var total: i64 = 0
    var opt: Option<Memo> = None
    while i < {iters}:
        opt = Some(make_memo(1))
{read}
        i = i + 1
    print "{{total}}"
    0
"#
    )
}

const PAYLOAD_READS: &[(&str, &str)] = &[
    (
        "is-some-unused",
        "        if opt.is_some():\n            total = total + 1",
    ),
    (
        "is-some-read",
        "        if opt.is_some():\n            total = total + opt.a",
    ),
    ("if-val", "        if val m = opt:\n            total = total + m.b"),
];

fn run_payload_read_bounded_rss(backend: &str) {
    let mut grew = Vec::new();
    for (label, read) in PAYLOAD_READS {
        let small = run_native_with_rss(
            backend,
            &format!("{label}-200k"),
            &payload_read_source(200_000, read),
            "200000",
        );
        let large = run_native_with_rss(
            backend,
            &format!("{label}-1m"),
            &payload_read_source(1_000_000, read),
            "1000000",
        );
        eprintln!("[{backend}] {label}: 200k={small} KiB, 1M={large} KiB");
        if small > 0 && large.saturating_sub(small) >= 16 * 1024 {
            grew.push((label, small, large));
        }
    }
    assert!(
        grew.is_empty(),
        "[{backend}] a payload read keeps memory (KiB at 200k, 1M): {grew:?}"
    );
}

#[test]
fn payload_read_bounded_rss_cranelift() {
    run_payload_read_bounded_rss("cranelift");
}

#[cfg(feature = "llvm")]
#[test]
fn payload_read_bounded_rss_llvm() {
    run_payload_read_bounded_rss("llvm");
}

const ESCAPED_OWNERS_SOURCE: &str = r#"extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

struct Holder:
    m: Memo

struct OptHolder:
    opt: Option<Memo>
    res: Result<Memo, i64>

var G_MEMO: Memo = Memo(a: 0, b: 0, inner: Inner(v: 0))
var G_OPT: Option<Memo> = None
var G_RES: Result<Memo, i64> = Result.Err(0)
var G_WIDE_OPT: Option<i64> = None
var STASH_MEMO: [Memo] = []
var STASH_OPT: [Option<Memo>] = []
var STASH_RES: [Result<Memo, i64>] = []
var STASH_HOLDER: [Holder] = []
var STASH_INNER: [Inner] = []

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn take_memo(m: Memo) -> i64:
    STASH_MEMO.push(m)
    m.a

fn ret_opt_memo(n: i64) -> Option<Memo>:
    val opt: Option<Memo> = Some(make_memo(n))
    opt

fn ret_res_memo(c: bool, n: i64) -> Result<Memo, i64>:
    if c:
        return Result.Ok(make_memo(n))
    Result.Err(-9)

fn ret_wide_opt(n: i64) -> Option<i64>:
    val opt: Option<i64> = Some((1 << 62) + n)
    opt

fn stash_opt_and_res(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    val res: Result<Memo, i64> = Result.Ok(make_memo(n + 1))
    G_OPT = opt
    G_RES = res
    STASH_OPT.push(opt)
    STASH_RES.push(res)
    val h = OptHolder(opt: opt, res: res)
    h.opt.unwrap().a + h.res.unwrap().b

fn stash_if_val_and_match(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    if val p = opt:
        G_MEMO = p
        STASH_MEMO.push(p)
        STASH_HOLDER.push(Holder(m: p))
    opt = None
    var res: Result<Memo, i64> = Result.Ok(make_memo(n + 2))
    match res:
        case Ok(p):
            val alias = p
            res = Result.Err(1)
            alias.a + alias.b + alias.inner.v
        case Err(e):
            e

fn neg_if_val_controls(n: i64) -> i64:
    var total: i64 = 0
    val opt1: Option<Memo> = Some(make_memo(n))
    if val p1 = opt1:
        total = total + take_memo(p1)
    val opt2: Option<Memo> = Some(make_memo(n + 1))
    if var p2 = opt2:
        p2 = make_memo(n + 5)
        total = total + p2.a
    val opt3: Option<Memo> = Some(make_memo(n + 2))
    match opt3:
        case Some(p3):
            val inn = p3.inner
            STASH_INNER.push(inn)
            total = total + inn.v
        case None:
            total = total + 0
    var opt4: Option<Memo> = Some(make_memo(n + 3))
    if val p4 = opt4:
        opt4 = None
        total = total + p4.a
    total

fn closure_captured_owners(n: i64) -> i64:
    var opt: Option<Memo> = Some(make_memo(n))
    var wopt: Option<i64> = Some((1 << 62) + n)
    var total: i64 = 0
    if val p = opt:
        val f = \: p.a + p.b + p.inner.v
        opt = None
        total = total + f()
    val g = \: (wopt.unwrap() - (1 << 62))
    wopt = None
    total = total + g()
    total

fn aliased_wide_owner(n: i64) -> i64:
    var a: Option<i64> = Some((1 << 62) + n)
    val b: Option<i64> = a
    G_WIDE_OPT = b
    a = None
    (b.unwrap() - (1 << 62)) + (G_WIDE_OPT.unwrap() - (1 << 62))

fn scope_change_wide_reset(n: i64) -> i64:
    var outer: Option<i64> = Some((1 << 62) + n)
    if not rt_transient_array_scope_begin():
        return -1000
    var inner: Option<i64> = Some((1 << 62) + n + 1)
    val v_inner = inner.unwrap() - (1 << 62)
    inner = None
    if not rt_transient_array_scope_end():
        return -1001
    val v_outer = outer.unwrap() - (1 << 62)
    outer = None
    v_inner + v_outer

fn main() -> i64:
    val r1 = ret_opt_memo(3)
    val r2 = ret_res_memo(true, 4)
    val r3 = ret_res_memo(false, 4)
    val r4 = ret_wide_opt(5)
    val s1 = stash_opt_and_res(6)
    val s2 = stash_if_val_and_match(7)
    val neg = neg_if_val_controls(10)
    val c1 = closure_captured_owners(8)
    val a1 = aliased_wide_owner(9)
    val sc = scope_change_wide_reset(11)
    val total = (r1.unwrap().a + r1.unwrap().b + r1.unwrap().inner.v)
        + (r2.unwrap().a + r2.unwrap().b + r2.unwrap().inner.v)
        + r3.unwrap_err()
        + (r4.unwrap() - (1 << 62))
        + s1
        + (G_OPT.unwrap().inner.v + G_RES.unwrap().a)
        + (STASH_OPT[0].unwrap().b + STASH_RES[0].unwrap().inner.v)
        + s2
        + (G_MEMO.a + STASH_MEMO[0].b + STASH_HOLDER[0].m.inner.v)
        + neg
        + (STASH_MEMO[1].b + STASH_INNER[0].v)
        + c1
        + a1
        + sc
    print "{total}"
    0
"#;

const SHADOWED_ENUM_ID_SOURCE: &str = r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

var SHADOW_STASH: [any] = []

fn rt_enum_id(v: any) -> i64:
    SHADOW_STASH.push(v)
    0

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn probe(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(m): m.a + m.b + m.inner.v
        case None: 0

fn main() -> i64:
    val x = probe(7)
    val saved = SHADOW_STASH[0].unwrap() as Memo
    val total = x + saved.a + saved.b + saved.inner.v
    print "{total}"
    0
"#;

const SHADOWED_ENUM_PAYLOAD_SOURCE: &str = r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

var SHADOW_STASH: [any] = []

fn rt_enum_payload(v: any) -> any:
    SHADOW_STASH.push(v)
    Memo(a: 100, b: 1, inner: Inner(v: 2))

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn probe(n: i64) -> i64:
    val opt: Option<Memo> = Some(make_memo(n))
    match opt:
        case Some(m): m.a + m.b + m.inner.v
        case None: 0

fn main() -> i64:
    val x = probe(7)
    val saved = SHADOW_STASH[0].unwrap() as Memo
    val total = x + saved.a + saved.b + saved.inner.v
    print "{total}"
    0
"#;

const SHADOWED_UNWRAP_OR_SELF_SOURCE: &str = r#"var SHADOW_STASH: [any] = []

fn rt_unwrap_or_self(v: any) -> any:
    SHADOW_STASH.push(v)
    v.unwrap()

fn probe(n: i64) -> i64:
    val opt: Option<i64> = Some((1 << 62) + n)
    (opt ?? 0) - (1 << 62)

fn main() -> i64:
    val x = probe(13)
    val saved = SHADOW_STASH[0].unwrap() - (1 << 62)
    val total = x + saved
    print "{total}"
    0
"#;

const SHADOWED_RELEASE_HELPERS_SOURCE: &str = r#"struct Inner:
    v: i64

struct Memo:
    a: i64
    b: i64
    inner: Inner

var SHADOW_OPT_COUNT: i64 = 0
var SHADOW_ENUM_COUNT: i64 = 0

fn rt_option_release_local(v: any) -> i64:
    SHADOW_OPT_COUNT = SHADOW_OPT_COUNT + 1
    0

fn rt_enum_release_fresh(v: any) -> i64:
    SHADOW_ENUM_COUNT = SHADOW_ENUM_COUNT + 1
    0

fn make_memo(n: i64) -> Memo:
    Memo(a: n, b: n + 1, inner: Inner(v: n + 2))

fn probe(n: i64) -> i64:
    var w: Option<i64> = Some((1 << 62) + n)
    val a = w.unwrap() - (1 << 62)
    w = None
    var mopt: Option<Memo> = Some(make_memo(n))
    var b: i64 = 0
    if val m = mopt:
        b = m.a + m.b + m.inner.v
    mopt = None
    a + b

fn main() -> i64:
    val x = probe(5)
    val total = x + SHADOW_OPT_COUNT + SHADOW_ENUM_COUNT
    print "{total}"
    0
"#;

fn expected_wide_checksum(iters: usize) -> i64 {
    // Per iteration with k = i % 7:
    // step_wide_i64_resets(k) = k + 1 + (k + 1) = 2*k + 2
    // step_wide_u64(k)        = k + (k + 2)     = 2*k + 2
    // step_nullable_wide(k)   = if k % 2 == 0 { k } else { 3 }
    let mut sum: i64 = 0;
    for i in 0..iters {
        let k = (i % 7) as i64;
        let nullable = if k % 2 == 0 { k } else { 3 };
        sum += 4 * k + 4 + nullable;
    }
    sum
}

fn expected_wrapped_checksum(iters: usize) -> i64 {
    let mut sum: i64 = 0;
    for i in 0..iters {
        if i % 3 == 0 {
            sum += 4;
        }
        if i % 2 == 0 {
            sum += 5;
        } else {
            sum += 1;
        }
        if i % 4 == 0 {
            sum += 2;
        }
    }
    sum
}

fn run_wide_scalar_bounded_rss(backend: &str) {
    let src_200k = wide_scalar_option_source(200_000);
    let src_1m = wide_scalar_option_source(1_000_000);
    let exp_200k = expected_wide_checksum(200_000).to_string();
    let exp_1m = expected_wide_checksum(1_000_000).to_string();

    let rss_200k = run_native_with_rss(backend, "wide-scalar-200k", &src_200k, &exp_200k);
    let rss_1m = run_native_with_rss(backend, "wide-scalar-1m", &src_1m, &exp_1m);
    eprintln!("[{backend}] wide scalar Option RSS: 200k={rss_200k} KiB, 1M={rss_1m} KiB");
    if rss_200k > 0 && rss_1m > 0 {
        let growth = rss_1m.saturating_sub(rss_200k);
        assert!(
            growth < 16 * 1024,
            "[{backend}] wide scalar Option RSS grew unboundedly: 200k={rss_200k} KiB -> 1M={rss_1m} KiB (delta={growth} KiB)"
        );
    }
}

fn run_wrapped_reassigned_bounded_rss(backend: &str) {
    let src_200k = wrapped_reassigned_source(200_000);
    let src_1m = wrapped_reassigned_source(1_000_000);
    let exp_200k = expected_wrapped_checksum(200_000).to_string();
    let exp_1m = expected_wrapped_checksum(1_000_000).to_string();

    let rss_200k = run_native_with_rss(backend, "wrapped-reassigned-200k", &src_200k, &exp_200k);
    let rss_1m = run_native_with_rss(backend, "wrapped-reassigned-1m", &src_1m, &exp_1m);
    eprintln!("[{backend}] wrapped reassigned Option/Result RSS: 200k={rss_200k} KiB, 1M={rss_1m} KiB");
    if rss_200k > 0 && rss_1m > 0 {
        let growth = rss_1m.saturating_sub(rss_200k);
        assert!(
            growth < 16 * 1024,
            "[{backend}] wrapped reassigned RSS grew unboundedly: 200k={rss_200k} KiB -> 1M={rss_1m} KiB (delta={growth} KiB)"
        );
    }
}

fn run_escaped_surviving_owners(backend: &str) {
    // r1: 3+4+5 = 12
    // r2: 4+5+6 = 15
    // r3: -9
    // r4: 5
    // s1: 6 + 8 = 14
    // G_OPT/G_RES: 8 + 7 = 15
    // STASH_OPT/STASH_RES: 7 + 9 = 16
    // s2: 9 + 10 + 11 = 30
    // G_MEMO/STASH_MEMO[0]/STASH_HOLDER[0]: 7 + 8 + 9 = 24
    // neg: 10 + (10+5) + (12+2) + 13 = 10 + 15 + 14 + 13 = 52
    // STASH_MEMO[1].b + STASH_INNER[0].v = 11 + 14 = 25
    // c1: (8+9+10) + 8 = 35
    // a1: 9 + 9 = 18
    // sc: 12 + 11 = 23
    // total = 12+15-9+5+14+15+16+30+24+52+25+35+18+23 = 275
    let rss_escaped = run_native_with_rss(backend, "escaped-owners", ESCAPED_OWNERS_SOURCE, "275");
    let rss_id = run_native_with_rss(backend, "shadowed-rt_enum_id", SHADOWED_ENUM_ID_SOURCE, "48");
    let rss_pay = run_native_with_rss(backend, "shadowed-rt_enum_payload", SHADOWED_ENUM_PAYLOAD_SOURCE, "127");
    let rss_uos = run_native_with_rss(backend, "shadowed-rt_unwrap_or_self", SHADOWED_UNWRAP_OR_SELF_SOURCE, "26");
    // probe(5) = 5 + (5+6+7) = 23; shadowing disables releases so both counts stay 0 -> 23
    let rss_rel = run_native_with_rss(backend, "shadowed-release-helpers", SHADOWED_RELEASE_HELPERS_SOURCE, "23");
    eprintln!(
        "[{backend}] escaped={rss_escaped} KiB, shadow_id={rss_id} KiB, shadow_pay={rss_pay} KiB, shadow_uos={rss_uos} KiB, shadow_rel={rss_rel} KiB"
    );
}

#[test]
fn wide_scalar_option_bounded_rss_cranelift() {
    run_wide_scalar_bounded_rss("cranelift");
}

#[cfg(feature = "llvm")]
#[test]
fn wide_scalar_option_bounded_rss_llvm() {
    run_wide_scalar_bounded_rss("llvm");
}

#[test]
fn wrapped_reassigned_bounded_rss_cranelift() {
    run_wrapped_reassigned_bounded_rss("cranelift");
}

#[cfg(feature = "llvm")]
#[test]
fn wrapped_reassigned_bounded_rss_llvm() {
    run_wrapped_reassigned_bounded_rss("llvm");
}

#[test]
fn escaped_surviving_owners_cranelift() {
    run_escaped_surviving_owners("cranelift");
}

#[cfg(feature = "llvm")]
#[test]
fn escaped_surviving_owners_llvm() {
    run_escaped_surviving_owners("llvm");
}

fn returned_and_local_option_source(iters: usize) -> String {
    format!(
        r#"var STASH_FLOAT: [f64?] = []
var G_FLOAT_ANY: any = 3.25
var G_FLOAT_OPT: f64? = Some(4.5)

fn wide(i: i64) -> i64?:
    if i < 0:
        return nil
    Some(i + (1 << 62))

fn mk_float_opt(i: i64) -> f64?:
    if i < 0:
        return nil
    Some(1.5 + (i as f64))

fn float_stashed(i: i64) -> f64?:
    val o: f64? = Some(1.5 + (i as f64))
    STASH_FLOAT.push(o)
    o

fn float_any_wrap() -> f64?:
    Some(G_FLOAT_ANY)

fn float_param(p: f64?) -> f64?:
    p

fn float_global() -> f64?:
    G_FLOAT_OPT

fn mk_list_opt(i: i64) -> [i64]?:
    if i < 0:
        return nil
    Some([i, i + 1, i + 2, i + 3])

fn main():
    var i: i64 = 0
    var hits: i64 = 0
    while i < {iters}:
        val o = wide(i)
        if o.is_some():
            hits = hits + 1
        val fo = mk_float_opt(i)
        if fo.is_some():
            hits = hits + 1
        val lo = mk_list_opt(i)
        if lo.is_some():
            hits = hits + 1
        val llo: [i64]? = Some([i, i + 1, i + 2, i + 3])
        if llo.is_some():
            hits = hits + 1
        i = i + 1
    val sf = float_stashed(10)
    val af = float_any_wrap()
    val pf = float_param(G_FLOAT_OPT)
    val gf = float_global()
    var extra: i64 = 0
    if sf.is_some() and af.is_some() and pf.is_some() and gf.is_some():
        extra = extra + 1
    val stashed = STASH_FLOAT[0]
    if (stashed ?? 0.0) == 11.5 and (G_FLOAT_ANY as f64) == 3.25:
        extra = extra + 1
    print "{{hits}} {{extra}}"
"#
    )
}

fn run_returned_and_local_option_bounded_rss(backend: &str) {
    let src_200k = returned_and_local_option_source(200_000);
    let src_1m = returned_and_local_option_source(1_000_000);
    let rss_200k = run_native_with_rss(backend, "returned-local-opt-200k", &src_200k, "800000 2");
    let rss_1m = run_native_with_rss(backend, "returned-local-opt-1m", &src_1m, "4000000 2");
    eprintln!("[{backend}] returned wide/float/list + local list Option RSS: 200k={rss_200k} KiB, 1M={rss_1m} KiB");
    if rss_200k > 0 && rss_1m > 0 {
        let growth = rss_1m.saturating_sub(rss_200k);
        assert!(
            growth < 16 * 1024,
            "[{backend}] returned/local Option RSS grew unboundedly: 200k={rss_200k} KiB -> 1M={rss_1m} KiB (delta={growth} KiB)"
        );
    }
}

#[test]
fn returned_wide_float_and_local_list_option_bounded_rss_cranelift() {
    run_returned_and_local_option_bounded_rss("cranelift");
}

#[cfg(feature = "llvm")]
#[test]
fn returned_wide_float_and_local_list_option_bounded_rss_llvm() {
    run_returned_and_local_option_bounded_rss("llvm");
}

/// Live native `simple_core` behavioral harness (`crit_native_simple_core_harness`):
/// compiles `src/runtime/simple_core/core_enum.spl` and `core_values.spl` into
/// native archives (`no_mangle`, `emit_archive`), links them against a minimal C
/// driver (no `runtime_native.c`), and verifies exact allocation reclamation,
/// RC-root preservation, active/paused transient-scope refusal, and flat RSS
/// across 200,000 wide-integer and float Option allocations.
#[cfg(unix)]
#[test]
fn simple_core_native_wide_and_float_option_flat_rss() {
    let _guard = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let repo = repo_root();
    let simple_core_dir = repo.join("src/runtime/simple_core");
    let temporary = tempfile::tempdir().expect("tempdir");
    let _environment = BootstrapEnvironment::enter();

    let build_archive = |name: &str, entry_file: &str| -> PathBuf {
        let out = temporary.path().join(format!("{name}.a"));
        let res = NativeProjectBuilder::new(repo.clone(), out.clone())
            .config(NativeBuildConfig {
                backend: "cranelift".to_string(),
                runtime_bundle: "core-c-bootstrap".to_string(),
                entry_closure: true,
                no_mangle: true,
                emit_archive: true,
                parallel: false,
                num_threads: Some(1),
                cache_dir: Some(temporary.path().join(format!("cache-{name}"))),
                ..NativeBuildConfig::default()
            })
            .source_dir(simple_core_dir.clone())
            .entry_file(simple_core_dir.join(entry_file))
            .build()
            .unwrap_or_else(|e| panic!("simple_core {entry_file} archive build failed: {e:?}"));
        assert_eq!(res.failed, 0, "simple_core {entry_file} failed units");
        out
    };

    let enum_a = build_archive("core_enum", "core_enum.spl");
    let values_a = build_archive("core_values", "core_values.spl");

    let unpack_objs = |archive: &PathBuf, sub: &str| -> Vec<PathBuf> {
        let dir = temporary.path().join(sub);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let status = std::process::Command::new("ar")
            .arg("x")
            .arg(archive)
            .current_dir(&dir)
            .status()
            .expect("ar x");
        assert!(status.success(), "ar x {archive:?} failed");
        std::fs::read_dir(&dir)
            .expect("read_dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| {
                p.extension().and_then(|s| s.to_str()) == Some("o")
                    && p.file_name().and_then(|s| s.to_str()) != Some("_init_all.o")
            })
            .collect()
    };

    let mut objs = unpack_objs(&enum_a, "obj_enum");
    objs.extend(unpack_objs(&values_a, "obj_values"));
    assert!(!objs.is_empty(), "expected extracted simple_core object files");

    let probe_c = temporary.path().join("simple_core_option_probe.c");
    std::fs::write(
        &probe_c,
        r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>

extern int64_t rt_value_int(int64_t v);
extern int64_t rt_value_as_int(int64_t v);
extern int64_t rt_value_u64(int64_t bits);
extern int64_t rt_value_as_u64(int64_t v);
extern int64_t rt_enum_new(int32_t id, int32_t disc, int64_t payload);
extern int64_t rt_option_release_local(int64_t value);
extern int64_t rt_option_float_tag(int64_t value);
extern int64_t rt_option_float_bits(int64_t value);
extern int64_t rt_option_float_pack(int64_t cached, int64_t tag, double value);
extern int64_t rt_float_option_release_word(int64_t value);
extern int64_t core_enum_mark_rc_rooted_v1(int64_t value);
extern int64_t core_enum_release_rc_root_v1(int64_t value);
extern int64_t core_values_mark_rc_rooted_v1(int64_t value);
extern int64_t core_values_release_rc_root_v1(int64_t value);

static int64_t g_scope_state = 0;

void rt_free(void *ptr) {
    free(ptr);
}

int64_t spl_load_i64(int64_t ptr, int64_t offset) {
    int64_t v = 0;
    memcpy(&v, (const char *)(uintptr_t)(ptr + offset), sizeof(v));
    return v;
}
int64_t spl_load_u8(int64_t ptr, int64_t offset) {
    return (int64_t)(*(const uint8_t *)(uintptr_t)(ptr + offset));
}
void spl_store_i64(int64_t ptr, int64_t offset, int64_t value) {
    memcpy((char *)(uintptr_t)(ptr + offset), &value, sizeof(value));
}
void spl_store_u8(int64_t ptr, int64_t offset, int64_t value) {
    *(uint8_t *)(uintptr_t)(ptr + offset) = (uint8_t)(value & 0xff);
}
int64_t spl_f64_to_bits(double value) {
    int64_t bits = 0;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}
double spl_bits_to_f64(int64_t bits) {
    double v = 0.0;
    memcpy(&v, &bits, sizeof(v));
    return v;
}
int64_t rt_simple_core_transient_note(int64_t ptr, int64_t kind) {
    (void)ptr; (void)kind;
    return 0;
}
int64_t rt_allocation_owner_identity_v1(void) { return 0; }
int64_t rt_transient_array_scope_state_v1(void) { return g_scope_state; }
int64_t snapshot_owner_record(int64_t owner, int64_t value, int64_t kind) {
    (void)owner; (void)value; (void)kind;
    return 0;
}
int core_runtime_metadata_lock_ready_v1(void) { return 0; }
int core_runtime_metadata_lock_v1(int64_t s) { (void)s; return 1; }
int core_runtime_metadata_unlock_v1(int64_t s) { (void)s; return 1; }
int core_runtime_allocation_generation_ready_v1(void) { return 0; }
int64_t core_runtime_allocation_generation_register_v1(int64_t a) { (void)a; return 0; }
int64_t core_runtime_allocation_generation_live_v1(int64_t a) { (void)a; return 0; }
int core_runtime_allocation_generation_matches_locked_v1(int64_t a, int64_t e) { (void)a; (void)e; return 0; }
int64_t core_runtime_allocation_generation_claim_v1(int64_t a, int64_t e) { (void)a; (void)e; return 0; }
int core_runtime_allocation_generation_cancel_v1(int64_t a, int64_t c) { (void)a; (void)c; return 0; }
int core_runtime_allocation_generation_finish_v1(int64_t a, int64_t c) { (void)a; (void)c; return 0; }

static long maxrss_kib(void) {
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) != 0) return 0;
#ifdef __APPLE__
    return ru.ru_maxrss / 1024;
#else
    return ru.ru_maxrss;
#endif
}

int main(void) {
    const int64_t N = 200000;
    const int64_t WIDE_BASE = (int64_t)1 << 62;

    /* Warm up internal registries once before measuring RSS */
    for (int64_t i = 0; i < 4096; i++) {
        int64_t wb = rt_value_int(WIDE_BASE + i);
        int64_t opt = rt_enum_new(1, 0, wb);
        if (rt_option_release_local(opt) != 1) { fprintf(stderr, "FAIL warmup wide\n"); return 1; }
        int64_t fopt = rt_option_float_pack(0, 1, 1.5 + (double)i);
        if (rt_float_option_release_word(fopt) != 1) { fprintf(stderr, "FAIL warmup float\n"); return 2; }
    }
    long r0 = maxrss_kib();

    /* 1. 200,000 wide i64 Option boxes */
    for (int64_t i = 0; i < N; i++) {
        int64_t expected = WIDE_BASE + i;
        int64_t wb = rt_value_int(expected);
        if (rt_value_as_int(wb) != expected) { fprintf(stderr, "FAIL wide i64 val\n"); return 3; }
        int64_t opt = rt_enum_new(1, 0, wb);
        if (rt_option_release_local(opt) != 1) { fprintf(stderr, "FAIL wide i64 release\n"); return 4; }
        if (rt_option_release_local(opt) != 0) { fprintf(stderr, "FAIL wide i64 double-free\n"); return 5; }
    }
    long r1 = maxrss_kib();

    /* 2. 200,000 wide u64 Option boxes */
    for (int64_t i = 0; i < N; i++) {
        int64_t expected = WIDE_BASE + i + 7;
        int64_t ub = rt_value_u64(expected);
        if (rt_value_as_u64(ub) != expected) { fprintf(stderr, "FAIL wide u64 val\n"); return 6; }
        int64_t opt = rt_enum_new(1, 0, ub);
        if (rt_option_release_local(opt) != 1) { fprintf(stderr, "FAIL wide u64 release\n"); return 7; }
        if (rt_option_release_local(opt) != 0) { fprintf(stderr, "FAIL wide u64 double-free\n"); return 8; }
    }
    long r2 = maxrss_kib();

    /* 3. 200,000 raw-f64 Option boxes (tag=1) + boxed-float Options (tag=3) + HeapFloat (tag=2) */
    for (int64_t i = 0; i < N; i++) {
        double d = 1.25 + (double)i;
        int64_t f1 = rt_option_float_pack(0, 1, d);
        if (rt_option_float_tag(f1) != 1 || rt_option_float_bits(f1) != spl_f64_to_bits(d)) {
            fprintf(stderr, "FAIL float tag1\n"); return 9;
        }
        if (rt_float_option_release_word(f1) != 1) { fprintf(stderr, "FAIL float tag1 release\n"); return 10; }
        if (rt_float_option_release_word(f1) != 0) { fprintf(stderr, "FAIL float tag1 double-free\n"); return 11; }

        int64_t f3 = rt_option_float_pack(0, 3, d);
        if (rt_float_option_release_word(f3) != 1) { fprintf(stderr, "FAIL float tag3 release\n"); return 12; }

        int64_t f2 = rt_option_float_pack(0, 2, d);
        if (rt_float_option_release_word(f2) != 1) { fprintf(stderr, "FAIL float tag2 release\n"); return 13; }
    }
    long r3 = maxrss_kib();

    /* 4. RC-rooted preservation + explicit RC-root release */
    int64_t rwb = rt_value_int(WIDE_BASE + 12345);
    int64_t ropt = rt_enum_new(1, 0, rwb);
    if (core_enum_mark_rc_rooted_v1(ropt) != 1) { fprintf(stderr, "FAIL mark rc enum\n"); return 14; }
    if (rt_option_release_local(ropt) != 0) { fprintf(stderr, "FAIL rooted enum freed early\n"); return 15; }
    if (core_enum_release_rc_root_v1(ropt) != 1) { fprintf(stderr, "FAIL release rc enum\n"); return 16; }

    int64_t rval = rt_value_int(WIDE_BASE + 54321);
    if (core_values_mark_rc_rooted_v1(rval) != 1) { fprintf(stderr, "FAIL mark rc value\n"); return 17; }
    int64_t ropt2 = rt_enum_new(1, 0, rval);
    if (rt_option_release_local(ropt2) != 1) { fprintf(stderr, "FAIL unrooted wrapper over rooted value\n"); return 18; }
    if (rt_value_as_int(rval) != WIDE_BASE + 54321) { fprintf(stderr, "FAIL rooted value corrupted\n"); return 19; }
    if (core_values_release_rc_root_v1(rval) != 1) { fprintf(stderr, "FAIL release rc value\n"); return 20; }

    /* 5. Active/paused transient-scope refusal on rt_float_option_release_word */
    int64_t sf = rt_option_float_pack(0, 1, 9.5);
    g_scope_state = 1;
    if (rt_float_option_release_word(sf) != 0) { fprintf(stderr, "FAIL active scope refused\n"); return 21; }
    g_scope_state = 2;
    if (rt_float_option_release_word(sf) != 0) { fprintf(stderr, "FAIL paused scope refused\n"); return 22; }
    g_scope_state = 0;
    if (rt_float_option_release_word(sf) != 1) { fprintf(stderr, "FAIL unscoped float release\n"); return 23; }

    long delta = r3 - r0;
    printf("PASS simple_core_native r0=%ld r1=%ld r2=%ld r3=%ld delta=%ld\n", r0, r1, r2, r3, delta);
    if (delta > 16384) {
        fprintf(stderr, "FAIL RSS grew by %ld KiB\n", delta);
        return 24;
    }
    return 0;
}
"#,
    )
    .expect("write probe C");

    let probe_bin = temporary.path().join("simple_core_option_probe");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let mut cmd = std::process::Command::new(&cc);
    cmd.arg("-O1").arg("-w").arg(&probe_c);
    for obj in &objs {
        cmd.arg(obj);
    }
    cmd.arg("-lm").arg("-lpthread");
    if cfg!(target_os = "linux") {
        cmd.arg("-ldl");
    }
    cmd.arg("-o").arg(&probe_bin);
    let link = cmd.output().expect("link simple_core probe");
    assert!(
        link.status.success(),
        "simple_core probe link failed: stdout={} stderr={}",
        String::from_utf8_lossy(&link.stdout),
        String::from_utf8_lossy(&link.stderr)
    );

    let run = std::process::Command::new(&probe_bin)
        .output()
        .expect("run simple_core probe");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "simple_core probe failed: status={} stdout={} stderr={}",
        run.status,
        stdout,
        stderr
    );
    assert!(
        stdout.contains("PASS simple_core_native"),
        "unexpected simple_core probe output: {stdout}"
    );
    eprintln!("{}", stdout.trim());
}
