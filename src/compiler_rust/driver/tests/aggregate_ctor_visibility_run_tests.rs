//! REQ-MDSOC-MEMBER-VIS-001 in the seed lane: a class with a non-`pub` field
//! is sealed, so only its own module (and test files) may construct it. The
//! tests drive the real `simple` binary through `run` (Cranelift JIT and the
//! tree-walk interpreter) and `compile`, from fixture modules whose paths
//! carry no `test` component (the `/test/` exemption must not apply).
//!
//! `SIMPLE_CTOR_VIS_TEST_SEED=<path>` points them at another seed binary
//! (used to record the red run against the deployed seed).
//!
//! bug: doc/08_tracking/bug/member_visibility_enforcement_not_wired_into_hir_2026-10-26.md

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const DENIED: &str = "aggregate constructor `Vault` is not visible from this module";

const PROVIDER: &str = "pub class Vault:
    secret: i64

    static fn sealed_new(s: i64) -> Vault:
        Vault(secret: s)

val DEFAULT_VAULT = Vault(secret: 3)

pub fn default_vault() -> Vault:
    DEFAULT_VAULT

pub fn peek(v: Vault) -> i64:
    v.secret

pub fn peek_or(v: Vault = Vault(secret: 8)) -> i64:
    v.secret
";

const SIBLING: &str = "use vault.provider.{Vault}

pub fn rebuild() -> Vault:
    Vault(secret: 9)
";

fn seed() -> PathBuf {
    std::env::var_os("SIMPLE_CTOR_VIS_TEST_SEED")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_simple")))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().expect("repo root")
}

/// A fixture project `<tmp>/ctor_vis_<pid>_<tag>/src/{vault,app}`.
fn project(tag: &str, app: &str) -> (PathBuf, PathBuf) {
    let dir = std::env::temp_dir().join(format!("ctor_vis_{}_{tag}", std::process::id()));
    assert!(!dir.to_string_lossy().contains("/test/"), "fixture must not sit under a test path: {}", dir.display());
    std::fs::create_dir_all(dir.join("src/vault")).expect("vault dir");
    std::fs::create_dir_all(dir.join("src/app")).expect("app dir");
    std::fs::write(dir.join("src/vault/provider.spl"), PROVIDER).expect("provider");
    std::fs::write(dir.join("src/vault/sibling.spl"), SIBLING).expect("sibling");
    let main = dir.join("src/app/main.spl");
    std::fs::write(&main, app).expect("app");
    (dir, main)
}

fn command(cwd: &Path) -> Command {
    let mut command = Command::new(seed());
    command
        .current_dir(cwd)
        .env("SIMPLE_RUST_SEED_WARNING", "0")
        .env_remove("SIMPLE_EXECUTION_MODE")
        .env_remove("SIMPLE_HIR_ENFORCE_MEMBER_VISIBILITY")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

fn run(cwd: &Path, main: &Path, interpret: bool) -> Output {
    let mut command = command(cwd);
    command.arg("run").arg(main);
    if interpret {
        command.env("SIMPLE_EXECUTION_MODE", "interpret");
    }
    command.output().expect("spawn seed")
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// `compile_message`: the refusal `compile` must print; `None` when a
/// different compile-time rule refuses the program first (it must still fail
/// and produce no artifact).
fn assert_denied_in_every_lane(tag: &str, app: &str, message: &str, compile_message: Option<&str>) {
    let (dir, main) = project(tag, app);
    for interpret in [false, true] {
        let lane = if interpret { "interpreter" } else { "jit" };
        let out = run(&dir, &main, interpret);
        let all = text(&out);
        assert!(!out.status.success(), "{tag} {lane}: forged construction ran:\n{all}");
        assert!(all.contains(message), "{tag} {lane}: want `{message}`:\n{all}");
        assert!(!all.contains("forged"), "{tag} {lane}: forged value printed:\n{all}");
    }
    let artifact = dir.join("forged.bin");
    let out = command(&dir).arg("compile").arg(&main).arg("-o").arg(&artifact).output().expect("spawn seed");
    let all = text(&out);
    assert!(!out.status.success(), "{tag} compile: forged program compiled:\n{all}");
    if let Some(message) = compile_message {
        assert!(all.contains(message), "{tag} compile: want `{message}`:\n{all}");
    }
    assert!(!artifact.exists(), "{tag} compile: produced {}:\n{all}", artifact.display());
}

fn assert_allowed_in_every_lane(tag: &str, app: &str, want: &str) {
    let (dir, main) = project(tag, app);
    for interpret in [false, true] {
        let lane = if interpret { "interpreter" } else { "jit" };
        let out = run(&dir, &main, interpret);
        let all = text(&out);
        assert!(out.status.success(), "{tag} {lane}: legitimate construction refused:\n{all}");
        assert!(all.contains(want), "{tag} {lane}: want `{want}`:\n{all}");
    }
}

#[test]
fn call_syntax_construction_of_private_state_is_refused() {
    assert_denied_in_every_lane(
        "call",
        "use vault.provider.{Vault, peek}\n\nfn main():\n    val v = Vault(secret: 42)\n    print(\"forged {peek(v)}\")\n",
        DENIED,
        Some(DENIED),
    );
}

#[test]
fn brace_literal_construction_of_private_state_is_refused() {
    assert_denied_in_every_lane(
        "brace",
        "use vault.provider.{Vault, peek}\n\nfn main():\n    val v = Vault { secret: 42 }\n    print(\"forged {peek(v)}\")\n",
        DENIED,
        Some(DENIED),
    );
}

#[test]
fn aliased_import_construction_is_refused() {
    let (dir, main) = project(
        "alias",
        "use vault.provider.{Vault as Safe, peek}\n\nfn main():\n    val v = Safe(secret: 42)\n    print(\"forged {peek(v)}\")\n",
    );
    for interpret in [false, true] {
        let out = run(&dir, &main, interpret);
        let all = text(&out);
        assert!(!out.status.success(), "alias interpret={interpret}: forged construction ran:\n{all}");
        assert!(!all.contains("forged"), "alias interpret={interpret}: forged value printed:\n{all}");
        // The interpreter lane cannot call an aliased class import at all
        // (`function `Safe` not found`, same on the pre-change seed); the JIT
        // lane lowers it and must refuse it by visibility.
        if !interpret {
            assert!(all.contains(DENIED), "alias jit:\n{all}");
        }
    }
}

#[test]
fn a_callers_parameter_default_is_judged_as_the_caller() {
    assert_denied_in_every_lane(
        "caller_default",
        "use vault.provider.{Vault, peek}\n\nfn forge(v: Vault = Vault(secret: 42)) -> Vault:\n    v\n\nfn main():\n    print(\"forged {peek(forge())}\")\n",
        DENIED,
        // `compile` refuses an omitted non-literal default first (pre-existing rule).
        None,
    );
}

#[test]
fn a_sibling_module_in_the_declaring_directory_is_not_a_friend() {
    let (dir, main) = project(
        "sibling",
        "use vault.sibling.{rebuild}\nuse vault.provider.{peek}\n\nfn main():\n    print(\"forged {peek(rebuild())}\")\n",
    );
    for interpret in [false, true] {
        let out = run(&dir, &main, interpret);
        let all = text(&out);
        assert!(!out.status.success(), "sibling interpret={interpret}: forged construction ran:\n{all}");
        assert!(all.contains(DENIED), "sibling interpret={interpret}:\n{all}");
    }
}

#[test]
fn factories_module_values_and_callee_defaults_stay_open() {
    assert_allowed_in_every_lane(
        "allowed",
        "use vault.provider.{Vault, peek, default_vault, peek_or}\n\nfn main():\n    val a = Vault.sealed_new(4)\n    print(\"factory {peek(a)} toplevel {peek(default_vault())} default {peek_or()}\")\n",
        "factory 4 toplevel 3 default 8",
    );
}

/// The Windows primary-connection admission capability: a non-friend module
/// outside `test/` cannot construct it, so a forged instance never reaches
/// the claim path.
#[test]
fn windows_primary_connection_admission_capability_cannot_be_forged() {
    let dir = std::env::temp_dir().join(format!("ctor_vis_{}_admission", std::process::id()));
    std::fs::create_dir_all(&dir).expect("dir");
    let main = dir.join("forge_admission.spl");
    std::fs::write(
        &main,
        "use std.nogc_sync_mut.io.windows_primary_connection_admission_v2.{WindowsPrimaryConnectionWindowV2}\n\nfn main():\n    val w = WindowsPrimaryConnectionWindowV2(started_nanos: 0, deadline_nanos: 1)\n    print(\"forged admission window\")\n",
    )
    .expect("forge");
    let root = repo_root();
    for interpret in [false, true] {
        let out = run(&root, &main, interpret);
        let all = text(&out);
        assert!(!out.status.success(), "admission interpret={interpret}: forged capability ran:\n{all}");
        assert!(
            all.contains("aggregate constructor `WindowsPrimaryConnectionWindowV2` is not visible from this module"),
            "admission interpret={interpret}:\n{all}"
        );
        assert!(!all.contains("forged admission window"), "admission interpret={interpret}:\n{all}");
    }
}
