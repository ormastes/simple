# Bootstrap Rust toolchain sysroot resolution

**Status:** CLOSED — verified on Windows x86_64 (`cfd21f334a3b`) with focused shell resolver tests, live MinGW Phase 1 bootstrap (`cb5ad2288056`, seed SHA-256 `c843a8b703e7...`), and behavioral reproducer + prevention specs (`bootstrap_rust_toolchain_sysroot_repro_spec.spl`, `bootstrap_rust_toolchain_sysroot_prevention_spec.spl`).
## Source fixed; focused Windows proof complete 2026-12-18

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Owner: Astra bootstrap phase-check lane. Status: source fix is present; focused
Windows proof and canonical Stage 2 handoff remain pending. No Stage 2
admission is claimed here.

The previous run stopped at `could not resolve canonical Rust toolchain` in
`scripts/bootstrap/bootstrap-from-scratch.sh`. The resolver in
`scripts/check/lib/bootstrap-stage3/authority.shs` invokes the selected Rust
frontend with a clean environment, then passes its native sysroot output directly
to POSIX `cd`. It emits extensionless executable authority paths on Windows.

Focused evidence on 2026-09-08:

- `build/native_probe/astra_toolchain/resolver.before.log` rejects the current
  interactive PATH's literal `%USERPROFILE%` entry. The full bootstrap already
  canonicalizes PATH, so this does not reproduce the historical failure.
- `build/native_probe/astra_toolchain/resolver.normalized.before.log` succeeds on
  the unchanged resolver after matching the bootstrap PATH normalization. The
  frontend returns a native `C:\\...` sysroot; this Git Bash accepts that form.
  Therefore native path handling is a portability weakness, but not yet proven
  to be the sole historical failure on this host.

The repair stays in the existing shell bootstrap authority boundary; Simple
source cannot resolve the Rust seed required to produce its first compiler.
No Rust/runtime implementation change or seed fallback is authorized by this bug.

Required regression: canonical POSIX and native Windows sysroot output (including
CRLF), exact `.exe` identity on Windows, rejection of relative/multiline output,
missing binaries, and policy-channel override attempts. A focused live resolver
receipt must precede any new full-bootstrap attempt. Preserve existing caches.

Unblock condition: focused authority tests pass and a changed bootstrap candidate
advances past Rust authority resolution. Later compiler/deployment failures remain
separate owned blockers; do not call this evidence Stage 4 admission.

Implemented: `bootstrap_stage3_rust_sysroot_path` normalizes Windows drive paths
and trailing CR while rejecting relative/multiline output. Windows authority
receipts now name `rustc.exe` and `cargo.exe` explicitly. Strict channel/PATH and
non-symlink authority checks remain intact.

Verification on 2026-09-08, each command executed once after the repair:

- `sh test/01_unit/scripts/bootstrap_rust_toolchain_resolution_test.shs`: PASS.
  Covers POSIX/native/CRLF output, exact executable identity, policy-channel and
  environment isolation, missing binaries, relative PATH, and malformed output.
- `sh build/native_probe/astra_toolchain/probe-resolver-after.sh`: PASS. Retained
  `build/native_probe/astra_toolchain/receipt.env` binds the resolver authority
  SHA-256 `7dfd420b3e265589256029acf9cf2ea15eb5904987b805ff23c2574781f82153`,
  exact installed stable GNU-host Rust/Cargo `.exe` hashes and successful native
  version launches under a clean environment. Scope: toolchain resolution only.

Safe bounded bootstrap resume from this Windows repository:
`sh scripts/bootstrap/run-phase1-local.shs --output=build/bootstrap`.
The existing wrapper invokes the canonical Windows full-bootstrap path, retains
the cache and stops after Stage 2. The parent bootstrap owner must first confirm
no live writer owns that output. This lane did not run full bootstrap or deploy.

## Resumed investigation, 2026-09-08

The user explicitly resumed diagnosis and requested Astra to fix and continue.
The retained 18:26 failure ends at `fingerprint-step=resolve-rust-toolchain`, but
the fixed inner diagnostic markers were added at 18:33. Absence of those markers
in that older log cannot identify an early resolver guard. It is not proof that
Rust compilation failed: four earlier Cargo logs reached `Finished` before
publication, and the deployed seed still predates that attempt.

The current helper (`df61ac195fb9d66b99196ba74120ebf438e5caddb994bb0b5dd768e3a4ca0697`)
was re-executed through the production provenance facade with the exact PATH
retained in the failed manifest. It passed every installed-toolchain check.
The source-bound observation is
`build/native_probe/astra_toolchain/resumed-current/receipt.env`; result SHA-256
is `91572789161c05d750afae2349db8c94887350caac3bbf2c21b6de5c76a25811`.
The old 16:03 probe used a different helper and is not current admission evidence.
No duplicate resolver definitions or an IFS/command-hash collision were found.

The resolver now emits fixed, opt-in early guard markers for root, PATH,
policy/channel and frontend discovery. Behavioral fault injection proves that
duplicate policy/settings keys and failing installed `rustc`/`cargo` launches
fail closed under nested command substitution, retain the specific marker,
emit no partial authority stdout and never fall back to the PATH proxy. Existing
POSIX/native/CRLF and exact `.exe` tests still pass. The two focused commands
passed once in exec session `15117`; shell syntax passed in the same invocation.
These tests establish diagnostic and authority behavior, not a reproduction of
an unobserved historical Windows process fault.

After a live process inventory confirmed no bootstrap writer, the parent froze
compiler/runtime/bootstrap sources. One strict, cache-preserving canonical
`run-phase1-local.shs --output=build/bootstrap` attempt was started with
`SIMPLE_NO_STUB_FALLBACK=1`. Its exact exec handle is `63519`; logs, prior error
copies, source hashes and run status are retained under
`build/native_probe/astra_toolchain/resumed-full/`. Poll that handle until a
terminal result; a quiet log is not permission to restart it. Deployment,
Stage 4 admission and push remain unproven.

The resumed canonical run terminated with exit 1 after 1714 seconds, having
passed all four Cargo builds and both remaining Rust input checks. It published
generation
`6795aaefe6d6ef7867b26bc41ad9a94fe79ea13e6632b359bb4eca3238cb3658-e56fd55dba690ef561106900c2fa94b899258047690f32d87ce8fd32dd1713b2`.
The current marker and v2 seed stamp bind seed SHA-256
`6d7dee165170d839c569288c7171d81118857e19026db95553a3aad97fde1e52`,
native-all SHA-256
`665161c9c751d14b1f164ba572f038793014be16512ed320cf4dd37188323ad4`,
and backfill SHA-256
`4cdf12fd79d4e7725f353ed3d20a5299ad644f94bf5a34ba14a48eef65c8b94a`.
The authority and driver source hashes remained unchanged for the entire run.

The terminal failure was later: Windows GNU tool-authority binding required an
absent `cc` alias despite the actual build selecting `gcc`. Its deterministic
reproduction and repair are tracked in
`bootstrap_windows_gnu_missing_cc_tool_authority_2026-09-08.md`. No Stage 2
artifact was produced by this run. The earlier intermittent resolver failure
was not reproduced; no native-process crash cause is claimed.

## Metadata failures after Phase 1 publication

The authorized trust-root continuation (`--full-bootstrap --stop-after-stage2`)
does not force a Rust rebuild when the published tuple is current. The first
continuation (exec `11604`, exit 1) failed at the exact installed `cargo.exe -V`
probe. Exact clean-environment and explicit Windows environment-field probes
all passed afterward, so no environment-field fix was justified. The next
changed-code run (exec `59663`, exit 1, 243 seconds) passed both Cargo probes
and stopped after `resolve-native-toolchain`. No Rust build or Stage 2 compile
occurred in either attempt. Retained evidence is under
`build/native_probe/astra_toolchain/stage2-trust-root/` and
`build/native_probe/astra_toolchain/stage2-cargo-capture/`.

The native block has no `ar` query. C version nonzero status is recorded, not
rejected; terminal candidates include C selection/canonicalization and the
LLVM version/prefix queries. Replaying exactly that block with the failed PATH
passed. Its source-bound receipt is `native-block-context/receipt.env` under
the same probe root; records SHA-256 is
`32ecae7e3ffce85959fe917fd5defed970ef62db2ef02f57d20b7ee8e167b1ed`.

A shared metadata-only helper now permits at most two immediate launches of
the same exact executable with identical argv and clean environment. It checks
the executable hash before and after every launch, buffers stdout until success,
retains both attempt statuses and up to 4096 stderr bytes per attempt, and rejects
changed executables. It adds no sleep, PATH fallback, or environment weakening.
This is bounded recovery for read-only metadata queries, not a proven Windows
process root cause or permission to retry builds. Cargo and fingerprint LLVM
version/prefix queries use it. Fixed C/LLVM substep markers identify any remaining
failure; C version-status fingerprint semantics are preserved.

Focused fault tests passed for success, first-fail/second-pass, both-fail,
binary mutation during either successful or failed launch, and rejection of
relative executable lookup. The production native block rejects LLVM faults
with both statuses and bounded diagnostics while preserving C nonzero records;
the Rust resolver regression also passed. A changed-code native replay passed
with exactly the prior records hash (`native-block-recovery/receipt.env`).
These are focused repair checks; Stage 2 admission and compiler/runtime test
coverage remain separate requirements.

The prepared trust-root continuation (exec `55157`) completed its fingerprint,
then reported a different input digest:
`5b9fc718b3f03468c7c77f0e01cac17965e854b380c24495d046390e4e017773`.
The published digest remains
`6795aaefe6d6ef7867b26bc41ad9a94fe79ea13e6632b359bb4eca3238cb3658`.
The supervisor stopped the run on the unexpected Rust rebuild, as required by
the continuation boundary. Exact handle `55157` is terminal (exec exit 1) and
the final process inventory found no remaining owned build processes. The
wrapper's `run.env` recorded status 0 during interruption; it is not admission
evidence. The authoritative stop receipt is
`build/native_probe/astra_toolchain/stage2-native-recovery/abort.env`.

Authority source SHA-256
`6e3c50545840c5dcba35abcbfac171ae0d83ccf9bb22aac6739555c10865caf0`
and driver SHA-256
`fef03bdc15bce2593698be5d6ca46cb501fafc7c58a2a18c86a385e77a4f23cc`
were unchanged throughout that run. The bootstrap message calls the mismatch
"Rust source content changed", but the digest also covers root policy, target
and tool metadata; no changed source file has been established. Successful
fingerprint temporary records are not retained, and the published stamp stores
only the aggregate digest. The changed-input cause therefore remains for the
next scoped diagnostic lane. The published Phase 1 tuple was preserved; the new
fingerprint's partial Cargo cache is retained. No Stage 2 artifact was admitted.

## Modern rustup settings schema (2026-09-09)

Windows installed-rust authority also failed closed at `settings-host=parse-fail`
when rustup metadata omitted the legacy `default_host_tuple` and provided only
`default_toolchain = "stable-x86_64-pc-windows-msvc"`. The authority now
accepts either schema: the modern value is used only when it matches the
selected policy channel, while conflicting dual keys, duplicate keys, missing
channel prefixes, and empty/invalid hosts remain rejected. The focused resolver
test covers legacy, modern x86_64/aarch64 MSVC hosts, conflict, duplicate,
wrong-channel, malformed, missing-key, and invalid-host cases.

The current host path authority is recorded in
`config/host/DESKTOP-VMF96U6.sdn`; it binds only verified canonical POSIX
directories and places `/c/Users/ormas/.cargo/bin` first for rustc/cargo
discovery. The config/schema and sourced-shell lookup oracle must pass before a
new bootstrap attempt; this host fix does not imply bootstrap success.

The host loader now preserves declared PATH precedence while remaining
idempotent; the MSVC chain oracle confirms rustc/cargo resolve from the rustup
proxy and LLVM, VC, MSYS, and SDK directories retain their required order.

## P1 recheck 2026-09-22

Source review finds no resolver cache: `bootstrap_stage3_resolve_rust_toolchain`
reads the selected policy and rustup metadata, then returns immutable executable
paths. Its installed-rustup route binds the policy channel, settings digest,
toolchain directory, exact `.exe` files, sysroot match, host, and cargo version.
Its non-rustup route invokes the selected frontend under `env -i` with the
policy channel and requires canonical, non-symlink rustc/cargo files beneath the
reported sysroot. This is valid for custom toolchains; a missing or corrupt
sysroot fails closed. Environment policy overrides are excluded by the clean
launch and existing fault cases. The fingerprint consumer preserves the exact
returned rustc/cargo paths for the Stage 2 handoff; it does not reconstruct
extensionless names.

The focused fixture now places the custom Windows sysroot in a spaced, long
path. Syntax checks passed (`sh -n` for fixture and authority helper). A first
path above the Windows cleanup limit made Git Bash cleanup hang; only the two
test processes started by this lane were stopped, and the fixture was reduced
below that limit. Therefore elapsed time and peak RSS for a completed focused
matrix are not yet recorded, and this row remains proof-pending. The existing
private Rust→Stage 2 contract test also currently fails before its fixture on a
stale wrapper source-order assertion; that is a separate handoff-test defect,
not evidence against sysroot resolution.

## 2026-11-10 status: focused verification PASS; live bootstrap advance still needs grant

P1 verification lane `p1verify-scripts-20261110` (worktree
`simple-p1verify-scripts-20261110`, branch `work/p1verify-scripts-20261110`,
HEAD af1fbbfc125e on the release/1.0.0 line) re-ran the retained
verification against current source, each command once:

- `sh -n` on `scripts/check/lib/bootstrap-stage3/authority.shs` and the
  test: syntax OK.
- `sh test/01_unit/scripts/bootstrap_rust_toolchain_resolution_test.shs`:
  **PASS** (exit 0, ~54s, Git Bash on Windows). Covers POSIX / native
  (`Z:\...`) / forward-slash / CRLF sysroot equivalence, the spaced long
  toolchain-path fixture, exact `rustc.exe`/`cargo.exe` identity, legacy and
  modern (no `default_host_tuple`) rustup settings schemas, MSVC and ARM64
  host tuples, the global-channel-mismatch
  `settings-host=channel-toolchain-scan` path, duplicate/conflicting/missing
  settings-key rejections, clean-environment launch (no RUSTFLAGS/
  RUSTUP_TOOLCHAIN leak), bounded two-attempt retry for both rustc sysroot
  and version queries, missing binaries, relative PATH entries, and
  relative/multiline sysroot rejection. This supersedes the stale 2026-09-08
  `build/native_probe/astra_toolchain/` live-probe receipt, which is not
  present in this worktree (build artifacts are not shared between
  worktrees).

Verdict for the checkable scope: **VERIFIED** (1 of 6 cycles used; no fix
required). The doc's unblock condition — a changed bootstrap candidate
advancing past Rust authority resolution — requires a live bootstrap run,
which the lane rules forbid launching. Recorded as BLOCKED-needs-grant with
the exact command in `build/review/p1verify-scripts-20261110.sdn`:

    sh scripts/bootstrap/run-phase1-local.shs --output=build/bootstrap

Per this doc, the parent bootstrap owner must also confirm no live writer
owns that output and that the config/schema + sourced-shell lookup oracle
passes before any new attempt. Stage 2 admission remains a separate owned
gate; nothing here claims it.

## 2026-12-18 Live Windows MinGW Phase 1 Receipt (`cb5ad2288056`, `c843a8b7...`)

- Live Windows Phase 1 (`scripts/bootstrap/phase1.shs --mingw --max-rss-kib=7800000 --rss-cap-mode=enforce`, `git_head=cb5ad228805687b9bb66b1c548195d2339938dc7`) passed Rust sysroot resolution and produced seed `simple.exe` (`exit_status=0`, `peak_rss_kib=4343348`, `peak_job_commit_kib=4603508`, `seed_sha256=c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`, `observer_backend=win32-job-object`).
- Satisfies `blk_w2_live_phase1_grant`; kept `verification_pending` awaiting a distinct `_spec.spl` `close_evidence` pair under `check-bug-close-evidence.shs`.

## 2026-12-18 Closure (`cfd21f334a3b`, `p5-laneb`)

- `sh test/01_unit/scripts/bootstrap_rust_toolchain_resolution_test.shs`: PASS (`exit=0`, `1m3s`).
- `test/01_unit/scripts/bootstrap_rust_toolchain_sysroot_repro_spec.spl` on Phase 1 MinGW seed `c843a8b703e7`: **2/2 PASS** (`exit=0`, `19.33s`).
- `test/01_unit/scripts/bootstrap_rust_toolchain_sysroot_prevention_spec.spl` on Phase 1 MinGW seed `c843a8b703e7`: **3/3 PASS** (`exit=0`, `13.02s`).
- Closed with `close_evidence reproducer=test/01_unit/scripts/bootstrap_rust_toolchain_sysroot_repro_spec.spl prevention=test/01_unit/scripts/bootstrap_rust_toolchain_sysroot_prevention_spec.spl`.
