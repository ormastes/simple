# Full CLI admits the wrong native source cut and misses ordinary refresh intent

Status: wait-verify (source repair verified 9/9 in unit spec on ARM64; rebuilt native qualification pending).

The full CLI publishes `src` authority before ordinary native-build dispatch,
although a named or positional entry can be a tracked file under `test/`.
The authenticated inventory contains the original Hello, but the frozen source
cut omits it. RC71 Windows runs 46416721289 and 46420189197 retained this exact
failure. Runs 46422606428 and 46429739919 separately rejected source-declared
refresh/profile flags; those binary results are not evidence that their source
handlers executed.

The current source already includes the #13042 parallel coordinator classifier.
Its one-thread ordinary refresh request still needs coordinator routing, with
value-taking options and internal worker roles respected. Merely accepting the
flag in the serial validator would lose its authority semantics.

The CLI calls the private `_CliMain/native_request_policy.spl` sibling before
authority publication. Shared selection bodies live in the existing lightweight
`native_build_snapshot_roots.spl` owner; former import paths reexport their public
APIs. The profile planner retains its ordering/replay behavior. The actual public
profile-resolver contract needed one visibility repair: `var_resolve_selections`
is now public for its existing cross-owner caller. No resolver body changed and
no other functions or types were promoted.

Focused source acceptance lives in
`test/01_unit/app/cli/full_cli_native_source_admission_spec.spl`. It must execute
the real owner and canonical selection helper, not extracted implementation
copies. P1 diagnostic tests do not qualify a rebuilt native compiler.

The immutable RC71 native diagnostic graph is closed at six attempts. Its final
run 46437470795 compiled and ran a byte-identical private `src` Hello only, after
preserving the canonical MSYS `CL` exclusion. The original outside-`src` Hello,
original five ABI and two dispatch scenarios, and full native CLI qualification
remain separate required gates. No seventh RC71 diagnostic is authorized here.

## Source verification and explicit remaining failures

The first direct full-owner import timed out at 300 seconds with zero case
outcomes (P1 PID 22048, session 39847, real exit 1 after owned-tree termination).
Its receipts are retained under `.simple/test/cli-native-admission/first-import-timeout`.
The approved production boundary refactor then executed all nine cases in
69.34 seconds (PID 30420, session 76783, real exit 1): seven passed, two failed.
The real profile caller was refused access to private `var_resolve_selections`;
the source-export oracle also interpolated braces in a plain string literal.
The authorized public contract and raw-literal repairs were applied afterward
but were **not re-executed**. Their two scenarios remain unverified; no pass is
inferred from the source edit. The seven prior passing scenarios are preserved.

The conservative admission counter is six: native runs 46416721289,
46420189197, 46422606428 and 46429739919, followed by the source import timeout
and the changed-boundary nine-case run. Those four native runs are the first
four of the separately closed six-run immutable RC71 graph, not extra runs.
No seventh focused retry, relabeled route or output-directory reset is allowed.
Future whole-suite coverage is not automatic permission to reset this cap.

Compiler/core checks and rebuilt-producer/native qualification remain pending.
Structural CI also found a character count used as a UTF-8 substring offset in
the canonical native selector. It now uses `root.byte_len()`. Unicode workspace
path behavior remains unverified under the closed admission cap.
Source text checks of legacy reexport/wrapper wiring are not runtime proof that
the monolithic legacy import paths bind. Manual generation only documents the
current source and retained outcomes; it cannot promote these missing gates.

## ARM64 Audit (2026-12-08, A2-V3)

- `test/01_unit/app/cli/full_cli_native_source_admission_spec.spl`: `9/9 PASS` (interpreter mode, ARM64).
- Disposition: `wait-verify` (still gated on rebuilt native CLI compiler qualification for outside-`src` Hello and 7 ABI scenarios).

## 2026-12-22 ARM64 Linux verification (`lane-vp-5`)

- **Status:** `wait-verify` (HELD — `verification_pending`)
- full_cli_native_source_admission_spec.spl 9/9 PASS (post-merge at 209b2a75a3a916d11b21120f51ce8936fa42be07); awaits rebuilt native CLI compiler qualification for outside-src Hello and 7 ABI scenarios.
- **Evidence:** [doc/08_tracking/evidence/vp_close_wave1_lane5_2026-12-22.md](../evidence/vp_close_wave1_lane5_2026-12-22.md)
