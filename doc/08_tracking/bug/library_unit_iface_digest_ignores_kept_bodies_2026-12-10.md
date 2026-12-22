# Library unit iface digest ignores the bodies an importer lowers

**Status:** closed (2026-12-22, Wave 3 Lane 23) — verified on both seed and self-hosted `rc.78` (`library_unit_iface_v1_spec.spl` 28/28, `library_unit_iface_kept_body_action_key_prevention_spec.spl` 3/3; see `doc/08_tracking/evidence/vp_close_wave3_lane23_2026-12-22.md`).

- **Severity:** P2 (stale reuse: wrong code, no error)
- **Found:** 2026-12-10, Fable review of `work/lib-unit-iface-lowering-20261210` (`9eb817bf90e`)
- **Code:** `src/compiler/80.driver/driver_build/library_unit_iface_v1.spl:72`
  (`library_unit_module_iface_digest_v1` = `native_interface_whole_digest_v1(native_interface_decls_v1(source))`)

## Defect

The per-module interface digest is taken over body-free declarations. Slice 1
made the `iface_root/` skeleton KEEP some bodies, because an importer lowers
them: trait default methods, and functions whose return type is inferred (or
which declare none). The digest drops those bodies too. So:

- editing a trait default method body, or
- changing what an inferred-return function returns,

changes what a dependent unit compiles against, but leaves the dependency's
iface digest equal. The dependent unit's action key does not move and its
cached objects are reused stale.

## Scope

Predates the dynlib branch: the static lane (`library_unit_static_v1.spl`,
`unit_action_key_v1.spl`) keys on the same digest.

## Fix direction

Fold into the module digest exactly the bodies the skeleton keeps (the same
predicate `library_unit_iface_skeleton_of_module_v1` uses), so the digest and
the carrier cannot disagree. Red spec: edit a trait default body and assert the
digest changes.

## Fix (2026-12-11, branch `work/sub4-iface-digest-kept-bodies-20261211`)

The skeleton builder became one walker, `_library_unit_iface_skeleton_and_kept_v1`,
returning the skeleton AND the text (header + body as emitted) of every
block-bodied fn whose body it keeps, in source order. The keep decision is made
once; `library_unit_module_iface_digest_v1` folds those texts (length-framed,
ordered, domain `simple/library-unit-kept-bodies/v1`) as one extra part beside
the declarations digest. Modules with no kept body keep their previous digest.

Evidence: `test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl` —
red 22/25 (trait default, inferred return, and the `me grow` no-`->` method all
left the digest equal), green 27/27 after the fix, including generic / `@inline`
/ `const fn` bodies, a kept-body swap, and the negative case (an explicitly
typed, stripped body still leaves the digest equal). Run on the Rust seed
`bin/local/simple` (aarch64, 2026-12-07) — no self-hosted binary in the worktree.
The existing assertion "`me grow` body edit leaves the digest equal" was
inverted: that method has no `->`, so the skeleton keeps its body.

Remaining verification: a self-hosted-binary run of the spec and a dependent-unit
rebuild proving the action key moves.

## Self-hosted verification attempt (2026-12-11, lane sub4-remaining, `fd1e1692036`) — NOT verified

Binary: the stage2-admitted self-hosted
`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
(sha256 prefix `b7e200439cbbe154`). Runs were capped with
`systemd-run --user --scope -p MemoryMax=8G` and run one at a time.

1. `<bin> test test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl`
   failed with `CORE-E-OPTIONAL-TOOL`, rc 2. This is a slim-core binary with no
   `test` command, and no `simple_test_runner` is installed beside it.
2. `<bin> run src/app/test_runner_new/main.spl <spec>`, with `SIMPLE_BINARY`
   pinned to the binary so that no child falls back to the seed `bin/simple`,
   failed with `unbound extern function: rt_process_run` at `main.spl:48`, rc 1.
3. `<bin> run <spec>`, run directly, gave no `SPEC FILE VERDICT`. The source
   listing examples printed 2/2 `ok`. Then:
   - `library_unit_source_digest_v1` "is deterministic and independent of entry
     order" **FAILED**: expected `a35c7cbb…`, got `24cc5049…`.
   - The run aborted on entering `library_unit_module_iface_digest_v1` with
     `unresolved method call: rfind (receiver kind text)` at
     `library_unit_iface_v1.spl:314:23` (`sig_text.rfind(")")`). That line is
     in the fix's walker, so none of the kept-body examples executed. rc 1.

Verdict: the fix is still unverified on a self-hosted binary. These blockers
belong to the self-hosted lane, not to evidence against the fix:

- The `text.rfind` gap is in the backend (HIR) interpreter's text method
  table, `interpreter_control.spl`. The frontend interpreter already binds it
  at `access_literal_assign_eval.spl:322`. Fixed on this branch, red->green
  `test/01_unit/compiler/backend/interpreter_text_rfind_spec.spl`. The
  stage2-admitted binary predates the fix, so it needs a rebuild before a
  re-run.
- The order-dependent source digest is filed as
  `library_unit_source_digest_order_dependent_on_stage2_2026-12-11`.

Status stays `fix-implemented-verification-pending`. The other required check,
a dependent-unit rebuild showing the action key moves, was not run.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl`: `FAIL` (`rc=1`, `145.75s`, `Interpret error: unresolved method call: unwrap (receiver kind result) at test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl:21:21`).
- `test/01_unit/compiler/backend/interpreter_text_rfind_spec.spl`: `FAIL` (`rc=1`, `702.84s`, `Interpret error: invalid operands for <=`).
- **Reason kept `verification_pending`:** Both specs fail in Stage-4 Windows `simple.exe run`, and the dependent-unit rebuild check remains pending.
