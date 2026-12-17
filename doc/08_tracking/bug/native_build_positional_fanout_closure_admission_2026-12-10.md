# native-build positional-entry shard fan-out aborts: `SCV-E-ADMISSION: inherited-closure-request-incomplete`

Date: 2026-12-10
Lane: p4rel (release/1.0.0), observed while landing the P4 self-hosted build
Severity: release-blocking for the default per-file native-build route

## Symptom

Every `simple native-build <entry>.spl -o <out>` whose coordinator fans out
shard children (the DEFAULT per-file worker pool, or capsule hir/mir shards)
fails with:

```
[file-worker] first-error owner=0/4@0 unit exit=1 hir_claimed=0 mir_claimed=0
error: file-worker pool recorded no MIR module verdict exit=1 claims=0
```

Worker abort diagnostics (`mir-queue-*/diagnostics/mir-worker-abort-*.log`):

```
worker: 0/4@0+fork-m0
abort: EXIT_1
stderr_tail:
SCV-E-ADMISSION: inherited-closure-request-incomplete
```

Both the HIR batch children (`--hir-shard=`) and the MIR batch children
(`--mir-shard=... --emit-object`) of the per-file unit loop abort this way.
The `--entry-closure` route (which publishes the closure request) is
unaffected: the same hello build passes in ~14s with `--entry-closure`.

## Root cause

`fb146c97b24` ("fix: retain authenticated parent source authority in
compiled workers", 2026-12-08) introduced
`src/app/cli/native_build_inherited_worker_authority_v1.spl`. A marked worker
(`SIMPLE_NATIVE_BUILD_WORKER=1`) whose payload requires selected-record
authority must inherit `SIMPLE_PARSE_CLOSURE_REQUEST` + `_DIGEST`; when the
requirement holds but the request is absent, admission errors with
`inherited-closure-request-incomplete` (a pinned contract:
`test/01_unit/app/cli/native_build_worker_routing_spec.spl` "does not
downgrade an incomplete inherited closure protocol to legacy admission").

A child payload requires inherited authority when its argv carries
`--hir-shard=` (always) or `--emit-object` / `--entry-closure` /
`--emit-entry-object` / `--emit-archive` / `--emit-shared` while the TLDR
route is not explicitly enabled (`SIMPLE_TLDR_IMPORTS` unset defaults OFF in
`driver_tldr_import_flag_v1.spl:tldr_imports_enabled_v1`).

But the coordinator only prepublishes the closure request when the user argv
contains `--entry-closure` AND the TLDR route is off
(`native_build_closure_ensure_published_for_shards_v1`,
`src/app/cli/native_build_main.spl`). A positional entry (`simple native-build
hello.spl -o hello`) publishes nothing, then fans out children that demand the
request. Result: guaranteed self-inflicted refusal. Full `--entry-closure`
unit=modules compiler builds (P4a/P4b bootstrap) are unaffected because their
module-phase children emit no per-file objects.

`native_build_main.spl` (focused capsule path) already carries the
acknowledgement at the HIR warm-up site: "todo 894: a positional entry with no
--entry-closure publishes no closure request, so the pool's profile admission
can only refuse it" — the warm-up is *skipped* for that case, but the
per-file pool's own batch children and the mir-shard children have no such
skip and abort.

## Repro

```
env -i HOME=$HOME PATH=$PATH SIMPLE_LIB=<root>/src \
  <simple> native-build --target aarch64-unknown-linux-gnu --backend llvm \
  --runtime-bundle core-c-bootstrap --runtime-path <rt> --mode one-binary \
  --threads 4 --cache-dir <c> test/04_smoke/bootstrap_hello_world.spl -o hello
# -> file-worker pool recorded no MIR module verdict (workers abort SCV-E-ADMISSION)
# same command plus --entry-closure -> builds and runs in ~14s
```

A/B evidence (same command, same env, 2026-12-10, p4rel lane): pre-fb146c97b24
builder (handlink-rel6 7f567aed) builds hello fine; post-fb146c97b24 binaries
(handlink-rel9 b5 1a7a90b4, handlink-rel12 050a6a8fb5f8f2ae) both abort.

## Fix

`native_build_closure_ensure_published_for_shards_v1` now prepublishes the
positional entry's closure whenever the fan-out can spawn authority-requiring
children (hir shards, or the per-file pool / open MIR sharding while the TLDR
route is off), not only when `--entry-closure` is present. Because the
underlying `native_build_closure_publish_once_v1` recomputes its publication
gate from the raw coordinator argv (which has no `--hir-shard=`/`--emit-object`
— those are added to the *children's* argv), the fan-out decision is threaded
through as an explicit `fanout_publish_required` parameter; widening only the
ensure gate would have been vacuous (the publisher would still early-return
without publishing). Publishing pins the children to the entry closure — the
same authority `--entry-closure` provides — so the security property of
fb146c97b24 is preserved (children are pinned, not downgraded to unscoped
legacy admission). The pinned protocol contract and the "incomplete must not
downgrade to legacy" rule are unchanged; only the publisher's obligation is
completed (todo 894 gap).

## Follow-ups

- `SIMPLE_TLDR_IMPORTS` (admission `explicit_tldr`, default OFF) and
  `SIMPLE_UNIT_TLDR_IMPORTS` (unit-tldr-import route, default ON) are distinct
  keys; both appear in worker-env allow-lists and are easy to confuse.
- Consider whether tldr-enabled builds with hir shards also need the publish
  (spec pins `--hir-shard=` as authority-requiring even with explicit tldr).

## Residual gap (2026-12-17, RC verification)

The fix above only publishes when a frontend cache dir is bound. A plain
`simple native-build hello.spl -o hello` with no `--cache-dir` and no
`SIMPLE_NATIVE_BUILD_CACHE_DIR` binds none, so
`native_build_closure_ensure_published_for_shards_v1` took its
"unreachable" `cache_dir == ""` branch, returned without publishing, and the
per-file pool child still aborted with
`SCV-E-ADMISSION: inherited-closure-request-incomplete`.

Reproduced with the seed-built Phase 1 of `349501741d2`
(sha256 `16ebd050…f783a`) on a clean checkout: positional Hello failed after
236 s; the same build with `SIMPLE_FRONTEND_CACHE_DIR` set passed in 76 s and
printed the expected output; `--entry-closure` passed in 15 s.

Fix: that branch now binds the frontend parse cache default, anchored at the
checkout root (`<checkout>/build/bootstrap/native_cache/<lane>/frontend`,
`native_build_default_frontend_cache_dir_v1`) and publishes, failing loudly
only when the env bind itself fails. Regression spec:
`test/01_unit/app/cli/native_build_positional_frontend_cache_default_spec.spl`.
Native confirmation needs a compiler built from source containing the fix.
