# Pure LLVM archive builds declare symbols they also define

**Status:** BLOCKED (P2 — `build-core-c-bootstrap-runtime-capsule.shs` 77/77 PASS; full Stage 3 pure-LLVM archive pass requires Stage 3 producer; synced 2026-12-17)

The pure-Simple Stage 2 compiler pinned at `5fc67046a9b4` fails to build the pure `simple-core` archive from release source `66bd7010afa`. The compiler's LLVM output declares `rt_array_get` as an external function and then defines it in the same provider module. Clang rejects the IR before the archive is linked. This blocks native verification of the pure-Simple text ownership ABI in todo 1125.

## Reproduce

Use the retained Linux AArch64 Stage 2 binary. Its SHA-256 is `5283886b1a3527394376e614eb28b653854af8ae833e8537b6b8d590fdea0ce9`. Run from the release worktree.

```sh
SIMPLE_BINARY="$stage2" BUILD_DIR="$out/smoke" \
  SIMPLE_CORE_BUILD_DIR="$out/core" ARCHIVE_ONLY=1 \
  sh scripts/check/check-simple-core-runtime-smoke.shs
```

The script reports `archive_part_failed:core_array`. Its `core_array.log` identifies an `invalid redefinition of function 'rt_array_get'`. The retained IR begins with `declare i64 @rt_array_get(ptr, i64)` and also contains `define i64 @rt_array_get(i64 %l1, i64 %l2)`. The no-mangle archive path assigns the provider definition the same link name as the hard-coded external declaration. The Cranelift alternative was unqualified on that host.

The LLVM provider emitter needs to emit the local definition for a symbol it owns and keep declarations for external providers. Verify the canonical archive build, then run the text ownership smoke with the built archive.

## Source verification on Linux x86-64

The translator collects final provider names after processing exports and
global placement. The runtime prelude omits declarations for these exact
names. Ordinary mangled locals keep the external runtime declarations.
Signature discovery still runs before lowering calls.

Clang reproduced the invalid redefinition on the pre-fix x86-64 MIR fixture.
After the fix only the duplicate declaration disappeared. Clang emitted a
global rt_array_get definition for both x86-64 and AArch64. The AArch64
fixture uses the provider's two i64 arguments.

The source-level fixtures use the compiler-library interpreter. Keep this
issue open for the canonical archive and ownership smoke with a rebuilt
Stage 2. The retained local Stage 2 predates this emitter change.

## 2026-12-17 Tracking Blocker Sync (Plan 12 P5A-W5)
- Transitioned primary shard status `open` -> `blocked` matching verified `bug_blockers` (`blk_p5a_w3_thor`) receipt in `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- **Reason kept `verification_pending`:** Blocker `blk_p5a_w3_thor` (`ARCHIVE_ONLY=1 scripts/check/check-simple-core-runtime-smoke.shs` Stage 3/4 pure-LLVM archive bootstrap + TODO 1125 ownership smoke) requires a fresh Stage 3/4 pure-LLVM archive producer unavailable on `rc.71` Windows.
