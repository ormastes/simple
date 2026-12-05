# Stage 2 matrix `compiler_cli_build` killed by the tree-RSS cap in a 48G scope (2026-12-04)

- **Status:** open (blocks Stage 2 compiler-test admission, and so the managed
  Phase 3/4 resume, on this host in a 48G scope)
- **Area:** `scripts/bootstrap/bootstrap-phase-verification.shs` campaign RSS
  cap (`scripts/bootstrap/lib/tree-rss-policy.shs`, `cap_bound=posix-file-worker-floor`)
  for the `compiler_cli_build` row; the full-CLI per-file unit build it runs.
- **Host:** aarch64-unknown-linux-gnu, 121 GiB RAM, 20 CPUs.
- **Related:** `compiler_cli_build_row_repeated_full_unit_passes_2026-11-28.md`
  (the row's structural cost, still open). This record is about the cap, which
  kills the row long before that cost would end it.

## Reproductions

| lane | source | scope | cap (KiB) | peak (KiB) | elapsed |
|---|---|---|---|---|---|
| boot-20261204 | `286f3f83cd8` | `MemoryMax=48G`, swap 0 | 24,667,220 | 24,669,080 | ~15,550 s in the matrix |
| r9-boot | `53a2456158e` | `MemoryMax=48G`, swap 0 | 25,158,508 | 30,932,884 | matrix-only rerun |

Command (boot-20261204):

```
systemd-run --user --scope -p MemoryMax=48G -p MemorySwapMax=0 \
  sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2 \
  --mode=dynload --backend=llvm --jobs=half --output=<out> \
  --produce-stage3-receipt=verify-landed-compiler-fix \
  --produce-managed-receipt=release-trust-verification
# with BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT=72000
#      BOOTSTRAP_VERIFY_TIMEOUT_SECONDS=72000
#      BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=108000
```

Phase times: Stage 1 (Rust seed) ~5 min (Stage 2 began at ~342 s); Stage 2 build + admission ~1,006 s
(Stage 2 sha256 `207ba81d94d1d62387f69153e6f5a8e0a0b22518e5f335e28e12aacca5daf52e`);
matrix ~15,550 s; verdict at 16,560 s:

```
task=compiler_version|result=PASS|status=0|elapsed_seconds=1
task=campaign_rss_cap|result=FAIL|status=88|kill_cause=rss-cap-exceeded cap_kib=24667220 peak_kib=24669080
VERDICT — ABORTED: stage=stage2-compiler-tests exit=1 signal=none reason=stage2-compiler-tests
```

`process.env`: `cap_source=phase-policy cap_bound=posix-file-worker-floor
compiler_jobs=2 budget_ceiling_kib=58720256`. The timeouts were not binding.

## Where it died

`compiler_cli_build.log`: 19 `[hir-shard] done` units and 18 MIR units had
finished. The finished MIR units claimed 1,160 of 4,272 modules in total, and
their per-unit MIR `total=` varied from 218 to 1,804. Unit 19 ended in MIR setup
(`current=mir_setup:struct_prescan`, `total=4272`), which walks the whole
program. The finished work took about 15,550 s. At that rate the remaining
~3,100 modules need roughly another 11-12 h; the number of remaining units is
not known from the log. The row also needs a cap that fits the MIR-setup peak
(30,932,884 KiB, about 29.5 GiB, measured on r9). The caps that fired were
about 23.5 GiB (this lane) and 24.0 GiB (r9).

## Contradiction with the docs

`.claude/rules/bootstrap.md` § "`exit=143 ...` = scope OOM" lists `48G` as a
workable plan (2 threads, cap 25,162,996 KiB). Two lanes on 2026-12-04 show that
cap is below the row's own peak. r9 is now retrying with
`SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=41943040` in a 44G scope.

## Consequence

The run publishes `rejection.env`, so `run-managed-from-admitted.shs` (which
verifies `stage2-compiler-tests.env`) cannot start. The legacy
`--resume-stage3-from-admitted` path does not check the matrix receipt, but it
needs the host-exclusive heavy-work gate (`memory-admission.shs`), and that gate
refuses while any other `native-build` runs on the host.

## Options

1. Derive the row cap from the measured MIR-setup peak (about 29.5 GiB measured on r9), not from
   the file-worker floor, and refuse up front when the scope cannot hold it.
   Today the refusal comes about 4 h in.
2. Fix the structural cost (warm or shared frontend across unit children; see
   the 2026-11-28 record), so the whole-program MIR setup runs once, not once
   per unit.
