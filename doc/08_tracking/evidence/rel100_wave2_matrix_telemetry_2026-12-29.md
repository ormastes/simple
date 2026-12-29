# Wave 2 Stage-2 Bootstrap & Matrix Run 1 Telemetry (2026-12-29)

- **Status:** All 5 matrix P1 bugs **HELD `verification_pending`** (no `pass` receipts added; Run 1 timed out without hitting RSS cap, and Run 2 was deferred by the busy-host peer gate `exit 75`).
- **Source SHA:** `f0fb3fd587a7395fe95957529d625f05a9e801a5`
- **Stage-2 Binary:** `/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256=78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`, LLVM backend, `linux_aarch64`)
- **Preserved Warm Cache:** `/home/yoon/.cache/rel100-close-s2` (`6.9G`, containing `874` `.o` files and `2274` `.hir` files)

## 1. Fresh Stage-2 Bootstrap (`bootstrap-from-scratch.sh`)

- Command: `sh scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --backend=llvm --output=/home/yoon/.cache/rel100-close-s2 --stop-after-stage2 --defer-stage2-compiler-tests`
- Result: **`S2_BOOTSTRAP_EXIT=0`** (`21m48s`, `1996` modules rebuilt, sanity 7/7 PASS, `0` `[E-RETURN-TYPE]` / `0` `[W-RETURN-TYPE]` hits).

## 2. Stage-2 Compiler-Tests Matrix Run 1 (`admit-built-stage2-compiler-tests.shs`)

- Command: `SIMPLE_PHASE_RSS=1 BOOTSTRAP_VERIFY_BUILD_THREADS=2 sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs --source-root=/home/yoon/dev/release-100-ci/build/bootstrap/pinned-src/pinned-f0fb3fd587a7 --output=/home/yoon/.cache/rel100-close-s2 --platform=aarch64-unknown-linux-gnu --backend=llvm --strategy=normal`
- Policy: `scale=x1` (row timeout `3600s`, native-internal `1800s`, campaign deadline `7200s`), tree RSS cap `63500000 KiB` (enforced).
- Duration: `2h0m3s` (`status=124`, `TIMEOUT`; **did NOT hit the `63500000 KiB` RSS cap**, `independent_oom_kills=0`).
- Verbatim key results (`verification/summary.env`, `verification/campaign.MWUoKP/process.env`):
  - `compiler_version`: `PASS`, `status=0`, `elapsed_seconds=0`, `max_rss_kib=73876`.
  - `compiler_cli_build`: `TIMEOUT`, `status=124`, `elapsed_seconds=3603`, last progress `phase=native_staged done=40/4627`, `unit_picked=8`.
    - Coordinator `/usr/bin/time` `max_rss_kib=1464976`.
    - Worker `compiler_cli_build.log`: `max_rss_kib=15873448` (`15.14 GiB`, `< 16777216 KiB`), `max_peak_kib=23708716` (`22.61 GiB`).
    - Cached outputs preserved: `874` `.o` files and `2274` `.hir` files.
  - `test_runner_build`: interrupted by `campaign_deadline` (`status=124` at `7200s`), last progress `phase=mir done=148/1731`, `unit_picked=9`, worker `max_rss_kib=13058280` (`12.45 GiB`), `max_peak_kib=25927100` (`24.73 GiB`).
  - Process-tree RSS watchdog (`campaign.MWUoKP/process.env`, `71933` samples at `100ms`):
    - `peak_rss_kib=39354160` (`37.53 GiB`) — below BOTH the `63500000 KiB` cap and the `38.31 GiB` (`40170878 KiB`) threshold!
    - `rss_cap_enforced=1`, `rss_limit_kib=63500000`, `independent_oom_kills=0`.
  - `0` `[E-RETURN-TYPE]` / `0` `[W-RETURN-TYPE]` hits across all matrix logs.

## 3. Why Warm Run 2 Was Deferred (`exit 75`)

- A peer bootstrap (`/home/yoon/dev/wt-wave2-stage2`, `pid 1561523`, `--jobs=4`) ran concurrently during Run 1 (its own `compiler_cli_build` also hit `TIMEOUT status=124` at `3603s`) and held the `admit-built-stage2-compiler-tests.shs` peer gate (`exit 75`) through Tick 1/3 (`10:58 KST`).
- After `pid 1561523` exited, a new peer build (`phase-d-stage3-build/phase3-a`, `pid 4122248`, `native-build --entry src/app/cli/main.spl --threads 4 --mode one-binary`, started `11:10 KST`) occupied the host through Tick 3/3 (`11:48 KST`, `75 min` wait).
- No peer processes were interrupted.

## 4. Exact Uncontended Warm Rerun Command

Once the shared host has no active `bootstrap-from-scratch` / `native-build` peers (with `>= 30 GiB` free RAM and `>= 70 GiB` free disk), run:

```sh
SIMPLE_PHASE_RSS=1 \
BOOTSTRAP_VERIFY_BUILD_THREADS=2 \
BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT=7200 \
BOOTSTRAP_VERIFY_TIMEOUT_SECONDS=10800 \
BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=21600 \
sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs \
  --source-root=/home/yoon/dev/release-100-ci/build/bootstrap/pinned-src/pinned-f0fb3fd587a7 \
  --output=/home/yoon/.cache/rel100-close-s2 \
  --platform=aarch64-unknown-linux-gnu \
  --backend=llvm --strategy=normal
```
