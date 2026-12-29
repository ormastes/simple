# Lane W1-C — Essential Todo Quick-Close & Honesty Audit (2026-12-29)

- **Base commit (`origin/release/1.0.0`):** `838b21d4924c18970c9bc32a0f872831f8be3c84`
- **Host:** `linux_aarch64` (`Linux`, `aarch64`, 20 CPUs)
- **Rust seed binary (`/home/yoon/dev/simple/bin/local/simple`):** `sha256=8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11` (`Simple Language v1.0.0-rc.1`, `build-commit: 380c1296513a66266a61d2ea6f57e28aea4a4a12`)
- **Pure-Simple Stage-2 binary (`/home/yoon/.cache/carbon-lp1-bin/stage2-wave2/simple`):** `sha256=6067e68c0068c917dc4c9b1bf20b69a7a813db32ffe7d15f5a7be13a5db7d7f2`
- **Scope:** Essential P1 open todos `#1530`, `#1583`, `#781`, and honesty check on `#1503`.

## Summary Table

| Todo | Area | Prior Status | New Status | Disposition |
|------|------|--------------|------------|-------------|
| `#1530` | `compiler` | `open` | `closed` | `completed` |
| `#1583` | `ci` | `open` | `verification_pending` | (awaiting next green GH `required-gates.yml` run on `release/1.0.0`) |
| `#781` | `package` | `open` | `verification_pending` | (awaiting real `candidate-*` archive + Simple-owned HTTPS transport download) |
| `#1503` | `infra` | `open` | `open` (untouched) | (host check recorded below; `bin/release/` absent) |

## `#1530` — `open` -> `closed` (`completed`)

Linked bug `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14` (`doc/08_tracking/bug/db/caret_cs_jit_lane_never_frees_rss_growth_2026-11-14.sdn`) is already **`closed`** (2026-12-28, `source_sha=ab7d896fbff4ce94440bfb3ac3b066595b276368`, `artifact_digest=92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`):
- Prior bug receipt `rcpt_blk1_cs_live_rc3_20261228`: `test/01_unit/compiler/50.mir/caret_cs_live_loop_rss_repro_spec.spl` `1/1 PASS` (`RC=3 delta=80 KiB [88/80/76] vs RC=0 delta=2479532 KiB`, 30,994x reduction).
- Prior bug receipt `rcpt_blk1_jit_repro_20261228`: `test/01_unit/compiler/mir/jit_caret_string_rss_repro_spec.spl` `2/2 PASS`.

Fresh re-runs on `origin/release/1.0.0` (`838b21d4924c18970c9bc32a0f872831f8be3c84`) covering all 4 `todo_acceptance` criteria:
1. `crit_1530_jit_repro` — `test/01_unit/compiler/mir/jit_caret_string_rss_repro_spec.spl` (`SIMPLE_LIB=src bin/simple test --mode=interpreter`, `8fa24ec3...`): **2/2 PASS**.
2. `crit_1530_named_struct_temp` — `test/01_unit/compiler/50.mir/named_literal_arg_temp_free_spec.spl` (`SIMPLE_LIB=src bin/simple test --mode=interpreter`, `8fa24ec3...`): **2/2 PASS**.
3. `crit_1530_rc3_redundancy` — `test/01_unit/compiler/50.mir/native_rc_level3_redundancy_spec.spl` (`SIMPLE_LIB=src bin/simple test --mode=interpreter`, `8fa24ec3...`): **5/5 PASS**.
4. `crit_1530_native_cs_flat` — `test/01_unit/compiler/mir/native_rc_level3_struct_temp_spec.spl` (`SIMPLE_LIB=src SIMPLE_NATIVE_COMPILER=.../stage2-wave2/simple stage2-wave2/simple run`, `6067e68c...`, native AOT LLVM, `SIMPLE_NATIVE_TEXT_RC=3`, `MallocScribble=1 MallocGuardEdges=1`): **1/1 PASS** (`s1=40005400000 s2=3240048600000 bad=0 ksum=5550 first=5 flat=1`).

Note on `caret_cs_live_loop_rss_repro_spec.spl` replay:
- Running `stage2-wave2/simple run test/01_unit/compiler/50.mir/caret_cs_live_loop_rss_repro_spec.spl` uncached hit `timeout 300` while HIR-lowering `35/787` modules.
- Commits touching `src/compiler/50.mir/array_move/rc_retain_v1.spl` and `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` between `ab7d896fbff4` and `838b21d4924c` (`c93c943ed9da`, `235eb87efd53`, `f2a6c62b7d15`, `465566b780f2`, `ac8fe54a3eb0`, `743d4811076c`) are the closure commit and follow-up RC=3 improvements. Blocker `blk_w5_1530_blocked_bug` is removed and `#1530` is closed as `completed`.

## `#1583` — `open` -> `verification_pending`

Inspected failed `Required Gates` run `50945849536` (job `157272969059`, PR #19437, head `11478a5d6453ad7a2e337443c417ad8f6733eee2`, merged 2026-12-22; PR #19414 also merged 2026-12-22).

The failing step `Fast push-tier and contract gates on the PR range` failed on exactly 3 rows:
1. `local-shs-host-constructs` (`scripts/check/check-prores-dc-aarch64-neon.shs`, `scripts/check/run-whole-test-lanes.shs`).
2. `local-cli-help-surface-codegen` (`dispatch-hash-drift`).
3. `push-runtime-api-regression` (6 removed symbols: `rt_mlkem_ntt_simd_backend`, `rt_mlkem_ntt_simd_batch`, `rt_mlkem_ntt_simd_hits`, `rt_mlkem_ntt_simd_observed_rvv_vlen_bits`, `rt_mlkem_ntt_simd_reset`, `rt_value_as_int_wide`).

Re-ran all 3 gates + selftests on `origin/release/1.0.0` (`838b21d4924c18970c9bc32a0f872831f8be3c84`):
- `sh scripts/check/check-shs-host-constructs.shs --selftest`: **PASS** (6 fixtures).
- `sh scripts/check/check-shs-host-constructs.shs`: **PASS** (`2789 script(s) checked, 563 baselined file(s), 0 regressed`).
- `sh scripts/check/check-cli-help-surface-codegen.shs --selftest`: **PASS** (5 fixtures, 1 green, 4 red).
- `sh scripts/check/check-cli-help-surface-codegen.shs`: **PASS** (`cli_help_surface_codegen=PASS detail=current commands=148 log_flags=13 runtime_flags=20`).
- `sh scripts/check/check-runtime-api-regression-push.shs 55f0f7cff226144284f0b2fd5727e58eb87c79ae..838b21d4924c18970c9bc32a0f872831f8be3c84`: **PASS** (`selftest 6/6 fixtures correct`; `3685 symbol(s) checked, 0 removed`).
- `sh scripts/check/check-runtime-api-regression-push.shs 11478a5d6453ad7a2e337443c417ad8f6733eee2..838b21d4924c18970c9bc32a0f872831f8be3c84`: **PASS** (`3685 symbol(s) checked, 0 removed`).
- Symbol presence check in `src/`: `rt_mlkem_ntt_simd_{backend,batch,hits,observed_rvv_vlen_bits,reset}` in 11 files each, `rt_value_as_int_wide` in 34 files.

Also inspected GH workflow runs:
- `required-gates.yml` run `50834536103` (`release/1.0.0`, `workflow_dispatch`, 2026-12-21, `4af595689489`): `success` (predates PR #19414/#19437 on 2026-12-22).
- `simpleos-build.yml` run `52130052379` (`release/1.0.0`, `push`, 2026-12-27, `e0d7383d7cc4`): `cancelled` (not a structural failure).

Moved `#1583` `open` -> `verification_pending` (kept `confidence=candidate` honestly until the next green GH Actions `required-gates.yml` run on `release/1.0.0` confirms CI-side pass).

## `#781` — `open` -> `verification_pending`

Fresh unit spec runs on `origin/release/1.0.0` (`838b21d4924c18970c9bc32a0f872831f8be3c84`, `SIMPLE_LIB=src bin/simple test --mode=interpreter`, `8fa24ec3...`):
- `test/01_unit/app/release/archived_candidate_preflight_spec.spl`: **11/11 PASS**.
- `test/01_unit/app/pkg/registry_github_artifact_spec.spl`: **3/3 PASS**.
- Total: **14/14 PASS**.

Live authenticated read-only GitHub Actions artifact API GET (`gh api`, no tokens logged or printed):
- `gh api repos/ormastes/simple/actions/artifacts?per_page=5` -> **HTTP 200**, `total_count=10483`.
- `gh api repos/ormastes/simple/actions/artifacts/18130335916` -> **HTTP 200**:
  - `id`: `18130335916`
  - `name`: `platform-tools-darwin-arm64-s6`
  - `size_in_bytes`: `337138`
  - `expired`: `false`
  - `digest`: `sha256:5b41c0d7743fd123ae116420a3e01d8383a6ed27d573f2b78f6aacb6074b04af`
  - `workflow_run.id`: `52434007107` (`head_branch=release/1.0.0`, `head_sha=ace0789040d433b694c3a8368e98f8dfadbe390e`)
- Searched latest 100 artifacts for `candidate-*`: `0` matches (`[]`).

Code inspection of `src/app/release/archived_candidate_preflight.spl`:
- Implements pure planning, pin validation, metadata/qualification verification, private spooling (`spool_archived_candidate_artifact_v1`), and bounded extraction (`extract_spooled_archived_candidate_v1`).
- Does **not** itself perform an authenticated HTTPS GET download of a GitHub Actions runner artifact archive (no `Authorization:` header in `archived_candidate_preflight.spl`; only `src/app/release/github.spl:64` carries `Authorization: Bearer`).

Moved `#781` `open` -> `verification_pending` honestly (not `closed`): local preflight specs pass (14/14) and host `gh api` authenticated metadata GET works, but `crit_781_authenticated_gh_actions_get` remains `not_run` pending a real `candidate-*` artifact and Simple-owned authenticated HTTPS archive download receipt.

## `#1503` — Honesty Check (left `open`, row untouched)

Observed host state on `linux_aarch64`:
- `/home/yoon/dev/simple/bin/simple_mcp_server` and `/home/yoon/dev/simple/bin/simple_lsp_mcp_server` wrapper scripts **exist**.
- `/home/yoon/dev/simple/bin/release/` does **not** exist (`bin/simple` points to Rust seed `bin/local/simple`).
- `codex` is installed (`/home/yoon/.local/bin/codex`) and `codex login status` reports `Logged in using ChatGPT`.
- `~/.codex/config.toml` lists `[mcp_servers.spipe]`, `[mcp_servers.simple-mcp]`, `[mcp_servers.simple-lsp-mcp]`.
- `kimi` is installed (`/home/yoon/.kimi-code/bin/kimi`) and `~/.kimi-code/mcp.json` lists `['simple-mcp', 'simple-lsp-mcp', 'spipe']`.
- Because `bin/release/` pure-Simple MCP binaries are absent on this host and no fresh `config/mcp/install.shs` run or live MCP registration smoke was performed, `#1503` is left `open` without modifying its row.
