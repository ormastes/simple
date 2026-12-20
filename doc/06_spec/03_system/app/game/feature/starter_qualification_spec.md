# Starter Qualification & Desktop Export AOT Gate

> This specification qualifies the canonical 2D (**Coin Garden**) and 3D (**Sky Steps**)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Starter Qualification & Desktop Export AOT Gate

This specification qualifies the canonical 2D (**Coin Garden**) and 3D (**Sky Steps**)

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-QUAL-001 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/starter_qualification_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification qualifies the canonical 2D (**Coin Garden**) and 3D (**Sky Steps**)
starter examples from static syntax checking through clean-host standalone desktop export
and fail-closed AOT builder gating.

## Scope, Assumptions and Preconditions
- **Scope:** `bin/simple check --syntax-only`, portable desktop export (`--target desktop`),
  clean-host `run_game.sh` execution under `SIMPLE_GAME_HEADLESS=1`, and `--aot` fail-closed
  rejection when only the Rust bootstrap seed is present.
- **Preconditions:** `SIMPLE_LIB` pointing at `src/lib`, writable `/tmp` scratch directories,
  and `bin/simple` (or `SIMPLE_BINARY`) executable on the host.

## Overview
Verifies four qualification gates against the live example trees:
1. Syntax-only static check passes on both `coin_garden/src/main.spl` and `sky_steps/src/main.spl`
   (note: semantic `bin/simple check` without `--syntax-only` currently fails on single-file
   HIR lowering with `missing module surface for std.game*`; full import-closure compilation
   and execution is verified by launching the exported bundles below).
2. `simple game export --target desktop` on Coin Garden emits `export_manifest.sdn` with
   `renderer_provider: "cpu-renderer-2d"` and `aot_compiled: false`, and `run_game.sh` exits
   `0` from `/tmp` under `SIMPLE_GAME_HEADLESS=1`.
3. `simple game export --target desktop` on Sky Steps emits `export_manifest.sdn` with
   `renderer_provider: "forward-renderer-3d"` and `aot_compiled: false`, and `run_game.sh` exits
   `0` from `/tmp` under `SIMPLE_GAME_HEADLESS=1`.
4. `simple game export --target desktop --aot` fails closed with exit code `2` and
   `GAME-EXPORT-004` when `SIMPLE_BUILD_COMPILER` points to the Rust seed `bin/simple`.

## Syntax
```simple
use app.game.export.{cmd_export, cmd_export_with_aot}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple check --syntax-only \
  examples/11_advanced/game2d/coin_garden/src/main.spl \
  examples/11_advanced/game3d/sky_steps/src/main.spl
(cd examples/11_advanced/game2d/coin_garden && \
  bin/simple src/app/game/main.spl -- export --target desktop --out /tmp/coin_garden_bundle)
(cd /tmp && env SIMPLE_GAME_HEADLESS=1 /tmp/coin_garden_bundle/run_game.sh)
```

## Troubleshooting and Evidence
- `GAME-EXPORT-004` indicates `scripts/lib/simple-compiler-select.shs --builder-target <triple>`
  found no admitted self-hosted `native-build` compiler on the host; omit `--aot` for a
  portable desktop bundle or run bootstrap first.
- Retained evidence: `doc/09_report/2026/12/simple_game_framework_perf_baseline_2026-12-06.md`
  Section 4 records measured check, clean-host launch, and builder-selection timings.
- Generation history: verified against `release/1.0.0` via `spipe-docgen` (`0 stubs`).

## Compatibility and limitations
Runs against `examples/11_advanced/game2d/coin_garden` and `examples/11_advanced/game3d/sky_steps`
writing only to temporary `/tmp` directories that are deleted after each scenario.

## Scenarios

### Starter Qualification & Desktop Export AOT Gate (REQ-GAME-001, NFR-GAME-006)

#### passes syntax-only static check on Coin Garden and Sky Steps entrypoints

- Run simple check --syntax-only across coin_garden and sky_steps mains
   - Expected: rc_chk equals `0)  # oracle: syntax-only check exits 0 when both starter mains parse cleanly`
   - Expected: err_chk does not contain `error:`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
# @req REQ-GAME-005
# @req REQ-GAME-007
step("Run simple check --syntax-only across coin_garden and sky_steps mains")
val repo = cwd()
val rt = _qual_runtime(repo)
val cmd = "SIMPLE_LIB='{repo}/src/lib' '{rt}' check --syntax-only examples/11_advanced/game2d/coin_garden/src/main.spl examples/11_advanced/game3d/sky_steps/src/main.spl"
val (out_chk, err_chk, rc_chk) = process_run("/bin/sh", ["-c", cmd])
expect(rc_chk).to_equal(0)  # oracle: syntax-only check exits 0 when both starter mains parse cleanly
expect(out_chk).to_contain("Syntax-only check passed (2 file(s))")
expect(err_chk.contains("error:")).to_equal(false)
```

</details>

#### exports Coin Garden portable desktop bundle and runs cleanly from /tmp

- Export Coin Garden desktop bundle and launch run_game.sh headless from /tmp
   - Expected: rc_exp equals `0)  # oracle: CLI desktop export exits 0 on valid 2D starter`
   - Expected: file_exists("{tmp_2d}/export_manifest.sdn") is true
   - Expected: file_exists("{tmp_2d}/run_game.sh") is true
   - Expected: rc_run equals `0)  # oracle: clean-host run_game.sh exits 0 under SIMPLE_GAME_HEADLESS=1`
   - Expected: out_run does not contain `error`
   - Expected: err_run does not contain `GameError`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
# @req REQ-GAME-005
# @req NFR-GAME-006
step("Export Coin Garden desktop bundle and launch run_game.sh headless from /tmp")
val repo = cwd()
val rt = _qual_runtime(repo)
val tmp_2d = "/tmp/simple_game_qual_coin_garden"
val _ = dir_remove_all(tmp_2d)
val cmd_exp = "cd '{repo}/examples/11_advanced/game2d/coin_garden' && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- export --target desktop --out '{tmp_2d}'"
val (out_exp, err_exp, rc_exp) = process_run("/bin/sh", ["-c", cmd_exp])
expect(rc_exp).to_equal(0)  # oracle: CLI desktop export exits 0 on valid 2D starter
expect(out_exp).to_contain("provider=cpu-renderer-2d")
expect(out_exp).to_contain("aot=false")
expect(file_exists("{tmp_2d}/export_manifest.sdn")).to_equal(true)
expect(file_exists("{tmp_2d}/run_game.sh")).to_equal(true)
val man = file_read_text("{tmp_2d}/export_manifest.sdn")
expect(man).to_contain("renderer_provider: \"cpu-renderer-2d\"")
expect(man).to_contain("aot_compiled: false")
expect(man).to_contain("editor_linked: false")
expect(man).to_contain("game_net_linked: false")
val cmd_run = "cd /tmp && env SIMPLE_GAME_HEADLESS=1 '{tmp_2d}/run_game.sh'"
val (out_run, err_run, rc_run) = process_run("/bin/sh", ["-c", cmd_run])
expect(rc_run).to_equal(0)  # oracle: clean-host run_game.sh exits 0 under SIMPLE_GAME_HEADLESS=1
expect(out_run.contains("error")).to_equal(false)
expect(err_run.contains("GameError")).to_equal(false)
val _ = dir_remove_all(tmp_2d)
```

</details>

#### exports Sky Steps portable desktop bundle and runs cleanly from /tmp

- Export Sky Steps desktop bundle and launch run_game.sh headless from /tmp
   - Expected: rc_exp equals `0)  # oracle: CLI desktop export exits 0 on valid 3D starter`
   - Expected: file_exists("{tmp_3d}/export_manifest.sdn") is true
   - Expected: file_exists("{tmp_3d}/run_game.sh") is true
   - Expected: rc_run equals `0)  # oracle: clean-host run_game.sh exits 0 under SIMPLE_GAME_HEADLESS=1`
   - Expected: out_run does not contain `error`
   - Expected: err_run does not contain `GameError`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
# @req REQ-GAME-007
# @req REQ-GAME-010
# @req NFR-GAME-006
step("Export Sky Steps desktop bundle and launch run_game.sh headless from /tmp")
val repo = cwd()
val rt = _qual_runtime(repo)
val tmp_3d = "/tmp/simple_game_qual_sky_steps"
val _ = dir_remove_all(tmp_3d)
val cmd_exp = "cd '{repo}/examples/11_advanced/game3d/sky_steps' && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- export --target desktop --out '{tmp_3d}'"
val (out_exp, err_exp, rc_exp) = process_run("/bin/sh", ["-c", cmd_exp])
expect(rc_exp).to_equal(0)  # oracle: CLI desktop export exits 0 on valid 3D starter
expect(out_exp).to_contain("provider=forward-renderer-3d")
expect(out_exp).to_contain("aot=false")
expect(file_exists("{tmp_3d}/export_manifest.sdn")).to_equal(true)
expect(file_exists("{tmp_3d}/run_game.sh")).to_equal(true)
val man = file_read_text("{tmp_3d}/export_manifest.sdn")
expect(man).to_contain("renderer_provider: \"forward-renderer-3d\"")
expect(man).to_contain("aot_compiled: false")
expect(man).to_contain("editor_linked: false")
expect(man).to_contain("game_net_linked: false")
val cmd_run = "cd /tmp && env SIMPLE_GAME_HEADLESS=1 '{tmp_3d}/run_game.sh'"
val (out_run, err_run, rc_run) = process_run("/bin/sh", ["-c", cmd_run])
expect(rc_run).to_equal(0)  # oracle: clean-host run_game.sh exits 0 under SIMPLE_GAME_HEADLESS=1
expect(out_run.contains("error")).to_equal(false)
expect(err_run.contains("GameError")).to_equal(false)
val _ = dir_remove_all(tmp_3d)
```

</details>

#### fails closed with GAME-EXPORT-004 when --aot is invoked with Rust seed

- Invoke export --target desktop --aot with SIMPLE_BUILD_COMPILER pointing to Rust seed
   - Expected: rc_aot equals `2)  # oracle: fail-closed AOT gate returns CLI exit code 2 when only Rust see... (full value in folded executable source)`
   - Expected: file_exists("{tmp_aot}/bin/game_app") is false
   - Expected: file_exists("{tmp_aot}/export_manifest.sdn") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
# @req REQ-GAME-010
step("Invoke export --target desktop --aot with SIMPLE_BUILD_COMPILER pointing to Rust seed")
val repo = cwd()
val rt = _qual_runtime(repo)
val tmp_aot = "/tmp/simple_game_qual_aot_gate"
val _ = dir_remove_all(tmp_aot)
val cmd_aot = "cd '{repo}/examples/11_advanced/game2d/coin_garden' && SIMPLE_BUILD_COMPILER='{rt}' SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- export --target desktop --aot --out '{tmp_aot}'"
val (out_aot, err_aot, rc_aot) = process_run("/bin/sh", ["-c", cmd_aot])
val combined = out_aot + "\n" + err_aot
expect(rc_aot).to_equal(2)  # oracle: fail-closed AOT gate returns CLI exit code 2 when only Rust seed is available
expect(combined).to_contain("GAME-EXPORT-004")
expect(file_exists("{tmp_aot}/bin/game_app")).to_equal(false)
expect(file_exists("{tmp_aot}/export_manifest.sdn")).to_equal(false)
val _ = dir_remove_all(tmp_aot)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
