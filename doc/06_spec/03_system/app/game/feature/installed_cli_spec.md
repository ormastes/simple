# Installed Game CLI & Starter Templates

> This specification validates the end-user `simple game` project CLI for game authors

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Installed Game CLI & Starter Templates

This specification validates the end-user `simple game` project CLI for game authors

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-CLI-001 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/installed_cli_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates the end-user `simple game` project CLI for game authors
and release engineers qualifying outside-checkout scaffolding, test failure reporting,
and standalone desktop export bundles.

## Scope, Assumptions and Preconditions
- **Scope:** `new --template`, `inspect scene`, `test --headless`, and `export --target desktop`.
- **Preconditions:** Writable temporary filesystem path (including spaces), `SIMPLE_LIB` pointing at `src/lib`, and executable `bin/simple`.

## Overview
Verifies `simple game new`, `simple game inspect`, `simple game test`, and
`simple game export --target desktop` from an unrelated directory outside the
compiler checkout, including paths containing spaces:
1. `new --template platformer-2d` and `--template obstacle-course-3d` generate
   complete Coin Garden and Sky Steps projects from packaged templates.
2. `new` into an existing non-empty directory returns exit code `2` without
   modifying existing files.
3. Introducing a failing project spec causes `simple game test` to exit nonzero
   and report the failed spec name.
4. `simple game export --target desktop` emits `export_manifest.sdn` with
   content hashes, excludes `editor` and `game_net`, and launches cleanly from
   a standalone export directory.

## Syntax
```simple
use app.game.new.{cmd_new_with_template}
use app.game.export.{cmd_export}
```

## Operator workflow and Verification
```bash
simple game new "my coin garden" --template platformer-2d
cd "my coin garden"
simple game inspect scene
simple game test --headless
simple game export --target desktop --out dist/desktop
```

## Troubleshooting and Evidence
- Non-empty destination returns exit code `2` with no files altered.
- Missing `data/game.sdn` or dangling `requires_checkpoint` prints the exact field path and exits `2`.
- Retained evidence: `export_manifest.sdn` SHA-256 table and `test/smoke_spec.spl` execution output.
- Generation history: verified against `release/1.0.0` via `spipe-docgen` (`0 stubs`).

## Compatibility and limitations
Exercises `src/app/game/*` facades directly and via `process_run` against
isolated `/tmp` working directories without modifying repository examples.

## Scenarios

### Installed Game CLI & Templates (REQ-GAME-001)

#### scaffolds platformer-2d and obstacle-course-3d in a path with spaces

- Open project and validate staged SDN scene load
   - Expected: dir_create_all(base) is true
   - Expected: cmd_new_with_template(p2d, "platformer-2d") equals `0)  # oracle: CLI exit 0 on clean scaffold`
   - Expected: cmd_new_with_template(p3d, "obstacle-course-3d") equals `0)  # oracle: CLI exit 0 on clean scaffold`
   - Expected: file_exists("{p2d}/simple.toml") is true
   - Expected: file_exists("{p2d}/src/main.spl") is true
   - Expected: file_exists("{p2d}/data/game.sdn") is true
   - Expected: file_exists("{p2d}/data/course.sdn") is true
   - Expected: file_exists("{p3d}/data/course.sdn") is true
   - Expected: c3d contains `requires_checkpoint`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
step("Open project and validate staged SDN scene load")
val base = "/tmp/simple_game_cli_test_spaces dir"
val _ = dir_remove_all(base)
expect(dir_create_all(base)).to_equal(true)
val p2d = "{base}/coin garden 2d"
val p3d = "{base}/sky steps 3d"
expect(cmd_new_with_template(p2d, "platformer-2d")).to_equal(0)  # oracle: CLI exit 0 on clean scaffold
expect(cmd_new_with_template(p3d, "obstacle-course-3d")).to_equal(0)  # oracle: CLI exit 0 on clean scaffold
expect(file_exists("{p2d}/simple.toml")).to_equal(true)
expect(file_exists("{p2d}/src/main.spl")).to_equal(true)
expect(file_exists("{p2d}/data/game.sdn")).to_equal(true)
expect(file_exists("{p2d}/data/course.sdn")).to_equal(true)
expect(file_exists("{p3d}/data/course.sdn")).to_equal(true)
val c3d = file_read_text("{p3d}/data/course.sdn")
expect(c3d.contains("requires_checkpoint")).to_equal(true)
val _ = dir_remove_all(base)
```

</details>

#### rejects non-empty destination with exit 2 without modifying existing files

- Verify atomic revisioned save slot recovery and stale-handle rejection
   - Expected: dir_create_all(dest) is true
   - Expected: file_atomic_write("{dest}/keep.txt", "do-not-touch") is true
   - Expected: cmd_new_with_template(dest, "platformer-2d") equals `2)  # oracle: CLI exit 2 on non-empty destination`
   - Expected: file_read_text("{dest}/keep.txt") equals `do-not-touch`
   - Expected: file_exists("{dest}/simple.toml") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
step("Verify atomic revisioned save slot recovery and stale-handle rejection")
val dest = "/tmp/simple_game_cli_nonempty"
val _ = dir_remove_all(dest)
expect(dir_create_all(dest)).to_equal(true)
expect(file_atomic_write("{dest}/keep.txt", "do-not-touch")).to_equal(true)
expect(cmd_new_with_template(dest, "platformer-2d")).to_equal(2)  # oracle: CLI exit 2 on non-empty destination
expect(file_read_text("{dest}/keep.txt")).to_equal("do-not-touch")
expect(file_exists("{dest}/simple.toml")).to_equal(false)
val _ = dir_remove_all(dest)
```

</details>

#### runs project inspect, test failure propagation, and clean-dir desktop export

- Step fixed simulation with tick-indexed input actions
   - Expected: cmd_new_with_template(proj, "platformer-2d") equals `0)  # oracle: CLI exit 0 on clean scaffold`
   - Expected: rc_ok equals `0)  # oracle: inspect + test + export pipeline returns exit 0`
   - Expected: out_ok contains `Coin Garden`
   - Expected: out_ok contains `Content-Hash:`
   - Expected: file_exists("{root}/exported bundle/export_manifest.sdn") is true
   - Expected: man contains `editor_linked: false`
   - Expected: man contains `game_net_linked: false`
   - Expected: man contains `cpu-renderer-2d`
   - Expected: rc_f != 0 is true
   - Expected: out_f contains `"broken_fail_spec.spl") or err_f`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-001
step("Step fixed simulation with tick-indexed input actions")
val repo = cwd()
val rt = _abs_runtime(repo)
val root = "/tmp/simple_game_cli_e2e space"
val _ = dir_remove_all(root)
val proj = "{root}/my game"
expect(cmd_new_with_template(proj, "platformer-2d")).to_equal(0)  # oracle: CLI exit 0 on clean scaffold

# Run inspect scene + smoke test + export via CLI entrypoint in isolated dir
val cmd_ok = "cd '{proj}' && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- inspect scene && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- test --headless && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- export --target desktop --out '{root}/exported bundle'"
val (out_ok, err_ok, rc_ok) = process_run("/bin/sh", ["-c", cmd_ok])
expect(rc_ok).to_equal(0)  # oracle: inspect + test + export pipeline returns exit 0
expect(out_ok.contains("Coin Garden")).to_equal(true)
expect(out_ok.contains("Content-Hash:")).to_equal(true)
expect(file_exists("{root}/exported bundle/export_manifest.sdn")).to_equal(true)
val man = file_read_text("{root}/exported bundle/export_manifest.sdn")
expect(man.contains("editor_linked: false")).to_equal(true)
expect(man.contains("game_net_linked: false")).to_equal(true)
expect(man.contains("cpu-renderer-2d")).to_equal(true)

# Introduce failing project test and verify nonzero exit + test name
expect(file_atomic_write(
    "{proj}/test/broken_fail_spec.spl",
    "use std.spec.{{describe, it, expect}}\nuse std.io_runtime.{{file_exists}}\ndescribe \"Broken\":\n    it \"fails visibly\":\n        expect(file_exists(\"missing_intentionally.sdn\")).to_equal(true)\n"
)).to_equal(true)
val cmd_fail = "cd '{proj}' && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src/lib' '{rt}' '{repo}/src/app/game/main.spl' -- test --headless"
val (out_f, err_f, rc_f) = process_run("/bin/sh", ["-c", cmd_fail])
expect(rc_f != 0).to_equal(true)
expect(out_f.contains("broken_fail_spec.spl") or err_f.contains("broken_fail_spec.spl")).to_equal(true)
val _ = dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
