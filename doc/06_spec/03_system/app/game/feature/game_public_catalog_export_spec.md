# Game Public Catalog, Provenance & Offline Export Smoke

> Release-gate SPipe spec verifying TODO 1575: all 8 public-release game titles

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Game Public Catalog, Provenance & Offline Export Smoke

Release-gate SPipe spec verifying TODO 1575: all 8 public-release game titles

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-PUBLIC-CATALOG-025 |
| Category | Game SDK |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Source | `test/03_system/app/game/feature/game_public_catalog_export_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Release-gate SPipe spec verifying TODO 1575: all 8 public-release game titles
(G1–G8) are unique and free of flagged working-title collisions, all 8 example
projects ship matching `data/provenance.sdn` manifests, all 8 new CLI templates
plus the 3 legacy templates scaffold valid self-contained projects, and offline
desktop export packages `data/provenance.sdn` and records provenance metadata
in `export_manifest.sdn`.

## Scope, Assumptions and Preconditions
- **Scope:** `src/lib/common/game/public_catalog.spl`,
  `examples/11_advanced/game{2d,3d}/*/data/provenance.sdn`,
  `src/app/game/templates.spl`, `src/app/game/new.spl`, `src/app/game/main.spl`,
  and `src/app/game/export.spl`.
- **Preconditions:** `SIMPLE_LIB=src` and pure-Simple `bin/simple`.

## Overview
1. Check uniqueness, non-collision, lookup helpers, and license/origin fields
   across all 8 `GameCatalogEntry` records.
2. Validate `data/provenance.sdn` in all 8 example directories against
   `game_provenance_sdn(entry)` and `parse_with_spans`.
3. Validate `template_supported` and `template_files_for` for all 8 new
   templates and all 3 legacy templates.
4. Run desktop export for all 8 examples (G1–G8) into temporary directories and
   verify `export_manifest.sdn`, SHA-256 rows, `data/provenance.sdn`, and
   `run_game.sh`; also confirm a project without `data/provenance.sdn` records
   `provenance_included: false`.

## Syntax
```simple
use std.game.{game_public_catalog, game_catalog_by_fixture, game_catalog_by_template, game_provenance_sdn}
use app.game.templates.{template_supported, template_files_for}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple test test/03_system/app/game/feature/game_public_catalog_export_spec.spl
```

## Troubleshooting and Evidence
- Missing `provenance_included: true` indicates `src/app/game/export.spl` did
  not detect or parse `data/provenance.sdn`.
- Template validation failures indicate a mismatch between `data/game.sdn`,
  startup scene `.sdn`, or `std.*`-only import rules in `src/app/game/templates.spl`.

## Compatibility and limitations
Offline desktop export is validated on the current host; formal external
trademark registry filing remains tracked honestly as
`renamed_pending_formal_registry_filing`.

## Scenarios

### Game public catalog, provenance, templates & offline export

#### exposes 8 unique public titles free of colliding working titles

- Verify catalog size, uniqueness, and metadata fields
   - Expected: entries.len() equals `8`
   - Expected: game_catalog_public_titles_unique() is true
   - Expected: game_catalog_collides_with_flagged_working_title(flagged[fi]) is true
   - Expected: game_catalog_collides_with_flagged_working_title("  coin garden  ") is true
   - Expected: game_catalog_collides_with_flagged_working_title(e.public_title) is false
   - Expected: e.origin equals `original-simple-sdk`
   - Expected: e.license equals `MIT-0`
   - Expected: e.trademark_clearance equals `renamed_pending_formal_registry_filing`
- Verify legacy template aliases resolve to G1 and G4 and unknown IDs return None
   - Expected: game_catalog_by_template("platformer-2d").unwrap().fixture_id equals `G1`
   - Expected: game_catalog_by_template("obstacle-course-3d").unwrap().fixture_id equals `G4`
   - Expected: game_catalog_by_fixture("G99") == None is true
   - Expected: game_catalog_by_template("nonexistent-template") == None is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify catalog size, uniqueness, and metadata fields")
val entries = game_public_catalog()
expect(entries.len()).to_equal(8)
expect(game_catalog_public_titles_unique()).to_equal(true)

val flagged: [text] = [
    "Coin Garden",
    "Lantern Borough",
    "Sky Steps",
    "Cloud Circuit",
    "Signal Relay",
    "Swarm Garden"
]
var fi: i64 = 0
while fi < flagged.len():
    expect(game_catalog_collides_with_flagged_working_title(flagged[fi])).to_equal(true)
    fi = fi + 1
expect(game_catalog_collides_with_flagged_working_title("  coin garden  ")).to_equal(true)

var i: i64 = 0
while i < entries.len():
    val e = entries[i]
    expect(game_catalog_collides_with_flagged_working_title(e.public_title)).to_equal(false)
    expect(e.origin).to_equal("original-simple-sdk")
    expect(e.license).to_equal("MIT-0")
    expect(e.trademark_clearance).to_equal("renamed_pending_formal_registry_filing")
    match game_catalog_by_fixture(e.fixture_id):
        case Some(found): expect(found.public_title).to_equal(e.public_title)
        case None: expect("None").to_equal(e.fixture_id)
    match game_catalog_by_template(e.template_id):
        case Some(found_t): expect(found_t.fixture_id).to_equal(e.fixture_id)
        case None: expect("None").to_equal(e.template_id)
    i = i + 1

step("Verify legacy template aliases resolve to G1 and G4 and unknown IDs return None")
expect(game_catalog_by_template("platformer-2d").unwrap().fixture_id).to_equal("G1")
expect(game_catalog_by_template("obstacle-course-3d").unwrap().fixture_id).to_equal("G4")
expect(game_catalog_by_fixture("G99") == None).to_equal(true)
expect(game_catalog_by_template("nonexistent-template") == None).to_equal(true)
```

</details>

#### ships valid data/provenance.sdn matching game_provenance_sdn for all 8 examples

- Read and parse data/provenance.sdn across G1-G8 example projects
   - Expected: file_exists(prov_path) is true
   - Expected: content equals `game_provenance_sdn(e)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read and parse data/provenance.sdn across G1-G8 example projects")
val entries = game_public_catalog()
var i: i64 = 0
while i < entries.len():
    val e = entries[i]
    val prov_path = "{e.example_dir}/data/provenance.sdn"
    expect(file_exists(prov_path)).to_equal(true)
    val content = file_read_text(prov_path)
    expect(content).to_equal(game_provenance_sdn(e))
    expect(content).to_contain("fixture_id: \"{e.fixture_id}\"")
    expect(content).to_contain("public_title: \"{e.public_title}\"")
    expect(content).to_contain("license: \"MIT-0\"")
    match parse_with_spans(content):
        case Ok(_): pass_do_nothing
        case Err(err): expect("parse error: {err}").to_equal("ok")
    i = i + 1
```

</details>

#### scaffolds valid projects for all 8 public templates and all 3 legacy templates

- Verify all 8 catalog templates produce valid manifests, scenes, provenance, and std-only main.spl
   - Expected: template_supported("does-not-exist") is false
   - Expected: _validate_template(e.template_id, e.dimension, e.public_title) is true
- Verify all 3 legacy starter templates remain backward compatible with provenance.sdn
   - Expected: _validate_template("hello-2d", 2, "Hello") is true
   - Expected: _validate_template("platformer-2d", 2, "Coin Garden") is true
   - Expected: _validate_template("obstacle-course-3d", 3, "Sky Steps") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify all 8 catalog templates produce valid manifests, scenes, provenance, and std-only main.spl")
expect(template_supported("does-not-exist")).to_equal(false)
val entries = game_public_catalog()
var i: i64 = 0
while i < entries.len():
    val e = entries[i]
    expect(_validate_template(e.template_id, e.dimension, e.public_title)).to_equal(true)
    i = i + 1

step("Verify all 3 legacy starter templates remain backward compatible with provenance.sdn")
expect(_validate_template("hello-2d", 2, "Hello")).to_equal(true)
expect(_validate_template("platformer-2d", 2, "Coin Garden")).to_equal(true)
expect(_validate_template("obstacle-course-3d", 3, "Sky Steps")).to_equal(true)
```

</details>

#### exports all 8 example games with provenance metadata and hashes and flags missing provenance

- Run offline desktop export for G1-G8 examples
   - Expected: rc equals `0`
   - Expected: file_exists("{out_dir}/export_manifest.sdn") is true
   - Expected: file_exists("{out_dir}/data/provenance.sdn") is true
   - Expected: file_exists("{out_dir}/run_game.sh") is true
- Verify export without data/provenance.sdn emits provenance_included: false
   - Expected: cmd_new_with_template(no_prov_proj, "hello-2d") equals `0`
   - Expected: np_rc equals `0`
   - Expected: file_exists("{no_prov_out}/data/provenance.sdn") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val repo = cwd()
val rt = _runtime_bin(repo)
val tmp_root = _fresh_tmp_dir("exports")
val entries = game_public_catalog()

step("Run offline desktop export for G1-G8 examples")
var i: i64 = 0
while i < entries.len():
    val e = entries[i]
    val out_dir = "{tmp_root}/{e.fixture_id}"
    val cmd = "cd '{repo}/{e.example_dir}' && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src' '{rt}' '{repo}/src/app/game/main.spl' -- export --target desktop --out '{out_dir}'"
    val (out_txt, err_txt, rc) = process_run("/bin/sh", ["-c", cmd])
    if rc != 0:
        print "EXPORT FAILED for {e.fixture_id}: {out_txt}\n{err_txt}"
    expect(rc).to_equal(0)
    expect(file_exists("{out_dir}/export_manifest.sdn")).to_equal(true)
    expect(file_exists("{out_dir}/data/provenance.sdn")).to_equal(true)
    expect(file_exists("{out_dir}/run_game.sh")).to_equal(true)
    val man = file_read_text("{out_dir}/export_manifest.sdn")
    expect(man).to_contain("provenance_included: true")
    expect(man).to_contain("public_title: \"{e.public_title}\"")
    expect(man).to_contain("license: \"MIT-0\"")
    expect(man).to_contain("data/provenance.sdn, ")
    expect(man).to_contain("data/game.sdn, ")
    i = i + 1

step("Verify export without data/provenance.sdn emits provenance_included: false")
val no_prov_proj = "{tmp_root}/no_prov_proj"
val no_prov_out = "{tmp_root}/no_prov_out"
expect(cmd_new_with_template(no_prov_proj, "hello-2d")).to_equal(0)
val _ = process_run("rm", ["-f", "{no_prov_proj}/data/provenance.sdn"])
val cmd_np = "cd '{no_prov_proj}' && SIMPLE_BINARY='{rt}' SIMPLE_LIB='{repo}/src' '{rt}' '{repo}/src/app/game/main.spl' -- export --target desktop --out '{no_prov_out}'"
val (_np_o, _np_e, np_rc) = process_run("/bin/sh", ["-c", cmd_np])
expect(np_rc).to_equal(0)
val np_man = file_read_text("{no_prov_out}/export_manifest.sdn")
expect(np_man).to_contain("provenance_included: false")
expect(file_exists("{no_prov_out}/data/provenance.sdn")).to_equal(false)

val _ = dir_remove_all(tmp_root)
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
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`


</details>
