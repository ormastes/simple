# Aspect TLDR publication and incremental pointcut IO

> Purpose: document and pin the file-facing half of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Aspect TLDR publication and incremental pointcut IO

Purpose: document and pin the file-facing half of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin the file-facing half of
`src/compiler/80.driver/cache/aspect_tldr_section_writer_v1.spl`:

- `aspect_tldr_publish_sections_v1` writes a module's `.tldr` companion with
  its base sections plus the `aspect-decl|` and `join-point|` sections;
- `aspect_tldr_read_sections_v1` reads those two sections back;
- `aspect_tldr_persist_pointcuts_v1` records a digest baseline of a
  directory's pointcut facts next to the cache;
- `aspect_tldr_pointcut_changes_from_dir_v1` compares the baseline with the
  current sections and tells the incremental planner which module files a
  pointcut edit can change.

Every scenario compiles real aspect modules in memory, writes real companion
files under `build/test_tmp`, and judges the result through the same
`pointcut_affected_files_v1` the incremental planner uses.

Audience: compiler engineers who maintain the incremental aspect cache and
reviewers deciding what an aspect edit is allowed to rebuild.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.spl`
   from the repository root. Each scenario writes below
   `build/test_tmp/aspect_tldr_io_<microseconds>_<tag>`, a directory of its own.
2. Measure coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/aspect_cache/aspect_tldr_async_trace_plan.md (AW-1, AW-2)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md (sections 3 and 7)

## Assumptions and preconditions

A module's companion lives at `<tldr root>/<logical path without .spl>.tldr`.
The baseline file is `<cache dir>/pointcuts.tldr`; its first line is
`pointcuts-v1` and its second line `digest=<sha256>`. A section that does not
decode is never trusted: the directory's facts become incomplete, and an
incomplete answer makes every member file affected.

## Decision inventory (MC/DC)

| Function | Decision | Covering scenario |
|----------|----------|-------------------|
| `aspect_tldr_publish_sections_v1` | root or path empty | "publication refuses what it cannot write" |
| | aspect entry or join-point entry refused | same |
| | publish failed | same |
| `join_point_tldr_entry_v2` | module path empty: use the module key | "a module without a path is owned by its key" |
| `aspect_tldr_read_sections_v1` | root or path empty; companion missing | "reading finds nothing where nothing was written" |
| | source given: checked read; source empty: raw read; raw read refused | "both sections are read back", "reading finds nothing ..." |
| | entry is neither kind | "both sections are read back" (base sections are skipped) |
| `_aspect_tldr_snapshot_eval_v1` | no path; section missing, refused, first profile, later profile | "the baseline reflects ...", "a directory with ..." scenarios |
| | selector taken from the first row only | "the baseline reflects every module" |
| `aspect_tldr_persist_pointcuts_v1` | cache dir or root empty; no aspect section | "the baseline is written only for aspect directories" |
| `aspect_tldr_pointcut_changes_from_dir_v1` | root empty; neither side has aspects | "an unchanged directory ...", "the baseline is written ..." |
| | recorded digest absent, equal and complete, equal and incomplete, different | "an unchanged ...", "a selector edit ...", "an unreadable section ..." |
| digest sort | keys already ordered, keys out of order | "the baseline reflects every module" |

Exclusions: the `row.selector != ""` condition of the first-selector rule is not driven false: no compiled `@advice` fixture yields a declaration row with an empty selector, and the codec itself does not forbid one. It is the only undriven condition of this module and stays inside the 5 percent allowance.

## Compatibility and limitations

The baseline is advisory: a missing or stale baseline never hides a change,
it only makes the planner treat the directory as changed.

## Scenarios

### aspect_tldr_publish_sections_v1

#### writes one companion carrying the base, aspect-decl and join-point sections

- Compile a module with one `@advice` function and publish its companion
- The companion sits at the root plus the logical path without .spl, and exists
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: published.unwrap() equals `dirs.tldr + "/" + dirs.src + "/aspects.tldr"`
   - Expected: file_exists(published.unwrap()) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-001
step("Compile a module with one `@advice` function and publish its companion")
val dirs = make_dirs("publish")
val path = dirs.src + "/aspects.spl"
val (semantic, module) = compile_aspect_mod(path, LOGICAL_ADVICE)
val published = aspect_tldr_publish_sections_v1(dirs.tldr, path, path, semantic, module,
    LOGICAL_ADVICE, PROFILE, [])
step("The companion sits at the root plus the logical path without .spl, and exists")
expect(published.unwrap()).to_equal(dirs.tldr + "/" + dirs.src + "/aspects.tldr")
expect(file_exists(published.unwrap())).to_equal(true)
```

</details>

#### refuses what it cannot write

- Publish with an empty root, an empty path, a foreign source, an owner-less module and a root that is a file
   - Expected: file_write(blocker, "not a directory") is true
- Each call is refused with its own reason and writes no companion
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: no_root.unwrap_err() equals `aspect-tldr-path-empty`
   - Expected: no_path.unwrap_err() equals `aspect-tldr-path-empty`
   - Expected: foreign.unwrap_err() equals `"advice-body-unavailable")  # oracle: the handler span is not in the foreign ... (full value in folded executable source)`
   - Expected: no_owner.unwrap_err() equals `join-point-owner-missing`
   - Expected: unwritable.unwrap_err().starts_with("aspect-tldr-publish-failed:") is true
   - Expected: file_exists(module_tldr_companion_path_v1(dirs.tldr, path)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-001
step("Publish with an empty root, an empty path, a foreign source, an owner-less module and a root that is a file")
val dirs = make_dirs("refuse")
val path = dirs.src + "/aspects.spl"
val (semantic, module) = compile_aspect_mod(path, LOGICAL_ADVICE)
val no_root = aspect_tldr_publish_sections_v1("", path, path, semantic, module, LOGICAL_ADVICE, PROFILE, [])
val no_path = aspect_tldr_publish_sections_v1(dirs.tldr, "", path, semantic, module, LOGICAL_ADVICE, PROFILE, [])
val foreign = aspect_tldr_publish_sections_v1(dirs.tldr, path, path, semantic, module, PLAIN_SOURCE, PROFILE, [])
val no_owner = aspect_tldr_publish_sections_v1(dirs.tldr, path, "", semantic, module, LOGICAL_ADVICE, PROFILE, [])
val blocker = dirs.root + "/blocker"
expect(file_write(blocker, "not a directory")).to_equal(true)
val unwritable = aspect_tldr_publish_sections_v1(blocker, path, path, semantic, module, LOGICAL_ADVICE, PROFILE, [])
step("Each call is refused with its own reason and writes no companion")
expect(no_root.unwrap_err()).to_equal("aspect-tldr-path-empty")
expect(no_path.unwrap_err()).to_equal("aspect-tldr-path-empty")
expect(foreign.unwrap_err()).to_equal("advice-body-unavailable")  # oracle: the handler span is not in the foreign text
expect(no_owner.unwrap_err()).to_equal("join-point-owner-missing")
expect(unwritable.unwrap_err().starts_with("aspect-tldr-publish-failed:")).to_equal(true)
expect(file_exists(module_tldr_companion_path_v1(dirs.tldr, path))).to_equal(false)
```

</details>

#### a module without a path is owned by its key

- Publish a module whose HIR carries no path, under a module key
- The section's owner file is the module key
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: published.is_ok() is true
   - Expected: section.owner_file equals `keyed/module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-001
step("Publish a module whose HIR carries no path, under a module key")
val dirs = make_dirs("nopath")
val path = dirs.src + "/aspects.spl"
val (semantic, module) = compile_aspect_mod(path, LOGICAL_ADVICE)
var pathless = module
pathless.path = ""
val published = aspect_tldr_publish_sections_v1(dirs.tldr, path, "keyed/module", semantic, pathless,
    LOGICAL_ADVICE, PROFILE, [])
val (_aspects, joins) = aspect_tldr_read_sections_v1(dirs.tldr, path, LOGICAL_ADVICE)
val section = join_point_section_of_entries_v2(joins).section
step("The section's owner file is the module key")
expect(published.is_ok()).to_equal(true)
expect(section.owner_file).to_equal("keyed/module")
```

</details>

### aspect_tldr_read_sections_v1

#### both sections are read back, with or without the source check

- Publish a module, then read it with its source, with no source and with another source
- The companion also holds a base const section; both reads give only the two aspect sections; a foreign source gives none
   - Exec capture: after_step
   - Evidence: execution result verified by 7 expected checks
   - Expected: [checked_aspect.len(), checked_join.len()] equals `[1, 1]`
   - Expected: checked_aspect[0].starts_with("aspect-decl|") is true
   - Expected: checked_join[0].starts_with("join-point|") is true
   - Expected: [raw_aspect.len(), raw_join.len()] equals `[1, 1]`
   - Expected: raw_aspect[0] equals `checked_aspect[0]`
   - Expected: file_read(module_tldr_companion_path_v1(dirs.tldr, path)) contains `section: const `
   - Expected: [stale_aspect.len(), stale_join.len()] equals `[0, 0])  # oracle: the source digest does not match`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-001
step("Publish a module, then read it with its source, with no source and with another source")
val dirs = make_dirs("read")
val path = publish_module(dirs, "aspects", LOGICAL_WITH_CONST)
val (checked_aspect, checked_join) = aspect_tldr_read_sections_v1(dirs.tldr, path, LOGICAL_WITH_CONST)
val (raw_aspect, raw_join) = aspect_tldr_read_sections_v1(dirs.tldr, path, "")
val (stale_aspect, stale_join) = aspect_tldr_read_sections_v1(dirs.tldr, path, PLAIN_SOURCE)
step("The companion also holds a base const section; both reads give only the two aspect sections; a foreign source gives none")
expect([checked_aspect.len(), checked_join.len()]).to_equal([1, 1])
expect(checked_aspect[0].starts_with("aspect-decl|")).to_equal(true)
expect(checked_join[0].starts_with("join-point|")).to_equal(true)
expect([raw_aspect.len(), raw_join.len()]).to_equal([1, 1])
expect(raw_aspect[0]).to_equal(checked_aspect[0])
expect(file_read(module_tldr_companion_path_v1(dirs.tldr, path)).contains("section: const ")).to_equal(true)  # oracle: the base const section was written and is skipped by the read
expect([stale_aspect.len(), stale_join.len()]).to_equal([0, 0])  # oracle: the source digest does not match
```

</details>

#### finds nothing where nothing was written

- Read with an empty root, an empty path, no companion, and a companion that is not a companion
   - Expected: file_write(dirs.root + "/junk.spl", "junk") is true
   - Expected: dir_create_all(dirs.tldr + "/" + dirs.root) is true
   - Expected: file_write(junk_companion, "not a tldr companion") is true
- Every read returns two empty lists
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: [no_root_a.len(), no_root_j.len(), no_path_a.len(), no_path_j.len()] equals `[0, 0, 0, 0]`
   - Expected: [missing_a.len(), missing_j.len(), junk_raw_a.len(), junk_raw_j.len()] equals `[0, 0, 0, 0]`
   - Expected: [junk_checked_a.len(), junk_checked_j.len()] equals `[0, 0]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-001
step("Read with an empty root, an empty path, no companion, and a companion that is not a companion")
val dirs = make_dirs("readnone")
val path = dirs.src + "/aspects.spl"
val (no_root_a, no_root_j) = aspect_tldr_read_sections_v1("", path, LOGICAL_ADVICE)
val (no_path_a, no_path_j) = aspect_tldr_read_sections_v1(dirs.tldr, "", LOGICAL_ADVICE)
val (missing_a, missing_j) = aspect_tldr_read_sections_v1(dirs.tldr, path, LOGICAL_ADVICE)
expect(file_write(dirs.root + "/junk.spl", "junk")).to_equal(true)
val junk_companion = module_tldr_companion_path_v1(dirs.tldr, dirs.root + "/junk.spl")
expect(dir_create_all(dirs.tldr + "/" + dirs.root)).to_equal(true)
expect(file_write(junk_companion, "not a tldr companion")).to_equal(true)
val (junk_raw_a, junk_raw_j) = aspect_tldr_read_sections_v1(dirs.tldr, dirs.root + "/junk.spl", "")
val (junk_checked_a, junk_checked_j) = aspect_tldr_read_sections_v1(dirs.tldr, dirs.root + "/junk.spl", "junk")
step("Every read returns two empty lists")
expect([no_root_a.len(), no_root_j.len(), no_path_a.len(), no_path_j.len()]).to_equal([0, 0, 0, 0])
expect([missing_a.len(), missing_j.len(), junk_raw_a.len(), junk_raw_j.len()]).to_equal([0, 0, 0, 0])
expect([junk_checked_a.len(), junk_checked_j.len()]).to_equal([0, 0])
```

</details>

### aspect_tldr_persist_pointcuts_v1 and aspect_tldr_pointcut_changes_from_dir_v1

#### the baseline is written only for aspect directories

- Persist with an empty cache dir, an empty root, a module that was never published and an aspect module
- Only the last call writes the file, with its header, a 64-hex digest, and complete=1
   - Exec capture: after_step
   - Evidence: execution result verified by 7 expected checks
   - Expected: [no_cache, no_root, nothing_to_do] equals `[true, true, true]`
   - Expected: after_noop is false
   - Expected: written is true
   - Expected: lines[0] equals `pointcuts-v1`
   - Expected: lines[1].starts_with("digest=") is true
   - Expected: lines[1].byte_len() equals `7 + 64)  # oracle: "digest=" plus a sha256 hex`
   - Expected: count_prefixed(lines, "complete=1") equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-002
step("Persist with an empty cache dir, an empty root, a module that was never published and an aspect module")
val dirs = make_dirs("baseline")
val aspect_path = publish_module(dirs, "aspects", LOGICAL_ADVICE)
val no_cache = aspect_tldr_persist_pointcuts_v1("", dirs.tldr, [aspect_path])
val no_root = aspect_tldr_persist_pointcuts_v1(dirs.cache, "", [aspect_path])
val nothing_to_do = aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [dirs.src + "/never_published.spl"])
val after_noop = file_exists(dirs.cache + "/pointcuts.tldr")
val written = aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [aspect_path])
val lines = baseline_lines(dirs)
step("Only the last call writes the file, with its header, a 64-hex digest, and complete=1")
expect([no_cache, no_root, nothing_to_do]).to_equal([true, true, true])
expect(after_noop).to_equal(false)  # oracle: no aspect section, no baseline
expect(written).to_equal(true)
expect(lines[0]).to_equal("pointcuts-v1")
expect(lines[1].starts_with("digest=")).to_equal(true)
expect(lines[1].byte_len()).to_equal(7 + 64)  # oracle: "digest=" plus a sha256 hex
expect(count_prefixed(lines, "complete=1")).to_equal(1)
```

</details>

#### an unchanged directory has no affected files and a selector edit affects the edited module

- Persist the baseline, ask for changes, then republish the module with an edited selector and ask again
   - Expected: aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [path]) is true
- Republish the selector-edited module
- The unchanged ask affects no file; the edited ask affects the module
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: unchanged.len() equals `1`
   - Expected: pointcut_affected_files_v1(unchanged).len() equals `0)  # oracle: same digest, nothing to rebuild`
   - Expected: changed.len() equals `1`
   - Expected: pointcut_affected_files_v1(changed) contains `path`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-002
step("Persist the baseline, ask for changes, then republish the module with an edited selector and ask again")
val dirs = make_dirs("edit")
val path = publish_module(dirs, "aspects", LOGICAL_ADVICE)
expect(aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [path])).to_equal(true)
val unchanged = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [path], [path])
step("Republish the selector-edited module")
val edited_path = publish_module(dirs, "aspects", LOGICAL_SELECTOR_EDIT)
val changed = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [path], [edited_path])
step("The unchanged ask affects no file; the edited ask affects the module")
expect(unchanged.len()).to_equal(1)
expect(pointcut_affected_files_v1(unchanged).len()).to_equal(0)  # oracle: same digest, nothing to rebuild
expect(changed.len()).to_equal(1)
expect(pointcut_affected_files_v1(changed).contains(path)).to_equal(true)
```

</details>

#### asks for nothing without a root or without aspects and trusts no missing baseline

- Ask with an empty root, over a module that was never published, with no baseline, with a baseline holding no digest, and with an empty previous set
   - Expected: file_write(dirs.cache + "/pointcuts.tldr", "pointcuts-v1\ncomplete=1\n") is true
- No root and no aspects give no change; the other asks give one, and a first-time build affects the module
   - Exec capture: after_step
   - Evidence: execution result verified by 8 expected checks
   - Expected: no_root.len() equals `0`
   - Expected: plain.len() equals `0`
   - Expected: no_baseline.len() equals `1`
   - Expected: pointcut_affected_files_v1(no_baseline).len() equals `0)  # oracle: both sides read the same sections`
   - Expected: no_digest.len() equals `1`
   - Expected: pointcut_affected_files_v1(no_digest).len() equals `0`
   - Expected: first_time.len() equals `1`
   - Expected: pointcut_affected_files_v1(first_time) contains `path`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-002
step("Ask with an empty root, over a module that was never published, with no baseline, with a baseline holding no digest, and with an empty previous set")
val dirs = make_dirs("nobaseline")
val path = publish_module(dirs, "aspects", LOGICAL_ADVICE)
val plain_path = dirs.src + "/plain.spl"
val no_root = aspect_tldr_pointcut_changes_from_dir_v1("", dirs.cache, [path], [path])
val plain = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [plain_path], [plain_path])
val no_baseline = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [path], [path])
expect(file_write(dirs.cache + "/pointcuts.tldr", "pointcuts-v1\ncomplete=1\n")).to_equal(true)
val no_digest = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [path], [path])
val first_time = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, "", [], [path])
step("No root and no aspects give no change; the other asks give one, and a first-time build affects the module")
expect(no_root.len()).to_equal(0)
expect(plain.len()).to_equal(0)
expect(no_baseline.len()).to_equal(1)
expect(pointcut_affected_files_v1(no_baseline).len()).to_equal(0)  # oracle: both sides read the same sections
expect(no_digest.len()).to_equal(1)
expect(pointcut_affected_files_v1(no_digest).len()).to_equal(0)
expect(first_time.len()).to_equal(1)
expect(pointcut_affected_files_v1(first_time).contains(path)).to_equal(true)  # oracle: nothing was known before, so the module is affected
```

</details>

#### the baseline reflects every module and a selector is taken from the first declaration

- Publish two modules in reverse name order under one profile and persist their baseline
- The baseline holds one declaration line per module, and neither a repeat nor a reorder affects a file
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: persisted is true
   - Expected: count_prefixed(lines, "apply=decl:") equals `2)  # oracle: one leaf digest per module`
   - Expected: count_prefixed(lines, "complete=1") equals `1`
   - Expected: pointcut_affected_files_v1(again).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-002
step("Publish two modules in reverse name order under one profile and persist their baseline")
val dirs = make_dirs("two")
val zeta = publish_module(dirs, "zeta", LOGICAL_ADVICE)
val alpha = publish_module(dirs, "alpha", LOGICAL_SELECTOR_EDIT)
val persisted = aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [zeta, alpha])
val lines = baseline_lines(dirs)
val again = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [zeta, alpha], [zeta, alpha])
step("The baseline holds one declaration line per module, and neither a repeat nor a reorder affects a file")
expect(persisted).to_equal(true)
expect(count_prefixed(lines, "apply=decl:")).to_equal(2)  # oracle: one leaf digest per module
expect(count_prefixed(lines, "complete=1")).to_equal(1)
expect(pointcut_affected_files_v1(again).len()).to_equal(0)
```

</details>

#### a directory with one kind of section is incomplete

- Rewrite one module's companion to keep only its join-point section, and another's to keep only its aspect-decl section
- A join-point-only directory has no declaration line and an incomplete shard (the current, unintended behaviour of the fallback selector); a declaration-only directory lacks its join-point section and is incomplete
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: [persisted_join, persisted_decl] equals `[true, true]`
   - Expected: count_prefixed(join_lines, "complete=0") equals `1)  # oracle: observed, not intended. The writer falls back to `execution(*)`... (full value in folded executable source)`
   - Expected: asked_join.len() equals `1`
   - Expected: count_prefixed(join_lines, "apply=decl:") equals `0)  # oracle: no declaration section was written`
   - Expected: count_prefixed(decl_lines, "complete=0") equals `1)  # oracle: the member has no join-point section`
   - Expected: count_prefixed(decl_lines, "apply=decl:") equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-002
step("Rewrite one module's companion to keep only its join-point section, and another's to keep only its aspect-decl section")
val dirs = make_dirs("onekind")
val only_join = publish_module(dirs, "only_join", LOGICAL_ADVICE)
val only_decl = publish_module(dirs, "only_decl", LOGICAL_SELECTOR_EDIT)
val (_unused_decl, join_join) = aspect_tldr_read_sections_v1(dirs.tldr, only_join, LOGICAL_ADVICE)
val (decl_decl, _unused_join) = aspect_tldr_read_sections_v1(dirs.tldr, only_decl, LOGICAL_SELECTOR_EDIT)
rewrite_companion(dirs, only_join, LOGICAL_ADVICE, join_join)
rewrite_companion(dirs, only_decl, LOGICAL_SELECTOR_EDIT, decl_decl)
val persisted_join = aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [only_join])
val join_lines = baseline_lines(dirs)
val asked_join = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, [only_join], [only_join])
val persisted_decl = aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, [only_decl])
val decl_lines = baseline_lines(dirs)
step("A join-point-only directory has no declaration line and an incomplete shard (the current, unintended behaviour of the fallback selector); a declaration-only directory lacks its join-point section and is incomplete")
expect([persisted_join, persisted_decl]).to_equal([true, true])
expect(count_prefixed(join_lines, "complete=0")).to_equal(1)  # oracle: observed, not intended. The writer falls back to `execution(*)` when no declaration exists and the selector parser rejects it, so the shard is incomplete (doc/08_tracking/bug/aspect_tldr_writer_fallback_selector_never_parses_2026-12-01.md); flip this to complete=1 when that bug is fixed
expect(asked_join.len()).to_equal(1)
expect(count_prefixed(join_lines, "apply=decl:")).to_equal(0)  # oracle: no declaration section was written
expect(count_prefixed(decl_lines, "complete=0")).to_equal(1)  # oracle: the member has no join-point section
expect(count_prefixed(decl_lines, "apply=decl:")).to_equal(1)
```

</details>

#### an unreadable section makes the directory incomplete and every member affected

- Rewrite one module's companion with a corrupt aspect-decl section and another's with a corrupt join-point section
- Replace the baseline by one with another digest and ask again over the same paths
   - Expected: file_write(dirs.cache + "/pointcuts.tldr", "pointcuts-v1\ndigest=stale\n") is true
- The baseline says complete=0, and a stale baseline over incomplete facts affects every member
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: persisted is true
   - Expected: count_prefixed(lines, "complete=0") equals `1`
   - Expected: recorded_incomplete.len() equals `1`
   - Expected: stale.len() equals `1`
   - Expected: [affected.contains(bad_decl), affected.contains(bad_join), affected.contains(good)] equals `[true, true, true]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-POINTCUT-002
step("Rewrite one module's companion with a corrupt aspect-decl section and another's with a corrupt join-point section")
val dirs = make_dirs("corrupt")
val bad_decl = publish_module(dirs, "bad_decl", LOGICAL_ADVICE)
val bad_join = publish_module(dirs, "bad_join", LOGICAL_SELECTOR_EDIT)
val good = publish_module(dirs, "good", LOGICAL_ADVICE)
val (_unused_a, decl_j) = aspect_tldr_read_sections_v1(dirs.tldr, bad_decl, LOGICAL_ADVICE)
val (join_a, _unused_j) = aspect_tldr_read_sections_v1(dirs.tldr, bad_join, LOGICAL_SELECTOR_EDIT)
rewrite_companion(dirs, bad_decl, LOGICAL_ADVICE, ["aspect-decl|garbage", decl_j[0]])
rewrite_companion(dirs, bad_join, LOGICAL_SELECTOR_EDIT, [join_a[0], "join-point|garbage"])
val paths = [bad_decl, bad_join, good]
val persisted = aspect_tldr_persist_pointcuts_v1(dirs.cache, dirs.tldr, paths)
val lines = baseline_lines(dirs)
val recorded_incomplete = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, paths, paths)
step("Replace the baseline by one with another digest and ask again over the same paths")
expect(file_write(dirs.cache + "/pointcuts.tldr", "pointcuts-v1\ndigest=stale\n")).to_equal(true)
val stale = aspect_tldr_pointcut_changes_from_dir_v1(dirs.tldr, dirs.cache, paths, paths)
step("The baseline says complete=0, and a stale baseline over incomplete facts affects every member")
expect(persisted).to_equal(true)
expect(count_prefixed(lines, "complete=0")).to_equal(1)
expect(recorded_incomplete.len()).to_equal(1)
expect(stale.len()).to_equal(1)
val affected = pointcut_affected_files_v1(stale)
expect([affected.contains(bad_decl), affected.contains(bad_join), affected.contains(good)]).to_equal([true, true, true])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ASPECT-TLDR-POINTCUT-001`
- `REQ-ASPECT-TLDR-POINTCUT-002`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `bac3b9f788247946e7bbc44f00c13361828364a54ee3170b746d789d32d48116`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `bac3b9f788247946e7bbc44f00c13361828364a54ee3170b746d789d32d48116`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `bac3b9f788247946e7bbc44f00c13361828364a54ee3170b746d789d32d48116`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=100 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 16 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
doc/06_spec/01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
