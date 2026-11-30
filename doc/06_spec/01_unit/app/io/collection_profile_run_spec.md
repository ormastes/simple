# collection_profile_run_spec

> Executable spec of the `run` command's collection capture lifecycle. Owners are

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_profile_run_spec

Executable spec of the `run` command's collection capture lifecycle. Owners are

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/io/collection_profile_run_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the `run` command's collection capture lifecycle. Owners are
the maintainers of `src/app/io/collection_profile_run.spl`; readers are tooling
authors who rely on `--collection-profile-out`, `--collection-profile-append`,
`--collection-workload`, `--collection-target` and `--collection-profile` to
record or replay measured container load without damaging earlier profiles or
the program's own arguments.
## Operator workflow
Run: bin/simple test test/01_unit/app/io/collection_profile_run_spec.spl
Scenarios parse option vectors with `collection_run_options`, drive the shared
capture channel through `collection_capture_*`, and publish through
`collection_run_finish` / `collection_run_publish` into temporary `.sprof` files
under the platform temp directory, which each scenario deletes.
## Compatibility and limitations
Only the capture and publish layer is pinned; the interpreter that produces the
real measurements is exercised by integration specs. GC overrides are refused
rather than emulated, and an output path may not alias the source file.
## Verification guidance and troubleshooting
A failure in an option scenario means an argument was swallowed, reordered or
accepted without its required partner. A failure in a publish scenario means an
earlier profile was overwritten after a failed run, a corrupt append was
accepted, a profile for a wrong target was published, or parser feedback
ownership leaked after a source error. Read the profile text left at the
temporary path to see which.

## Scenarios

### collection run capture lifecycle

#### parses both option forms while preserving application arguments after the separator

- Parse separated and equals option spellings followed by a separator and application arguments
   - Expected: options.error equals ``
   - Expected: options.output equals `out.sprof`
   - Expected: options.workload equals `sample`
   - Expected: options.target equals `test-target`
   - Expected: options.args equals `["app.spl", "--", "--collection-target=application-value"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Parse separated and equals option spellings followed by a separator and application arguments")
val options = collection_run_options([
    "--collection-profile-out=out.sprof", "app.spl",
    "--collection-workload", "sample", "--collection-target=test-target",
    "--", "--collection-target=application-value"
])
expect(options.error).to_equal("")
expect(options.output).to_equal("out.sprof")
expect(options.workload).to_equal("sample")
expect(options.target).to_equal("test-target")
expect(options.args).to_equal(["app.spl", "--", "--collection-target=application-value"])
```

</details>

#### rejects missing values and append without capture output

- Parse option vectors that omit a value or the capture output and read each error


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse option vectors that omit a value or the capture output and read each error")
expect(collection_run_options(["app.spl", "--collection-profile-out"]).error != "").to_be(true)
expect(collection_run_options(["app.spl", "--collection-profile-append"]).error != "").to_be(true)
expect(collection_run_options(["app.spl", "--collection-profile-out=a", "--collection-workload=w"]).error != "").to_be(true)
```

</details>

#### accepts replay with or without simultaneous capture and retains explicit module identity

- Parse a replay vector, then the same vector with a capture output added
   - Expected: replay.error equals ``
   - Expected: replay.input equals `p.sprof`
   - Expected: replay.module_identity equals `m`
   - Expected: both.error equals ``
   - Expected: both.output equals `q.sprof`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse a replay vector, then the same vector with a capture output added")
val replay = collection_run_options(["app.spl", "--collection-profile=p.sprof", "--collection-module=m", "--collection-workload=w", "--collection-target=t"])
expect(replay.error).to_equal("")
expect(replay.input).to_equal("p.sprof")
expect(replay.module_identity).to_equal("m")
val both = collection_run_options(["app.spl", "--collection-profile=p.sprof", "--collection-profile-out=q.sprof", "--collection-workload=w", "--collection-target=t"])
expect(both.error).to_equal("")
expect(both.output).to_equal("q.sprof")
```

</details>

#### rejects unsupported GC overrides explicitly instead of ignoring them

- Run with a GC override flag set in each position and read the exit status
   - Expected: collection_run_file(options, true, false) equals `1)  # oracle: exit status 1 is the refusal status of the run command`
   - Expected: collection_run_file(options, false, true) equals `1)  # oracle: exit status 1 is the refusal status of the run command`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run with a GC override flag set in each position and read the exit status")
val options = collection_run_options(["app.spl", "--collection-profile-out=p.sprof", "--collection-workload=w", "--collection-target=t"])
expect(collection_run_file(options, true, false)).to_equal(1)  # oracle: exit status 1 is the refusal status of the run command
expect(collection_run_file(options, false, true)).to_equal(1)  # oracle: exit status 1 is the refusal status of the run command
```

</details>

#### activates cache bypass with an empty target catalog and clears it

- Install capture feedback with an empty catalog, observe it active, then clear it


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Install capture feedback with an empty catalog, observe it active, then clear it")
expect(parser_collection_feedback_install("capture-target", [])).to_be(true)
expect(parser_collection_feedback_active()).to_be(true)
parser_collection_feedback_clear()
expect(parser_collection_feedback_active()).to_be(false)
```

</details>

#### rejects output aliasing the source before interpretation

- Write a source file and name its own absolute path as the capture output
- Run it and require refusal with the source left unchanged
   - Expected: collection_run_file(options) equals `1)  # oracle: exit status 1 is the refusal status of the run command`
   - Expected: file_read(path) equals `source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write a source file and name its own absolute path as the capture output")
val path = get_temp_dir() + "/simple_capture_source_{time_now_unix_micros()}.spl"
val source = "fn main():\n    print 1\n"
expect(file_write(path, source)).to_be(true)
val output = path_absolute(path)
val options = collection_run_options([path, "--collection-profile-out={output}", "--collection-workload=w", "--collection-target=t"])
step("Run it and require refusal with the source left unchanged")
expect(collection_run_file(options)).to_equal(1)  # oracle: exit status 1 is the refusal status of the run command
expect(file_read(path)).to_equal(source)
expect(file_delete(path)).to_be(true)
```

</details>

#### publishes the real shared-channel snapshot with admitted identity

- Begin a capture and note one size, one lookup hit and one materialization for a site
- Finish a successful run, then load the published profile for the same module and workload
   - Expected: collection_run_finish(options, "module", 0) equals `0)  # oracle: a successful program exit status of 0 is passed through unchanged`
   - Expected: loaded.status equals `loaded`
   - Expected: loaded.samples.len() equals `1)  # oracle: one site was noted, so exactly one collection sample is published`
   - Expected: loaded.metrics.len() equals `4)  # oracle: the shared capture channel publishes four metric rows for a sit... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Begin a capture and note one size, one lookup hit and one materialization for a site")
val path = get_temp_dir() + "/simple_capture_{time_now_unix_micros()}.sprof"
val options = collection_run_options(["app.spl", "--collection-profile-out={path}", "--collection-workload=w", "--collection-target=t"])
expect(collection_capture_begin("t")).to_be(true)
expect(collection_capture_note_size("ast://capture/site#1", "t", 3)).to_be(true)
expect(collection_capture_note_lookup("ast://capture/site#1", "t", true)).to_be(true)
expect(collection_capture_note_materialization("ast://capture/site#1", "t")).to_be(true)
step("Finish a successful run, then load the published profile for the same module and workload")
expect(collection_run_finish(options, "module", 0)).to_equal(0)  # oracle: a successful program exit status of 0 is passed through unchanged
val loaded = sprof_load_collection_profile_text(file_read(path), "module", "w")
expect(file_delete(path)).to_be(true)
expect(loaded.status).to_equal("loaded")
expect(loaded.samples.len()).to_equal(1)  # oracle: one site was noted, so exactly one collection sample is published
expect(loaded.metrics.len()).to_equal(4)  # oracle: the shared capture channel publishes four metric rows for a site that noted a size, a lookup and a materialization
```

</details>

#### aborts failed execution and leaves the previous output intact

- Seed an earlier profile, capture a size, and finish with a failing program exit status
   - Expected: collection_run_finish(options, "module", 7) equals `7)  # oracle: the failing program exit status 7 is passed through, and nothin... (full value in folded executable source)`
   - Expected: file_read(path) equals `previous`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Seed an earlier profile, capture a size, and finish with a failing program exit status")
val path = get_temp_dir() + "/simple_capture_failure_{time_now_unix_micros()}.sprof"
expect(file_write(path, "previous")).to_be(true)
val options = collection_run_options(["app.spl", "--collection-profile-out={path}", "--collection-workload=w", "--collection-target=t"])
expect(collection_capture_begin("t")).to_be(true)
expect(collection_capture_note_size("ast://capture/fail#1", "t", 2)).to_be(true)
expect(collection_run_finish(options, "module", 7)).to_equal(7)  # oracle: the failing program exit status 7 is passed through, and nothing is published
expect(file_read(path)).to_equal("previous")
expect(file_delete(path)).to_be(true)
```

</details>

#### clears parser ownership and preserves output after a real source error

- Write a source file with a syntax error beside a profile that already holds earlier output
- Run it and require refusal, released parser feedback, and the earlier profile intact
   - Expected: collection_run_file(options) equals `1)  # oracle: exit status 1 is the refusal status of the run command`
   - Expected: file_read(output_path) equals `previous`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write a source file with a syntax error beside a profile that already holds earlier output")
val stem = get_temp_dir() + "/simple_capture_parse_{time_now_unix_micros()}"
val source_path = "{stem}.spl"
val output_path = "{stem}.sprof"
expect(file_write(source_path, "fn broken(\n")).to_be(true)
expect(file_write(output_path, "previous")).to_be(true)
val options = collection_run_options([source_path, "--collection-profile-out={output_path}", "--collection-workload=w", "--collection-target=t"])
step("Run it and require refusal, released parser feedback, and the earlier profile intact")
expect(collection_run_file(options)).to_equal(1)  # oracle: exit status 1 is the refusal status of the run command
expect(parser_collection_feedback_active()).to_be(false)
expect(file_read(output_path)).to_equal("previous")
expect(file_delete(source_path)).to_be(true)
expect(file_delete(output_path)).to_be(true)
```

</details>

#### rejects malformed capture and corrupt append before replacing output

- Publish malformed and empty capture text in append mode over a corrupt profile
   - Expected: file_read(path) equals `corrupt`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish malformed and empty capture text in append mode over a corrupt profile")
val path = get_temp_dir() + "/simple_capture_append_{time_now_unix_micros()}.sprof"
expect(file_write(path, "corrupt")).to_be(true)
val options = collection_run_options(["app.spl", "--collection-profile-out={path}", "--collection-workload=w", "--collection-target=t", "--collection-profile-append"])
expect(collection_run_publish(options, "module", "malformed")).to_be(false)
expect(collection_run_publish(options, "module", "")).to_be(false)
expect(file_read(path)).to_equal("corrupt")
expect(file_delete(path)).to_be(true)
```

</details>

#### appends distinct observations and rejects a wrong target before publication

- Append the same observation twice, then load the profile and count its samples
   - Expected: loaded.samples.len() equals `2)  # oracle: two appended observations yield two distinct samples`
   - Expected: file_read(path) equals `previous`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Append the same observation twice, then load the profile and count its samples")
val path = get_temp_dir() + "/simple_capture_distribution_{time_now_unix_micros()}.sprof"
val options = collection_run_options(["app.spl", "--collection-profile-out={path}", "--collection-workload=w", "--collection-target=t", "--collection-profile-append"])
val sample = "collection;sample=0;site=ast://capture/site#1;target=t;samples=1;size_p95=3;lookup_p95=1;hits_p95=1;misses_p95=0"
expect(collection_run_publish(options, "module", sample)).to_be(true)
expect(collection_run_publish(options, "module", sample)).to_be(true)
val previous = file_read(path)
val loaded = sprof_load_collection_profile_text(previous, "module", "w")
expect(loaded.samples.len()).to_equal(2)  # oracle: two appended observations yield two distinct samples
expect(collection_run_publish(options, "module", sample.replace("target=t", "target=other"))).to_be(false)
expect(file_read(path)).to_equal(previous)
expect(file_delete(path)).to_be(true)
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

- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `27827ef72f78f0c082c57baa06f3bb06d1d70f41045ef04367ce9224133d6352`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `27827ef72f78f0c082c57baa06f3bb06d1d70f41045ef04367ce9224133d6352`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `27827ef72f78f0c082c57baa06f3bb06d1d70f41045ef04367ce9224133d6352`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/app/io/collection_profile_run_spec.spl
mirror: doc/06_spec/01_unit/app/io/collection_profile_run_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=55 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/io/collection_profile_run_spec.spl:52:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'parses both option forms while preserving application arguments after the separator' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/io/collection_profile_run_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects missing values and append without capture output' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/io/collection_profile_run_spec.spl:72:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts replay with or without simultaneous capture and retains explicit module identity' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/io/collection_profile_run_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/app/io/collection_profile_run_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
