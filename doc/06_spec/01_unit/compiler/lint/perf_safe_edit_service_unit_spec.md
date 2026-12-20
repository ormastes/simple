# perf_safe_edit_service_unit_spec

> Executable spec of the perf safe edit service

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 32 | 32 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_safe_edit_service_unit_spec

Executable spec of the perf safe edit service

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/perf_safe_edit_service_unit_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the perf safe edit service
(`src/compiler/90.tools/fix/perf_safe_edit_service_v1.spl`), for maintainers of
the perf lint rule, of `lint --fix-safe` and of the shared edit transaction.
The service takes the loop-refactor candidates found by the perf rules and
walks each one through the plan's safe edit lifecycle: discover, resolve,
validate, preview, apply, check, record and recover. Every candidate ends as
exactly one record that says how far it got and why it stopped. This spec
pins each stop: stale document version or hash, a changed callee fingerprint,
an inserted `@allow`, a review-required or unavailable candidate, a parse
failure before the edit, an overlap, a rejected transaction, and a failed
reparse after the edit that is rolled back.
## Operator workflow
Run: <seed> run test/01_unit/compiler/lint/perf_safe_edit_service_unit_spec.spl
Each scenario builds candidates by hand over a short Simple function
(`se_body`) and calls the public service functions directly, the same way the
lint rule and `lint --fix-safe` call them. Spans are byte offsets found with
`find` on the fixture text, so a fixture edit moves them with it.
The disk commit goes through a `PerfSafeEditFileHostV1`: five functions for
"is a directory", "exists", read, atomic write and "make absolute".
`commit_perf_safe_edits_for_file_v1` uses the real file system;
`commit_perf_safe_edits_with_host_v1` takes a host. The host scenarios build a
test host from functions in this spec that keep their state in module-level
variables (read count, written path and text), reset at the start of each
scenario, so a read can change between the two reads or a write can fail
without touching a real file. The real-file scenarios write one file under the
system temp directory and delete it in the same scenario.
## Compatibility and limitations
The service is single-file per transaction: a batch over several documents
applies and checks each document on its own. Candidates are sorted by file,
span start, span end and action id before any check, so the first accepted
span in a file wins an overlap. Zero-width insertions never overlap anything.
On the commit path the current fingerprint of every candidate function is the
SHA-256 of the analysed text, so a candidate stamped from another revision is
refused and one with no fingerprint skips the check. A directory path is an
error. A relative path is made absolute by the host; when the host cannot, the
transaction runs under root `.` on `./<path>`. A host answer with no slash
also gets root `.`, which does not contain it, so that edit is refused.
## Verification guidance and troubleshooting
A record with the wrong status usually means a validation gate moved: the
gates run in the order suppression, review-required, unavailable, parse,
fingerprint, transaction probe, overlap. A `transaction_rejected` record where
a stale status was expected means the transaction refused for another reason;
read its `reason`. An edit applied where a rollback was expected means the
reparse after apply accepted the text or the suppression check after apply no
longer compares against the original body. A disk scenario that fails before
its expectations usually means the temp directory is not writable.

## Scenarios

### Discover and preview
_Discovery only reads candidates; preview shows the diff before anything is applied._

#### orders candidates by file, then span start, then span end, then action id

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Spread five candidates over two findings in two files, out of order
- Discover the candidates
   - Expected: se_ids(discovered) equals `["a-short", "a-dup", "a-long", "a-later", "b-1"]`
   - Expected: discover_perf_edit_candidates_v1([]).len() equals `0)  # oracle: no findings carry no candidates`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val body = se_body()
val file_a = "/ws/src/a.spl"
val file_b = "/ws/src/b.spl"
step("Spread five candidates over two findings in two files, out of order")
val in_b = se_safe(file_b, body, "b-1", "val a = 1", "val a = 3")
val a_long = se_safe(file_a, body, "a-long", "val a = 1", "val a = 3")
val a_dup = se_safe(file_a, body, "a-dup", "val a = 1", "val a = 4")
val a_short = se_safe(file_a, body, "a-short", "val a", "val c")
val a_later = se_safe(file_a, body, "a-later", "val b = 2", "val b = 5")
val findings = [
    se_finding("PERF-STYLE-001", file_b, [in_b]),
    se_finding("PERF-STYLE-001", file_a, [a_later, a_long, a_dup, a_short])
]
step("Discover the candidates")
val discovered = discover_perf_edit_candidates_v1(findings)
expect(se_ids(discovered)).to_equal(["a-short", "a-dup", "a-long", "a-later", "b-1"])
expect(discover_perf_edit_candidates_v1([]).len()).to_equal(0)  # oracle: no findings carry no candidates
```

</details>

#### previews a candidate as a unified diff with its tradeoff note

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build the preview for a two-line replacement
   - Expected: preview.unified_diff equals `[`
   - Expected: preview.before_snippet equals `val a = 1\n    val b = 2`
   - Expected: preview.after_snippet equals `val a = 3`
   - Expected: preview.tradeoff_note equals `One fewer binding; traversal cost unchanged.`
   - Expected: preview.applicability == PerfFixApplicability.VerifiedSafe is true
   - Expected: preview.span.start equals `body.find("val a = 1"))  # oracle: the span starts where the old text starts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-2
val body = se_body()
var cand = se_safe(SE_FILE, body, "p-1", "val a = 1\n    val b = 2", "val a = 3")
cand.resource_tradeoff_note = "One fewer binding; traversal cost unchanged."
step("Build the preview for a two-line replacement")
val preview = preview_perf_edit_candidate_v1(cand)
expect(preview.unified_diff).to_equal([
    "--- /ws/src/alpha.spl",
    "+++ /ws/src/alpha.spl",
    "-val a = 1",
    "-    val b = 2",
    "+val a = 3"
].join("\n"))
expect(preview.before_snippet).to_equal("val a = 1\n    val b = 2")
expect(preview.after_snippet).to_equal("val a = 3")
expect(preview.tradeoff_note).to_equal("One fewer binding; traversal cost unchanged.")
expect(preview.applicability == PerfFixApplicability.VerifiedSafe).to_equal(true)
expect(preview.span.start).to_equal(body.find("val a = 1"))  # oracle: the span starts where the old text starts
```

</details>

### Resolve: projection onto the shared FixCandidate
_Only a VerifiedSafe candidate with every gate met becomes an enabled Safe fix._

#### projects a VerifiedSafe candidate as Safe only when every gate holds

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Project the clean candidate
   - Expected: fc.is_enabled() is true
   - Expected: fc.confidence == DiagnosticFixConfidence.Safe is true
   - Expected: fc.required_document_version equals `4)  # oracle: the version passed in`
   - Expected: fc.title equals `Refactor (map)`
- Project the same candidate with a disabled reason, a blocked obligation, an empty preview and an @allow preview
   - Expected: project_loop_candidate_to_fix_candidate_v1(with_reason, 4, false).disabled_reason.unwrap() equals `stale dependencies`
   - Expected: project_loop_candidate_to_fix_candidate_v1(blocked, 4, false).disabled_reason.unwrap() equals `aliasing: output may alias input`
   - Expected: project_loop_candidate_to_fix_candidate_v1(empty, 4, false).disabled_reason.unwrap() equals `empty replacement preview`
   - Expected: allow_fc.disabled_reason.unwrap() equals `inserting @allow suppressions is forbidden`
   - Expected: allow_fc.replacements.len() equals `0)  # oracle: a suppression candidate carries no edit at all`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-1
val body = se_body()
val clean = se_safe(SE_FILE, body, "r-clean", "val a = 1", "val a = 3")
step("Project the clean candidate")
val fc = project_loop_candidate_to_fix_candidate_v1(clean, 4, false)
expect(fc.is_enabled()).to_equal(true)
expect(fc.confidence == DiagnosticFixConfidence.Safe).to_equal(true)
expect(fc.required_document_version).to_equal(4)  # oracle: the version passed in
expect(fc.title).to_equal("Refactor (map)")
step("Project the same candidate with a disabled reason, a blocked obligation, an empty preview and an @allow preview")
var with_reason = clean
with_reason.disabled_reason = Some("stale dependencies")
var blocked = clean
blocked.obligations = se_one_blocked()
var empty = clean
empty.replacement_preview = ""
var with_allow = clean
with_allow.replacement_preview = "@allow(perf_loop_idiom_style)\n    val a = 3"
expect(project_loop_candidate_to_fix_candidate_v1(with_reason, 4, false).disabled_reason.unwrap()).to_equal("stale dependencies")
expect(project_loop_candidate_to_fix_candidate_v1(blocked, 4, false).disabled_reason.unwrap()).to_equal("aliasing: output may alias input")
expect(project_loop_candidate_to_fix_candidate_v1(empty, 4, false).disabled_reason.unwrap()).to_equal("empty replacement preview")
val allow_fc = project_loop_candidate_to_fix_candidate_v1(with_allow, 4, false)
expect(allow_fc.disabled_reason.unwrap()).to_equal("inserting @allow suppressions is forbidden")
expect(allow_fc.replacements.len()).to_equal(0)  # oracle: a suppression candidate carries no edit at all
```

</details>

#### keeps a ReviewRequired candidate advertised but never Safe

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Project the review-required candidate with and without a preview
   - Expected: with_edit.is_enabled() is true
   - Expected: with_edit.confidence == DiagnosticFixConfidence.Uncertain is true
   - Expected: with_edit.to_ranked_fix(1).applicability == FixApplicability.ReviewRequired is true
   - Expected: with_edit.replacements.len() equals `1)  # oracle: the preview becomes the one replacement`
   - Expected: without_edit.replacements.len() equals `0)  # oracle: no preview means nothing to show as an edit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-1
val body = se_body()
var review = se_safe(SE_FILE, body, "r-review", "val a = 1", "val a = build_index(1)")
review.applicability = PerfFixApplicability.ReviewRequired
review.fix_kind = PerfFixKind.AlgorithmChange
step("Project the review-required candidate with and without a preview")
val with_edit = project_loop_candidate_to_fix_candidate_v1(review, 1, false)
var no_preview = review
no_preview.replacement_preview = ""
val without_edit = project_loop_candidate_to_fix_candidate_v1(no_preview, 1, false)
expect(with_edit.is_enabled()).to_equal(true)
expect(with_edit.confidence == DiagnosticFixConfidence.Uncertain).to_equal(true)
expect(with_edit.to_ranked_fix(1).applicability == FixApplicability.ReviewRequired).to_equal(true)
expect(with_edit.replacements.len()).to_equal(1)  # oracle: the preview becomes the one replacement
expect(without_edit.replacements.len()).to_equal(0)  # oracle: no preview means nothing to show as an edit
```

</details>

#### explains why an Unavailable candidate cannot be applied

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Project Unavailable with its own reason, with only a blocked obligation, and with neither
   - Expected: project_loop_candidate_to_fix_candidate_v1(own_reason, 1, false).disabled_reason.unwrap() equals `unknown alias`
   - Expected: project_loop_candidate_to_fix_candidate_v1(blocked, 1, false).disabled_reason.unwrap() equals `aliasing: output may alias input`
   - Expected: project_loop_candidate_to_fix_candidate_v1(unavail, 1, false).disabled_reason.unwrap() equals `preconditions not met`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-1
val body = se_body()
var unavail = se_safe(SE_FILE, body, "r-unavail", "val a = 1", "val a = 3")
unavail.applicability = PerfFixApplicability.Unavailable
step("Project Unavailable with its own reason, with only a blocked obligation, and with neither")
var own_reason = unavail
own_reason.disabled_reason = Some("unknown alias")
var blocked = unavail
blocked.obligations = se_one_blocked()
expect(project_loop_candidate_to_fix_candidate_v1(own_reason, 1, false).disabled_reason.unwrap()).to_equal("unknown alias")
expect(project_loop_candidate_to_fix_candidate_v1(blocked, 1, false).disabled_reason.unwrap()).to_equal("aliasing: output may alias input")
expect(project_loop_candidate_to_fix_candidate_v1(unavail, 1, false).disabled_reason.unwrap()).to_equal("preconditions not met")
```

</details>

### Validate: each rejection leaves its own record
_Every refused candidate is skipped with a status, a stage and a reason, and the source stays as it was._

#### rejects a candidate whose document moved to a newer version

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply against a document at version 2 while the candidate expects version 1
   - Expected: rec.status.name() equals `stale_version`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Apply is true
   - Expected: rec.reason equals `/ws/src/alpha.spl is at version 2, expected version 1`
   - Expected: rec.before_version equals `2)  # oracle: the document snapshot's version`
   - Expected: rec.after_hash equals `rec.before_hash`
   - Expected: res.final_documents[0].body equals `edited`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I01
val body = se_body()
val edited = body + "# user edit\n"
val cand = se_safe(SE_FILE, body, "v-stale", "val a = 1", "val a = 3")
step("Apply against a document at version 2 while the candidate expects version 1")
val res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws",
    documents: [se_doc(SE_FILE, 2, edited)],
    expected_revisions: [se_rev(SE_FILE, 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [cand])],
    current_dep_fingerprints: se_deps(),
    has_parse_or_type_errors: false
))
val rec = se_record(res, "v-stale")
expect(rec.status.name()).to_equal("stale_version")
expect(rec.reached_stage == PerfEditLifecycleStage.Apply).to_equal(true)
expect(rec.reason).to_equal("/ws/src/alpha.spl is at version 2, expected version 1")
expect(rec.before_version).to_equal(2)  # oracle: the document snapshot's version
expect(rec.after_hash).to_equal(rec.before_hash)
expect(res.final_documents[0].body).to_equal(edited)
```

</details>

#### rejects a candidate whose document text changed at the same version

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply against version 1 whose hash no longer matches the analysed text
   - Expected: rec.status.name() equals `stale_hash`
   - Expected: res.applied_action_ids.len() equals `0)  # oracle: the only candidate was refused`
   - Expected: res.final_documents[0].body equals `edited`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I01
val body = se_body()
val edited = body + "# user edit\n"
val cand = se_safe(SE_FILE, body, "h-stale", "val a = 1", "val a = 3")
step("Apply against version 1 whose hash no longer matches the analysed text")
val res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws",
    documents: [se_doc(SE_FILE, 1, edited)],
    expected_revisions: [se_rev(SE_FILE, 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [cand])],
    current_dep_fingerprints: se_deps(),
    has_parse_or_type_errors: false
))
val rec = se_record(res, "h-stale")
expect(rec.status.name()).to_equal("stale_hash")
expect(rec.reason).to_contain("differs from expected hash " + sha256_text(body))
expect(res.applied_action_ids.len()).to_equal(0)  # oracle: the only candidate was refused
expect(res.final_documents[0].body).to_equal(edited)
```

</details>

#### rejects a candidate whose callee fingerprint changed or is no longer known

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply with the callee fingerprint of alpha now dep-2
   - Expected: drift_rec.status.name() equals `semantic_dependency_changed`
   - Expected: drift_rec.reached_stage == PerfEditLifecycleStage.Validate is true
   - Expected: drift_rec.reason equals `callee dependency fingerprint changed for alpha: expected dep-1, found dep-2`
- Apply with no current fingerprint recorded for alpha
   - Expected: se_record(missing_res, "d-drift").reason equals `callee dependency fingerprint changed for alpha: expected dep-1, found `
   - Expected: missing_res.final_documents[0].body equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I02
val body = se_body()
val cand = se_safe(SE_FILE, body, "d-drift", "val a = 1", "val a = 3")
step("Apply with the callee fingerprint of alpha now dep-2")
var drifted: Dict<text, text> = {}
drifted["alpha"] = "dep-2"
val drift_res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws", documents: [se_doc(SE_FILE, 1, body)],
    expected_revisions: [se_rev(SE_FILE, 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [cand])],
    current_dep_fingerprints: drifted, has_parse_or_type_errors: false
))
val drift_rec = se_record(drift_res, "d-drift")
expect(drift_rec.status.name()).to_equal("semantic_dependency_changed")
expect(drift_rec.reached_stage == PerfEditLifecycleStage.Validate).to_equal(true)
expect(drift_rec.reason).to_equal("callee dependency fingerprint changed for alpha: expected dep-1, found dep-2")
step("Apply with no current fingerprint recorded for alpha")
val missing_res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws", documents: [se_doc(SE_FILE, 1, body)],
    expected_revisions: [se_rev(SE_FILE, 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [cand])],
    current_dep_fingerprints: se_no_deps(), has_parse_or_type_errors: false
))
expect(se_record(missing_res, "d-drift").reason).to_equal("callee dependency fingerprint changed for alpha: expected dep-1, found ")
expect(missing_res.final_documents[0].body).to_equal(body)
```

</details>

#### skips the callee check for a candidate that records no fingerprint

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply with an empty fingerprint table
   - Expected: se_record(res, "d-none").status.name() equals `applied`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I02
val body = se_body()
var cand = se_safe(SE_FILE, body, "d-none", "val a = 1", "val a = 3")
cand.dependency_fingerprint = ""
step("Apply with an empty fingerprint table")
val res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws", documents: [se_doc(SE_FILE, 1, body)],
    expected_revisions: [se_rev(SE_FILE, 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [cand])],
    current_dep_fingerprints: se_no_deps(), has_parse_or_type_errors: false
))
expect(se_record(res, "d-none").status.name()).to_equal("applied")
expect(res.final_documents[0].body).to_contain("val a = 3")
```

</details>

#### rejects every spelling of an inserted suppression

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Offer four replacements that each insert a suppression
   - Expected: rec.status.name() equals `suppression_rejected`
   - Expected: rec.reason equals `automatic safe fixing never inserts @allow suppressions`
   - Expected: res.skipped_action_ids.len() equals `4)  # oracle: all four candidates were offered and refused`
   - Expected: res.final_documents[0].body equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val body = se_body()
step("Offer four replacements that each insert a suppression")
val cands = [
    se_safe(SE_FILE, body, "s-at", "val a = 1", "@allow(perf_loop_idiom_style)\n    val a = 3"),
    se_safe(SE_FILE, body, "s-attr", "val a = 1", "#[allow(perf_loop_idiom_style)]\n    val a = 3"),
    se_safe(SE_FILE, body, "s-inner", "val a = 1", "#![allow(perf_loop_idiom_style)]\n    val a = 3"),
    se_safe(SE_FILE, body, "s-bang", "val a = 1", "#!allow(perf_loop_idiom_style)\n    val a = 3")
]
val res = se_apply_one(SE_FILE, body, cands)
for id in ["s-at", "s-attr", "s-inner", "s-bang"]:
    val rec = se_record(res, id)
    expect(rec.status.name()).to_equal("suppression_rejected")
    expect(rec.reason).to_equal("automatic safe fixing never inserts @allow suppressions")
expect(res.skipped_action_ids.len()).to_equal(4)  # oracle: all four candidates were offered and refused
expect(res.final_documents[0].body).to_equal(body)
```

</details>

#### skips a review-required candidate and says what it would cost

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply the review-required candidate under the safe-fix path
   - Expected: rec.status.name() equals `skipped_review_required`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Validate is true
   - Expected: rec.reason equals `review-required fix (AlgorithmChange) skipped in --fix-safe: Builds a hash in... (full value in folded executable source)`
   - Expected: res.final_documents[0].body equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
# @req REQ-PA-10-4
val body = se_body()
var cand = se_safe(SE_FILE, body, "rv-1", "val a = 1", "val a = build_index(1)")
cand.applicability = PerfFixApplicability.ReviewRequired
cand.fix_kind = PerfFixKind.AlgorithmChange
cand.resource_tradeoff_note = "Builds a hash index: O(n) extra memory."
step("Apply the review-required candidate under the safe-fix path")
val res = se_apply_one(SE_FILE, body, [cand])
val rec = se_record(res, "rv-1")
expect(rec.status.name()).to_equal("skipped_review_required")
expect(rec.reached_stage == PerfEditLifecycleStage.Validate).to_equal(true)
expect(rec.reason).to_equal("review-required fix (AlgorithmChange) skipped in --fix-safe: Builds a hash index: O(n) extra memory.")
expect(res.final_documents[0].body).to_equal(body)
```

</details>

#### skips an unavailable candidate with the reason that blocked it

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Offer five candidates that each miss one safe-fix condition
   - Expected: se_record(res, "u-reason").reason equals `unknown alias`
   - Expected: se_record(res, "u-plain").reason equals `unavailable candidate`
   - Expected: se_record(res, "v-reason").reason equals `stale dependencies`
   - Expected: se_record(res, "v-blocked").reason equals `aliasing: output may alias input`
   - Expected: se_record(res, "v-empty").reason equals `unavailable candidate`
   - Expected: se_record(res, id).status.name() equals `skipped_unavailable`
   - Expected: se_record(res, "v-blocked").obligations_checked equals `14)  # oracle: 13 discharged obligations plus the blocked one`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-1
val body = se_body()
val base = se_safe(SE_FILE, body, "u-base", "val a = 1", "val a = 3")
step("Offer five candidates that each miss one safe-fix condition")
var u_reason = base
u_reason.action_id = "u-reason"
u_reason.applicability = PerfFixApplicability.Unavailable
u_reason.disabled_reason = Some("unknown alias")
var u_plain = base
u_plain.action_id = "u-plain"
u_plain.applicability = PerfFixApplicability.Unavailable
var v_reason = base
v_reason.action_id = "v-reason"
v_reason.disabled_reason = Some("stale dependencies")
var v_blocked = base
v_blocked.action_id = "v-blocked"
v_blocked.obligations = se_one_blocked()
var v_empty = base
v_empty.action_id = "v-empty"
v_empty.replacement_preview = ""
val res = se_apply_one(SE_FILE, body, [u_reason, u_plain, v_reason, v_blocked, v_empty])
expect(se_record(res, "u-reason").reason).to_equal("unknown alias")
expect(se_record(res, "u-plain").reason).to_equal("unavailable candidate")
expect(se_record(res, "v-reason").reason).to_equal("stale dependencies")
expect(se_record(res, "v-blocked").reason).to_equal("aliasing: output may alias input")
expect(se_record(res, "v-empty").reason).to_equal("unavailable candidate")
for id in ["u-reason", "u-plain", "v-reason", "v-blocked", "v-empty"]:
    expect(se_record(res, id).status.name()).to_equal("skipped_unavailable")
expect(se_record(res, "v-blocked").obligations_checked).to_equal(14)  # oracle: 13 discharged obligations plus the blocked one
```

</details>

#### withholds a fix when the source does not parse before the edit

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply to a document that does not parse, with the error flag off
   - Expected: rec.status.name() equals `parse_or_type_failure`
   - Expected: rec.reason equals `source has parse or type errors; automatic VerifiedSafe fix withheld`
- Apply to a document that parses, with the caller reporting type errors
   - Expected: se_record(flagged, "pf-flag").status.name() equals `parse_or_type_failure`
   - Expected: flagged.final_documents[0].body equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I05
val broken = [
    "fn alpha( -> i64:",
    "    val a = 1",
    "    a",
    ""
].join("\n")
val cand = se_safe(SE_FILE, broken, "pf-broken", "val a = 1", "val a = 3")
step("Apply to a document that does not parse, with the error flag off")
val res = se_apply_one(SE_FILE, broken, [cand])
val rec = se_record(res, "pf-broken")
expect(rec.status.name()).to_equal("parse_or_type_failure")
expect(rec.reason).to_equal("source has parse or type errors; automatic VerifiedSafe fix withheld")
step("Apply to a document that parses, with the caller reporting type errors")
val body = se_body()
val flagged = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws", documents: [se_doc(SE_FILE, 1, body)],
    expected_revisions: [se_rev(SE_FILE, 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [se_safe(SE_FILE, body, "pf-flag", "val a = 1", "val a = 3")])],
    current_dep_fingerprints: se_deps(), has_parse_or_type_errors: true
))
expect(se_record(flagged, "pf-flag").status.name()).to_equal("parse_or_type_failure")
expect(flagged.final_documents[0].body).to_equal(body)
```

</details>

#### reports a transaction refusal for a file the request holds no snapshot for or that lies outside the root

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply with no documents and a revision for an unrelated file
   - Expected: rec.status.name() equals `transaction_rejected`
   - Expected: rec.reason equals `no snapshot for /ws/src/alpha.spl in transaction`
   - Expected: rec.before_version equals `0)  # oracle: no snapshot, so no version to report`
   - Expected: rec.before_hash equals ``
   - Expected: res.final_documents.len() equals `0)  # oracle: the request held no documents`
- Apply a candidate whose file lies outside the workspace root
   - Expected: se_record(out_res, "tx-outside").reason equals `path /elsewhere/alpha.spl is outside workspace root /ws`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-2
val body = se_body()
val cand = se_safe(SE_FILE, body, "tx-unknown", "val a = 1", "val a = 3")
step("Apply with no documents and a revision for an unrelated file")
val res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws", documents: [],
    expected_revisions: [se_rev("/ws/src/other.spl", 1, body)],
    findings: [se_finding("PERF-STYLE-001", SE_FILE, [cand])],
    current_dep_fingerprints: se_deps(), has_parse_or_type_errors: false
))
val rec = se_record(res, "tx-unknown")
expect(rec.status.name()).to_equal("transaction_rejected")
expect(rec.reason).to_equal("no snapshot for /ws/src/alpha.spl in transaction")
expect(rec.before_version).to_equal(0)  # oracle: no snapshot, so no version to report
expect(rec.before_hash).to_equal("")
expect(res.final_documents.len()).to_equal(0)  # oracle: the request held no documents
step("Apply a candidate whose file lies outside the workspace root")
val outside = "/elsewhere/alpha.spl"
val out_res = se_apply_one(outside, body, [se_safe(outside, body, "tx-outside", "val a = 1", "val a = 3")])
expect(se_record(out_res, "tx-outside").reason).to_equal("path /elsewhere/alpha.spl is outside workspace root /ws")
```

</details>

#### rejects a candidate whose span overlaps one already accepted in the same file

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply both candidates in one batch
   - Expected: rec.status.name() equals `overlapping_conflict`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Apply is true
   - Expected: rec.reason equals `overlaps accepted candidate o-1`
   - Expected: res.applied_action_ids equals `["o-1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I07
val body = se_body()
val first = se_safe(SE_FILE, body, "o-1", "val a = 1", "val a = 3")
val second = se_safe(SE_FILE, body, "o-2", "a = 1", "a = 4")
step("Apply both candidates in one batch")
val res = se_apply_one(SE_FILE, body, [second, first])
val rec = se_record(res, "o-2")
expect(rec.status.name()).to_equal("overlapping_conflict")
expect(rec.reached_stage == PerfEditLifecycleStage.Apply).to_equal(true)
expect(rec.reason).to_equal("overlaps accepted candidate o-1")
expect(res.applied_action_ids).to_equal(["o-1"])
expect(res.final_documents[0].body).to_contain("val a = 3")
```

</details>

#### refuses a reversed span at the transaction probe before the overlap check

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply a forward candidate and one whose span ends before it starts
   - Expected: rec.status.name() equals `transaction_rejected`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Apply is true
   - Expected: rec.reason equals `SE_FILE + " span " + (b_at + 3).to_text() + ".." + b_at.to_text() + " exceeds... (full value in folded executable source)`
   - Expected: res.applied_action_ids equals `["rv-0"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I07
val body = se_body()
val first = se_safe(SE_FILE, body, "rv-0", "val a = 1", "val a = 3")
var reversed = se_safe(SE_FILE, body, "rv-1", "val b = 2", "val b = 4")
val b_at = body.find("val b = 2")
reversed.source_span = Span.new(b_at + 3, b_at, 1, 1)
step("Apply a forward candidate and one whose span ends before it starts")
val res = se_apply_one(SE_FILE, body, [reversed, first])
val rec = se_record(res, "rv-1")
expect(rec.status.name()).to_equal("transaction_rejected")
expect(rec.reached_stage == PerfEditLifecycleStage.Apply).to_equal(true)
expect(rec.reason).to_equal(SE_FILE + " span " + (b_at + 3).to_text() + ".." + b_at.to_text() + " exceeds " + body.byte_len().to_text() + " bytes")
expect(res.applied_action_ids).to_equal(["rv-0"])
```

</details>

#### accepts zero-width insertions next to each other and after a replaced range

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply a replacement and two insertions at the same later offset
   - Expected: res.applied_action_ids equals `["z-0", "z-1", "z-2"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I07
val body = se_body()
val replace = se_safe(SE_FILE, body, "z-0", "val a = 1", "val a = 5")
val one = se_insert(SE_FILE, body, "z-1", "    val b = 2", "    # one\n")
val two = se_insert(SE_FILE, body, "z-2", "    val b = 2", "    # two\n")
step("Apply a replacement and two insertions at the same later offset")
val res = se_apply_one(SE_FILE, body, [two, one, replace])
expect(res.applied_action_ids).to_equal(["z-0", "z-1", "z-2"])
val after = res.final_documents[0].body
expect(after).to_contain("val a = 5")
expect(after).to_contain("    # one\n")
expect(after).to_contain("    # two\n")
```

</details>

### Apply: one transaction per changed document
_Accepted candidates are combined per file, versions move by one, untouched documents stay as they were._

#### applies candidates in two of three documents and leaves the third untouched

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply one candidate in a, one in b, with three current documents
   - Expected: res.applied_action_ids equals `["m-a", "m-b"]`
   - Expected: res.changed_files equals `[file_a, file_b]`
   - Expected: res.final_documents[0].version equals `4)  # oracle: a was at version 3 and moved by one`
   - Expected: res.final_documents[1].version equals `2)  # oracle: b was at version 1 and moved by one`
   - Expected: res.final_documents[2].version equals `1)  # oracle: c had no candidate and keeps version 1`
   - Expected: res.final_documents[2].body equals `body`
- Read the applied record for a
   - Expected: rec.status.name() equals `applied`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Record is true
   - Expected: rec.reason equals `verified safe refactor applied and re-parsed cleanly`
   - Expected: rec.before_version equals `3)  # oracle: a's version before the edit`
   - Expected: rec.before_hash equals `sha256_text(body)`
   - Expected: rec.after_hash equals `sha256_text(res.final_documents[0].body)`
   - Expected: rec.dependency_fingerprint equals `dep-1`
   - Expected: res.initial_documents[0].body equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val body = se_body()
val file_a = "/ws/src/a.spl"
val file_b = "/ws/src/b.spl"
val file_c = "/ws/src/c.spl"
val in_a = se_safe(file_a, body, "m-a", "val a = 1", "val a = 3")
val in_b = se_safe(file_b, body, "m-b", "val b = 2", "val b = 4")
step("Apply one candidate in a, one in b, with three current documents")
val res = apply_perf_safe_edits_in_memory_v1(PerfSafeEditRequestV1(
    workspace_root: "/ws",
    documents: [se_doc(file_a, 3, body), se_doc(file_b, 1, body), se_doc(file_c, 1, body)],
    expected_revisions: [se_rev(file_a, 3, body), se_rev(file_b, 1, body), se_rev(file_c, 1, body)],
    findings: [se_finding("PERF-STYLE-001", file_b, [in_b]), se_finding("PERF-COST-001", file_a, [in_a])],
    current_dep_fingerprints: se_deps(),
    has_parse_or_type_errors: false
))
expect(res.applied_action_ids).to_equal(["m-a", "m-b"])
expect(res.changed_files).to_equal([file_a, file_b])
expect(res.final_documents[0].version).to_equal(4)  # oracle: a was at version 3 and moved by one
expect(res.final_documents[1].version).to_equal(2)  # oracle: b was at version 1 and moved by one
expect(res.final_documents[2].version).to_equal(1)  # oracle: c had no candidate and keeps version 1
expect(res.final_documents[2].body).to_equal(body)
step("Read the applied record for a")
val rec = se_record(res, "m-a")
expect(rec.status.name()).to_equal("applied")
expect(rec.reached_stage == PerfEditLifecycleStage.Record).to_equal(true)
expect(rec.reason).to_equal("verified safe refactor applied and re-parsed cleanly")
expect(rec.before_version).to_equal(3)  # oracle: a's version before the edit
expect(rec.before_hash).to_equal(sha256_text(body))
expect(rec.after_hash).to_equal(sha256_text(res.final_documents[0].body))
expect(rec.dependency_fingerprint).to_equal("dep-1")
expect(res.initial_documents[0].body).to_equal(body)
```

</details>

### Check and recover: reparse after the edit
_A combined edit that breaks the parse or assembles a suppression is rolled back to the original snapshot._

#### rolls back an edit that leaves the document unparsable

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply an edit whose result does not parse
   - Expected: rec.status.name() equals `post_apply_check_failed`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Recover is true
   - Expected: rec.reason equals `post-apply reparse check failed; transaction rolled back to original snapshot`
   - Expected: rec.rolled_back is true
   - Expected: rec.after_hash equals `rec.before_hash`
   - Expected: res.rolled_back_count equals `1)  # oracle: one document was rolled back`
   - Expected: res.changed_files.len() equals `0)  # oracle: the rolled-back document is not reported as changed`
   - Expected: res.final_documents[0].body equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-2
# @req REQ-PA-I05
val body = se_body()
val cand = se_safe(SE_FILE, body, "rb-parse", "val a = 1", "val a = (((")
step("Apply an edit whose result does not parse")
val res = se_apply_one(SE_FILE, body, [cand])
val rec = se_record(res, "rb-parse")
expect(rec.status.name()).to_equal("post_apply_check_failed")
expect(rec.reached_stage == PerfEditLifecycleStage.Recover).to_equal(true)
expect(rec.reason).to_equal("post-apply reparse check failed; transaction rolled back to original snapshot")
expect(rec.rolled_back).to_equal(true)
expect(rec.after_hash).to_equal(rec.before_hash)
expect(res.rolled_back_count).to_equal(1)  # oracle: one document was rolled back
expect(res.changed_files.len()).to_equal(0)  # oracle: the rolled-back document is not reported as changed
expect(res.final_documents[0].body).to_equal(body)
```

</details>

#### rolls back an edit that assembles a suppression the document did not have

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply an edit whose own text has no suppression but whose result does
   - Expected: rec.status.name() equals `suppression_rejected`
   - Expected: rec.reached_stage == PerfEditLifecycleStage.Recover is true
   - Expected: rec.reason equals `edited text adds an @allow suppression beyond those in the original; transact... (full value in folded executable source)`
   - Expected: rec.rolled_back is true
   - Expected: res.final_documents[0].body equals `split`
- Apply an ordinary edit to a document that already carries a suppression
   - Expected: se_record(kept, "rb-kept").status.name() equals `applied`
- Apply an edit that assembles a second suppression in a document that already carries one
   - Expected: se_record(again, "rb-second").status.name() equals `suppression_rejected`
   - Expected: se_record(again, "rb-second").rolled_back is true
   - Expected: again.final_documents[0].body equals `one_more`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val split = [
    "fn alpha() -> i64:",
    "    # @al_low(perf_loop_idiom_style)",
    "    val a = 1",
    "    a",
    ""
].join("\n")
val cand = se_safe(SE_FILE, split, "rb-allow", "l_l", "ll")
step("Apply an edit whose own text has no suppression but whose result does")
val res = se_apply_one(SE_FILE, split, [cand])
val rec = se_record(res, "rb-allow")
expect(rec.status.name()).to_equal("suppression_rejected")
expect(rec.reached_stage == PerfEditLifecycleStage.Recover).to_equal(true)
expect(rec.reason).to_equal("edited text adds an @allow suppression beyond those in the original; transaction rolled back to original snapshot")
expect(rec.rolled_back).to_equal(true)
expect(res.final_documents[0].body).to_equal(split)
step("Apply an ordinary edit to a document that already carries a suppression")
val existing = [
    "fn alpha() -> i64:",
    "    # @allow(perf_loop_idiom_style) kept by the author",
    "    val a = 1",
    "    a",
    ""
].join("\n")
val kept = se_apply_one(SE_FILE, existing, [se_safe(SE_FILE, existing, "rb-kept", "val a = 1", "val a = 3")])
expect(se_record(kept, "rb-kept").status.name()).to_equal("applied")
expect(kept.final_documents[0].body).to_contain("# @allow(perf_loop_idiom_style) kept by the author")
step("Apply an edit that assembles a second suppression in a document that already carries one")
val one_more = [
    "fn alpha() -> i64:",
    "    # @allow(perf_loop_idiom_style) kept by the author",
    "    # @al_low(perf_loop_idiom_style)",
    "    val a = 1",
    "    a",
    ""
].join("\n")
val again = se_apply_one(SE_FILE, one_more, [se_safe(SE_FILE, one_more, "rb-second", "l_l", "ll")])
expect(se_record(again, "rb-second").status.name()).to_equal("suppression_rejected")
expect(se_record(again, "rb-second").rolled_back).to_equal(true)
expect(again.final_documents[0].body).to_equal(one_more)
```

</details>

### Projection of findings to diagnostics and batches
_Findings become shared diagnostics with notes, labels, ranked fixes and a severity per rule code._

#### projects a finding without evidence or candidates into a partial-recovery diagnostic

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Project the finding while the source has parse errors
   - Expected: diag.code equals `PERF-COST-001`
   - Expected: diag.labels[0].message equals `loop: single-pass builder loop`
   - Expected: diag.fixes.len() equals `0)  # oracle: the finding carries no candidates`
   - Expected: cands.len() equals `0)  # oracle: same, nothing to project`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I05
var finding = se_finding("PERF-COST-001", SE_FILE, [])
finding.related_locations = [ProvenanceEdgeV1(
    node_id: "n-1", role: "loop", file: SE_FILE, span: Span.new(19, 28, 2, 5),
    summary_line: "single-pass builder loop", child_ids: [])]
step("Project the finding while the source has parse errors")
val (diag, cands) = project_perf_finding_to_diagnostic_v1(finding, Severity.Warning, 2, true)
expect(diag.code).to_equal("PERF-COST-001")
expect(diag.notes).to_contain("analysis_tier=T1")
expect(diag.notes).to_contain("semantic_fingerprint=fp-PERF-COST-001")
expect(diag.notes).to_contain("partial_recovery: automatic VerifiedSafe fixes disabled due to parse/type errors")
expect(diag.labels[0].message).to_equal("loop: single-pass builder loop")
expect(diag.fixes.len()).to_equal(0)  # oracle: the finding carries no candidates
expect(cands.len()).to_equal(0)  # oracle: same, nothing to project
```

</details>

#### builds a complete batch with Info for hint codes, Warning for cost codes and a Safe action

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build the batch for a source without parse errors
   - Expected: batch.status == BatchStatus.Complete is true
   - Expected: batch.diagnostics.len() equals `5)  # oracle: one diagnostic per finding`
   - Expected: batch.diagnostics[0].id equals `PERF-STYLE-001@occ-PERF-STYLE-001`
   - Expected: batch.diagnostics[0].diagnostic.severity == Severity.Info is true
   - Expected: batch.diagnostics[1].diagnostic.severity == Severity.Info is true
   - Expected: batch.diagnostics[2].diagnostic.severity == Severity.Info is true
   - Expected: batch.diagnostics[3].diagnostic.severity == Severity.Info is true
   - Expected: batch.diagnostics[4].diagnostic.severity == Severity.Warning is true
   - Expected: batch.diagnostics[0].diagnostic.fixes[0].applicability == FixApplicability.Automatic is true
   - Expected: index.compat_fix_for("PERF-STYLE-001@occ-PERF-STYLE-001").? is true
- Build the batch for a source with parse errors
   - Expected: broken.status == BatchStatus.PartialRecovery is true
   - Expected: broken.diagnostics.len() equals `5)  # oracle: findings are still reported, only fixes are withheld`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-1
val body = se_body()
val safe = se_safe(SE_FILE, body, "b-safe", "val a = 1", "val a = 3")
val findings = [
    se_finding("PERF-STYLE-001", SE_FILE, [safe]),
    se_finding("PERF-ALG-001", SE_FILE, []),
    se_finding("PERF-ANALYSIS-001", SE_FILE, []),
    se_finding("PERF-FIX-001", SE_FILE, []),
    se_finding("PERF-COST-001", SE_FILE, [])
]
step("Build the batch for a source without parse errors")
val (batch, index) = build_perf_diagnostic_batch_v1(
    "simple-perf-lint", SE_FILE, "file:///ws/src/alpha.spl", 7, sha256_text(body), findings, false)
expect(batch.status == BatchStatus.Complete).to_equal(true)
expect(batch.diagnostics.len()).to_equal(5)  # oracle: one diagnostic per finding
expect(batch.diagnostics[0].id).to_equal("PERF-STYLE-001@occ-PERF-STYLE-001")
expect(batch.diagnostics[0].diagnostic.severity == Severity.Info).to_equal(true)
expect(batch.diagnostics[1].diagnostic.severity == Severity.Info).to_equal(true)
expect(batch.diagnostics[2].diagnostic.severity == Severity.Info).to_equal(true)
expect(batch.diagnostics[3].diagnostic.severity == Severity.Info).to_equal(true)
expect(batch.diagnostics[4].diagnostic.severity == Severity.Warning).to_equal(true)
expect(batch.diagnostics[0].diagnostic.fixes[0].applicability == FixApplicability.Automatic).to_equal(true)
expect(index.compat_fix_for("PERF-STYLE-001@occ-PERF-STYLE-001").?).to_equal(true)
step("Build the batch for a source with parse errors")
val (broken, _broken_index) = build_perf_diagnostic_batch_v1(
    "simple-perf-lint", SE_FILE, "file:///ws/src/alpha.spl", 7, sha256_text(body), findings, true)
expect(broken.status == BatchStatus.PartialRecovery).to_equal(true)
expect(broken.diagnostics.len()).to_equal(5)  # oracle: findings are still reported, only fixes are withheld
```

</details>

### Commit: writing a verified edit to disk
_The disk entry point re-reads the file, applies in memory, and writes only when an edit was applied._

#### refuses a file that is gone or that changed since analysis

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit against a path that does not exist
- Write different text to the path and commit against the analysed text
   - Expected: se_err(missing) equals `path + ": file disappeared before --fix-safe commit"`
   - Expected: se_err(changed) equals `path + ": source changed on disk since analysis; rerun lint --fix-safe"`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I01
val path = se_temp_file("stale")
val body = se_body()
step("Commit against a path that does not exist")
val missing = commit_perf_safe_edits_for_file_v1(path, body, [])
step("Write different text to the path and commit against the analysed text")
val _ = file_write(path, body + "# edited on disk\n")
val changed = commit_perf_safe_edits_for_file_v1(path, body, [])
val _ = file_delete(path)
expect(se_err(missing)).to_equal(path + ": file disappeared before --fix-safe commit")
expect(se_err(changed)).to_equal(path + ": source changed on disk since analysis; rerun lint --fix-safe")
```

</details>

#### writes a verified edit through both the drive and the rooted spelling of a temp path

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Write the analysed text and commit through the path as given
- Write the analysed text again and commit through the path without its drive letter
   - Expected: file_exists(path) is false
   - Expected: first.unwrap().applied_action_ids equals `["c-1"]`
   - Expected: second.unwrap().records[0].status.name() equals `applied`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val path = se_temp_file("commit")
val body = se_body()
var cand = se_safe(path, body, "c-1", "val a = 1", "val a = 3")
cand.dependency_fingerprint = sha256_text(body)
step("Write the analysed text and commit through the path as given")
val _ = file_write(path, body)
val first = commit_perf_safe_edits_for_file_v1(path, body, [se_finding("PERF-STYLE-001", path, [cand])])
val first_disk = file_read(path)
step("Write the analysed text again and commit through the path without its drive letter")
val _ = file_write(path, body)
val rooted = se_rooted(path)
val second = commit_perf_safe_edits_for_file_v1(rooted, body, [se_finding("PERF-STYLE-001", rooted, [cand])])
val second_disk = file_read(path)
val _ = file_delete(path)
expect(file_exists(path)).to_equal(false)
expect(first.unwrap().applied_action_ids).to_equal(["c-1"])
expect(first_disk).to_contain("val a = 3")
expect(second.unwrap().records[0].status.name()).to_equal("applied")
expect(second_disk).to_contain("val a = 3")
```

</details>

#### refuses a directory path as an error

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit against the current directory
- Commit against the temp directory
   - Expected: se_err(here) equals `.: is a directory; --fix-safe needs a source file`
   - Expected: se_err(at_temp) equals `temp + ": is a directory; --fix-safe needs a source file"`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
step("Commit against the current directory")
val here = commit_perf_safe_edits_for_file_v1(".", "", [])
step("Commit against the temp directory")
val temp = get_temp_dir()
val at_temp = commit_perf_safe_edits_for_file_v1(temp, "", [])
expect(se_err(here)).to_equal(".: is a directory; --fix-safe needs a source file")
expect(se_err(at_temp)).to_equal(temp + ": is a directory; --fix-safe needs a source file")
```

</details>

### Commit through a test file host
_The guards around the disk write are reached with a host whose reads, writes and path answers the scenario picks._

#### writes the edited text through the host without touching a real file

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit one verified candidate through a host whose two reads both give the analysed text
   - Expected: res.unwrap().applied_action_ids equals `["h-1"]`
   - Expected: TH_READS equals `2)  # oracle: one read before analysis compare, one just before the write`
   - Expected: TH_WRITES equals `1)  # oracle: one atomic write for one changed file`
   - Expected: TH_WRITTEN_PATH equals `path`
   - Expected: TH_WRITTEN_TEXT equals `body.replace("val a = 1", "val a = 3")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val body = se_body()
val path = "/ws/mem/alpha.spl"
th_reset(body, body, "")
step("Commit one verified candidate through a host whose two reads both give the analysed text")
val res = commit_perf_safe_edits_with_host_v1(th_host(), path, body, th_findings(path, body))
expect(res.unwrap().applied_action_ids).to_equal(["h-1"])
expect(TH_READS).to_equal(2)  # oracle: one read before analysis compare, one just before the write
expect(TH_WRITES).to_equal(1)  # oracle: one atomic write for one changed file
expect(TH_WRITTEN_PATH).to_equal(path)
expect(TH_WRITTEN_TEXT).to_equal(body.replace("val a = 1", "val a = 3"))
```

</details>

#### aborts without writing when the file changes between the two reads

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit through a host whose second read gives other text
   - Expected: se_err(res) equals `path + ": source changed concurrently before --fix-safe write; aborted"`
   - Expected: TH_READS equals `2)  # oracle: the second read is the one that saw the change`
   - Expected: TH_WRITES equals `0)  # oracle: atomic_write was never called`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I01
val body = se_body()
val path = "/ws/mem/alpha.spl"
th_reset(body, body + "# edited by someone else\n", "")
step("Commit through a host whose second read gives other text")
val res = commit_perf_safe_edits_with_host_v1(th_host(), path, body, th_findings(path, body))
expect(se_err(res)).to_equal(path + ": source changed concurrently before --fix-safe write; aborted")
expect(TH_READS).to_equal(2)  # oracle: the second read is the one that saw the change
expect(TH_WRITES).to_equal(0)  # oracle: atomic_write was never called
```

</details>

#### reports a failed atomic write

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit through a host whose atomic write answers false
   - Expected: se_err(res) equals `path + ": atomic write failed during --fix-safe"`
   - Expected: TH_WRITES equals `1)  # oracle: the write was tried once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I01
val body = se_body()
val path = "/ws/mem/alpha.spl"
th_reset(body, body, "")
var host = th_host()
host.atomic_write = th_write_fails
step("Commit through a host whose atomic write answers false")
val res = commit_perf_safe_edits_with_host_v1(host, path, body, th_findings(path, body))
expect(se_err(res)).to_equal(path + ": atomic write failed during --fix-safe")
expect(TH_WRITES).to_equal(1)  # oracle: the write was tried once
```

</details>

#### refuses a path the host says is gone or is a directory before reading it

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit through a host whose exists answers false
   - Expected: se_err(gone_res) equals `path + ": file disappeared before --fix-safe commit"`
- Commit through a host whose is_directory answers true
   - Expected: se_err(dir_res) equals `path + ": is a directory; --fix-safe needs a source file"`
   - Expected: TH_READS equals `0)  # oracle: both refusals come before the first read`
   - Expected: TH_WRITES equals `0)  # oracle: nothing was written`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I01
val body = se_body()
val path = "/ws/mem/alpha.spl"
th_reset(body, body, "")
var gone = th_host()
gone.exists = th_no
step("Commit through a host whose exists answers false")
val gone_res = commit_perf_safe_edits_with_host_v1(gone, path, body, th_findings(path, body))
expect(se_err(gone_res)).to_equal(path + ": file disappeared before --fix-safe commit")
var dir = th_host()
dir.is_directory = th_yes
step("Commit through a host whose is_directory answers true")
val dir_res = commit_perf_safe_edits_with_host_v1(dir, path, body, th_findings(path, body))
expect(se_err(dir_res)).to_equal(path + ": is a directory; --fix-safe needs a source file")
expect(TH_READS).to_equal(0)  # oracle: both refusals come before the first read
expect(TH_WRITES).to_equal(0)  # oracle: nothing was written
```

</details>

#### refuses a candidate stamped from another revision of the file

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit a candidate whose fingerprint is the digest of other text
   - Expected: rec.status.name() equals `semantic_dependency_changed`
   - Expected: rec.reason equals `"callee dependency fingerprint changed for alpha: expected " + sha256_text(bo... (full value in folded executable source)`
   - Expected: res.unwrap().applied_action_ids.len() equals `0)  # oracle: the only candidate was refused`
   - Expected: TH_WRITES equals `0)  # oracle: nothing applied, nothing written`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I02
val body = se_body()
val path = "/ws/mem/alpha.spl"
th_reset(body, body, "")
var cand = se_safe(path, body, "h-old", "val a = 1", "val a = 3")
cand.dependency_fingerprint = sha256_text(body + "# older revision\n")
step("Commit a candidate whose fingerprint is the digest of other text")
val res = commit_perf_safe_edits_with_host_v1(th_host(), path, body, [se_finding("PERF-STYLE-001", path, [cand])])
val rec = se_record(res.unwrap(), "h-old")
expect(rec.status.name()).to_equal("semantic_dependency_changed")
expect(rec.reason).to_equal("callee dependency fingerprint changed for alpha: expected " + sha256_text(body + "# older revision\n") + ", found " + sha256_text(body))
expect(res.unwrap().applied_action_ids.len()).to_equal(0)  # oracle: the only candidate was refused
expect(TH_WRITES).to_equal(0)  # oracle: nothing applied, nothing written
```

</details>

#### resolves a relative path through the host and writes to the path as given

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit a relative path through a host that cannot make it absolute
   - Expected: none.unwrap().records[0].file equals `./rel/alpha.spl`
   - Expected: none.unwrap().applied_action_ids equals `["h-1"]`
   - Expected: TH_WRITTEN_PATH equals `rel`
- Commit the same path through a host that answers a normal absolute path
   - Expected: full.unwrap().records[0].file equals `C:/proj/rel/alpha.spl`
   - Expected: full.unwrap().applied_action_ids equals `["h-1"]`
   - Expected: TH_WRITTEN_PATH equals `rel`
   - Expected: TH_WRITTEN_TEXT equals `body.replace("val a = 1", "val a = 3")`
- Commit the same path through a host that answers a path with no slash
   - Expected: flat_rec.file equals `alpha.spl`
   - Expected: flat_rec.status.name() equals `transaction_rejected`
   - Expected: flat_rec.reason equals `path alpha.spl is outside workspace root .`
   - Expected: TH_WRITES equals `0)  # oracle: the refused edit is not written`
- Commit a two-byte relative path through a host that cannot make it absolute
   - Expected: short.unwrap().records[0].file equals `./ab`
   - Expected: TH_WRITTEN_PATH equals `ab`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val body = se_body()
val rel = "rel/alpha.spl"
step("Commit a relative path through a host that cannot make it absolute")
th_reset(body, body, "")
val none = commit_perf_safe_edits_with_host_v1(th_host(), rel, body, th_findings(rel, body))
expect(none.unwrap().records[0].file).to_equal("./rel/alpha.spl")
expect(none.unwrap().applied_action_ids).to_equal(["h-1"])
expect(TH_WRITTEN_PATH).to_equal(rel)
step("Commit the same path through a host that answers a normal absolute path")
th_reset(body, body, "C:\\proj\\rel\\alpha.spl")
val full = commit_perf_safe_edits_with_host_v1(th_host(), rel, body, th_findings(rel, body))
expect(full.unwrap().records[0].file).to_equal("C:/proj/rel/alpha.spl")
expect(full.unwrap().applied_action_ids).to_equal(["h-1"])
expect(TH_WRITTEN_PATH).to_equal(rel)
expect(TH_WRITTEN_TEXT).to_equal(body.replace("val a = 1", "val a = 3"))
step("Commit the same path through a host that answers a path with no slash")
th_reset(body, body, "alpha.spl")
val flat = commit_perf_safe_edits_with_host_v1(th_host(), rel, body, th_findings(rel, body))
val flat_rec = flat.unwrap().records[0]
expect(flat_rec.file).to_equal("alpha.spl")
expect(flat_rec.status.name()).to_equal("transaction_rejected")
expect(flat_rec.reason).to_equal("path alpha.spl is outside workspace root .")
expect(TH_WRITES).to_equal(0)  # oracle: the refused edit is not written
step("Commit a two-byte relative path through a host that cannot make it absolute")
val short_body = "fn alpha() -> i64:\n    val a = 1\n    a\n"
th_reset(short_body, short_body, "")
val short = commit_perf_safe_edits_with_host_v1(th_host(), "ab", short_body, th_findings("ab", short_body))
expect(short.unwrap().records[0].file).to_equal("./ab")
expect(TH_WRITTEN_PATH).to_equal("ab")
```

</details>

#### uses the root directory as the workspace for a file directly under it

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Commit `/alpha.spl`, whose path has no second slash
   - Expected: res.unwrap().records[0].file equals `/alpha.spl`
   - Expected: res.unwrap().applied_action_ids equals `["h-1"]`
   - Expected: TH_WRITTEN_TEXT equals `body.replace("val a = 1", "val a = 3")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-10-3
val body = se_body()
th_reset(body, body, "")
step("Commit `/alpha.spl`, whose path has no second slash")
val res = commit_perf_safe_edits_with_host_v1(th_host(), "/alpha.spl", body, th_findings("/alpha.spl", body))
expect(res.unwrap().records[0].file).to_equal("/alpha.spl")
expect(res.unwrap().applied_action_ids).to_equal(["h-1"])
expect(TH_WRITTEN_TEXT).to_equal(body.replace("val a = 1", "val a = 3"))
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 32 |
| Active scenarios | 32 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
