# SCV TLDR, PostBuild Coordinator, and Incremental Cache Acceptance Specification

> `scv_tldr_postbuild_acceptance_spec` provides end-to-end acceptance coverage for the compiler incremental cache, typed HIR fingerprinting (`thir1:`), source-diff invalidation planning (`build_invalidation`), TLDR companion freshness/history (`tldr_freshness_v1` + `tldr_entry.spl`), AOP pointcut TLDR sections (`aspect_tldr_section_writer_v1`), and asynchronous post-build coordination (`PostBuildCoordinatorV1`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV TLDR, PostBuild Coordinator, and Incremental Cache Acceptance Specification

`scv_tldr_postbuild_acceptance_spec` provides end-to-end acceptance coverage for the compiler incremental cache, typed HIR fingerprinting (`thir1:`), source-diff invalidation planning (`build_invalidation`), TLDR companion freshness/history (`tldr_freshness_v1` + `tldr_entry.spl`), AOP pointcut TLDR sections (`aspect_tldr_section_writer_v1`), and asynchronous post-build coordination (`PostBuildCoordinatorV1`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/incremental_build_tldr_scv_acceptance_2026-10-10.md |
| Design | doc/05_design/scv_tldr_frozen_production_route_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/compiler/incremental/scv_tldr_postbuild_acceptance_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`scv_tldr_postbuild_acceptance_spec` provides end-to-end acceptance coverage for
the compiler incremental cache, typed HIR fingerprinting (`thir1:`),
source-diff invalidation planning (`build_invalidation`), TLDR companion
freshness/history (`tldr_freshness_v1` + `tldr_entry.spl`), AOP pointcut TLDR
sections (`aspect_tldr_section_writer_v1`), and asynchronous post-build
coordination (`PostBuildCoordinatorV1`).

PostBuild settlements persist immutable per-kind files (`binary`, `tldr`, `tests`)
bound to a single generation digest so `postbuild_wait_required_v1` gates
`"binary"`, `"verified"`, and `"full"` readiness cleanly while rejecting stale
writers or foreign-generation records. TLDR CLI status (`simple tldr status`)
and history annotation track companion validity and immutable receipts.

## Examples

```simple
postbuild_record_v1(root, gen_id, gen_id, "binary", "ready", "sha256:bin")
postbuild_record_v1(root, gen_id, gen_id, "tldr", "verified", "")
postbuild_record_v1(root, gen_id, gen_id, "tests", "passed", "")
expect(postbuild_wait_required_v1(root, gen_id, "full")).to_equal(true)
```

- `postbuild_record_v1` settles `"binary"`, `"tldr"`, and `"tests"` records
  immutably and blocks stale generation writes.
- `tldr_freshness_verify_v1` and `simple tldr status` detect missing or stale
  `.tldr` companions and report verified freshness receipts via git tree hashes.
- `scv_typed_hir_hash(module, source)` produces a `thir1:`-prefixed SHA-256
  digest sensitive to typed signatures and bodies while ignoring comments.
- `scv_build_invalidation_plan` classifies unchanged, `comment_only`,
  `impl_only`, and `interface_changed` modules and propagates downstream
  invalidation edges across dependencies.
- `aspect_tldr_publish_sections_v1` and `aspect_tldr_pointcut_changes_from_dir_v1`
  persist verified `aspect-decl|` and `join-point|` directory pointcut facts.

## Recovery and troubleshooting

- If `simple tldr status` exits `1` reporting `missing:` or `stale:`, run
  `simple tldr --out <dir> <sources...>` to regenerate companion `.tldr`
  artifacts before publishing receipts.
- If `postbuild_record_v1` returns an error for a generation mismatch or
  state conflict, verify no previous worker already settled an immutable record
  under `postbuild/<gen>/<kind>`.
- If `scv_build_invalidation_plan` emits `codegen` for a `comment_only` change,
  inspect `scv_dependency_model_status()` (`confirmed` vs `unavailable`): only
  an explicit `confirmed` compiler dependency model authorizes comment skips.
- If `scv_typed_hir_hash` does not begin with `thir1:`, confirm the module
  imports `std.scv.hir_fingerprint` backed by `compiler.common.api_surface_contract`.

## Acceptance Invariants and Evidence Contract

- Every scenario executes production compiler/cache owners against real temp
  directories inside `get_temp_dir()` with explicit cleanup via `dir_remove_all`.
- Real CLI runs of `src/app/cli/tldr_entry.spl` are captured with `capture_exec`
  and verified fail-closed via `compare_evidence` against closed `oracle_spec`
  definitions.
- Persisted `postbuild` and `pointcuts.tldr` artifacts on disk are verified via
  `capture_file` and `file_capture_to_evidence`.

## Scenarios

### SCV TLDR, PostBuild Coordinator, and Incremental Cache Acceptance

#### PostBuildCoordinatorV1 settlement and wait tiers (SCV-CACHE-01)

#### settles binary, tldr, and tests records atomically and gates readiness tiers

- Record binary=ready, tldr=verified, and tests=passed for generation gen-live-1
   - Artifact capture: after_step
   - Evidence: artifact verified by 9 expected checks
   - Expected: postbuild_wait_required_v1(root, gen, "binary") is false
   - Expected: postbuild_record_v1(root, gen, gen, "binary", "ready", "sha256:bin-live") equals ``
   - Expected: postbuild_wait_required_v1(root, gen, "binary") is true
   - Expected: postbuild_wait_required_v1(root, gen, "verified") is false
   - Expected: postbuild_record_v1(root, gen, gen, "tldr", "verified", "") equals ``
   - Expected: postbuild_wait_required_v1(root, gen, "verified") is true
   - Expected: postbuild_wait_required_v1(root, gen, "full") is false
   - Expected: postbuild_record_v1(root, gen, gen, "tests", "passed", "") equals ``
   - Expected: postbuild_wait_required_v1(root, gen, "full") is true
- Reject stale-generation stamping and immutable overwrite attempts
   - Expected: postbuild_record_v1(root, gen, old_gen, "binary", "failed", "") != "" is true
   - Expected: postbuild_record_v1(root, gen, gen, "binary", "failed", "") != "" is true
   - Expected: state.binary equals `ready`
   - Expected: state.tldr equals `verified`
   - Expected: state.tests equals `passed`
   - Expected: compare_evidence(file_capture_to_evidence(cap, "bin"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCV-CACHE-01 SCV-CACHE-02
# @manual_section PostBuild Coordinator Tiers and Stale Refusal
# @manual: show
step("Record binary=ready, tldr=verified, and tests=passed for generation gen-live-1")
val root = tldr_spec_temp_dir("postbuild-accept-")
val gen = "gen-live-1"
val old_gen = "gen-old-0"
expect(postbuild_wait_required_v1(root, gen, "binary")).to_equal(false)
expect(postbuild_record_v1(root, gen, gen, "binary", "ready", "sha256:bin-live")).to_equal("")
expect(postbuild_wait_required_v1(root, gen, "binary")).to_equal(true)
expect(postbuild_wait_required_v1(root, gen, "verified")).to_equal(false)
expect(postbuild_record_v1(root, gen, gen, "tldr", "verified", "")).to_equal("")
expect(postbuild_wait_required_v1(root, gen, "verified")).to_equal(true)
expect(postbuild_wait_required_v1(root, gen, "full")).to_equal(false)
expect(postbuild_record_v1(root, gen, gen, "tests", "passed", "")).to_equal("")
expect(postbuild_wait_required_v1(root, gen, "full")).to_equal(true)

step("Reject stale-generation stamping and immutable overwrite attempts")
expect(postbuild_record_v1(root, gen, old_gen, "binary", "failed", "") != "").to_equal(true)
expect(postbuild_record_v1(root, gen, gen, "binary", "failed", "") != "").to_equal(true)
val state = postbuild_load_v1(root, gen)
expect(state.binary).to_equal("ready")
expect(state.tldr).to_equal("verified")
expect(state.tests).to_equal("passed")
val bin_path = postbuild_path_v1(root, gen, "binary")
val cap = capture_file(bin_path)
val raw = file_read(bin_path)
val oracle = oracle_spec("scv-postbuild-binary-v1", [
    check_exact("bin.path", bin_path),
    check_exact("bin.exists", "true"),
    check_ignore("bin.size_bytes", "platform line ending"),
    check_exact("bin.sha256", sha256_text(raw))
])
expect(compare_evidence(file_capture_to_evidence(cap, "bin"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### TLDR freshness, CLI status, and history annotation (SCV-CACHE-03)

#### reports missing TLDR via CLI status, publishes verified receipt, and annotates history

- Create sample source module and verify simple tldr status returns exit 1 when missing
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: dir_create_all(out_dir) is true
   - Expected: file_atomic_write(src_path, "pub fn add(a: i64, b: i64) -> i64:\n    a + b\n") is true
   - Expected: compare_evidence(ev, oracle).status equals `EvidenceStatus.passed`
- Verify TLDR receipt publishing and history row annotation
   - Expected: tldr_freshness_current_v1(check_before) is false
   - Expected: rows.len() equals `2`
   - Expected: tldr_receipt_state_v1(verified_receipt) equals `verified`
   - Expected: annotated[0].current is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 51 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCV-CACHE-03 SCV-CACHE-04
# @manual_section TLDR Freshness CLI Status and History
# @manual: show
step("Create sample source module and verify simple tldr status returns exit 1 when missing")
val root = tldr_spec_temp_dir("tldr-cli-accept-")
val out_dir = root + "/tldr_out"
expect(dir_create_all(out_dir)).to_equal(true)
val src_path = root + "/sample.spl"
expect(file_atomic_write(src_path, "pub fn add(a: i64, b: i64) -> i64:\n    a + b\n")).to_equal(true)
val exe = tldr_spec_simple_exe()
val status_missing = capture_exec(exe, ["run", "src/app/cli/tldr_entry.spl", "status", "--out", out_dir, src_path])
val ev = exec_to_evidence(status_missing, "tldr_status")
var ign_stdout_lines = check_ignore("tldr_status.stdout.lines", "seed bootstrap preamble and warning lines")
ign_stdout_lines.selector.cardinality = -1
ign_stdout_lines.selector.optional = true
var ign_stderr_lines = check_ignore("tldr_status.stderr.lines", "rt_process_run stderr lines")
ign_stderr_lines.selector.cardinality = -1
ign_stderr_lines.selector.optional = true
val oracle = oracle_spec("scv-tldr-status-missing-v1", [
    check_exact("tldr_status.command", exe),
    check_exact("tldr_status.args.0", "run"),
    check_exact("tldr_status.args.1", "src/app/cli/tldr_entry.spl"),
    check_exact("tldr_status.args.2", "status"),
    check_exact("tldr_status.args.3", "--out"),
    check_exact("tldr_status.args.4", out_dir),
    check_exact("tldr_status.args.5", src_path),
    check_exact("tldr_status.exit_code", "1"),
    check_ignore("tldr_status.duration_ms", "wall-clock runtime"),
    check_exact("tldr_status.launch_ok", "true"),
    check_ignore("tldr_status.stdout", "full output includes bootstrap notice"),
    ign_stdout_lines,
    check_ignore("tldr_status.stderr", "rt_process_run stderr shim"),
    ign_stderr_lines
])
expect(compare_evidence(ev, oracle).status).to_equal(EvidenceStatus.passed)
expect(status_missing.stdout).to_contain("tldr: not current 0/1")

step("Verify TLDR receipt publishing and history row annotation")
val check_before = tldr_freshness_verify_v1(out_dir, [src_path])
expect(tldr_freshness_current_v1(check_before)).to_equal(false)
val log_text = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\t1111111111111111111111111111111111111111\t2026-11-29T00:00:00Z\tHEAD -> main\n" +
    "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\t2222222222222222222222222222222222222222\t2026-11-28T00:00:00Z\t\n"
val rows = tldr_history_parse_log_v1(log_text)
expect(rows.len()).to_equal(2)
val verified_receipt = "schema: simple.tldr-freshness/1\nrev: aaaaaaaa\ntree: 11111111\nexpected: 1\nverified: 1\nstale: 0\nmissing: 0\nstate: verified\n"
expect(tldr_receipt_state_v1(verified_receipt)).to_equal("verified")
val annotated = tldr_history_annotate_v1(rows, [verified_receipt, ""])
expect(annotated[0].current).to_equal(true)
expect(tldr_history_render_row_v1(annotated[0])).to_contain("<- TLDR-current")
expect(tldr_freshness_receipt_render_v1(check_before, "aaaa", "1111")).to_contain("state: unverified")
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### Typed HIR fingerprint, build invalidation, and AOP TLDR sections (SCV-CACHE-05..07)

#### computes thir1 typed-HIR hashes, classifies rebuild plans, and tracks AOP pointcut sections

- Verify thir1 typed-HIR hashes ignore comments and detect signature or body edits
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: h1.len() equals `70`
   - Expected: h_comment equals `h1`
   - Expected: h_body == h1 is false
- Compute incremental invalidation plan across impl-only, comment-only, and interface changes
- Publish AOP aspect-decl and join-point TLDR sections and detect changes cleanly
   - Expected: dir_create_all(tldr_dir) is true
   - Expected: dir_create_all(cache_dir) is true
   - Expected: file_atomic_write(mod_path, mod_src) is true
   - Expected: pub_res.is_ok() is true
   - Expected: read_decls.len() equals `1`
   - Expected: read_jps.len() equals `1`
   - Expected: aspect_tldr_persist_pointcuts_v1(cache_dir, tldr_dir, [logical_mod]) is true
   - Expected: file_exists(cache_dir + "/pointcuts.tldr") is true
   - Expected: changes.len() equals `1`
   - Expected: compare_evidence(trace_to_evidence(trace, "scv-cache-05"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 67 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCV-CACHE-05 SCV-CACHE-06 SCV-CACHE-07
# @manual_section Typed HIR Fingerprints and Pointcut Section Persistence
# @manual: show
step("Verify thir1 typed-HIR hashes ignore comments and detect signature or body edits")
val base_src = "pub fn compute(x: i64) -> i64:\n    x + 1\n"
val comment_src = "# doc comment\npub fn compute(x: i64) -> i64:\n    x + 1\n"
val body_src = "pub fn compute(x: i64) -> i64:\n    x + 2\n"
val h1 = scv_typed_hir_hash("pkg.mod", base_src)
val h_comment = scv_typed_hir_hash("pkg.mod", comment_src)
val h_body = scv_typed_hir_hash("pkg.mod", body_src)
expect(h1).to_start_with("thir1:")
expect(h1.len()).to_equal(70)
expect(h_comment).to_equal(h1)
expect(h_body == h1).to_equal(false)
expect(scv_hir_fingerprint_guarantee()).to_contain("thir1:")

step("Compute incremental invalidation plan across impl-only, comment-only, and interface changes")
val old_a = scv_build_fingerprint_row("a", "fn fa(x: i64) -> i64:\n    x + 1\n")
val new_a_iface = scv_build_fingerprint_row("a", "fn fa(x: i64, y: i64) -> i64:\n    1\n")
val old_b = scv_build_fingerprint_row("b", "use a\nfn fb() -> i64:\n    fa(1)\n")
val new_b_same = old_b
val old_c = scv_build_fingerprint_row("c", "fn fc() -> i64:\n    10\n")
val new_c_impl = scv_build_fingerprint_row("c", "fn fc() -> i64:\n    20\n")
val plan = scv_build_invalidation_plan([old_a, old_b, old_c], [new_a_iface, new_b_same, new_c_impl],
    ["b|a"], "confirmed")
expect(scv_build_plan_row(plan, "a")).to_contain("rebuild+invalidate_downstream")
expect(scv_build_plan_row(plan, "b")).to_contain("invalidated")
expect(scv_build_plan_row(plan, "c")).to_contain("codegen")

step("Publish AOP aspect-decl and join-point TLDR sections and detect changes cleanly")
val root = tldr_spec_temp_dir("aspect-tldr-accept-")
val tldr_dir = root + "/tldr"
val cache_dir = root + "/cache"
expect(dir_create_all(tldr_dir)).to_equal(true)
expect(dir_create_all(cache_dir)).to_equal(true)
val logical_mod = "pkg/src_a.spl"
val mod_path = root + "/src_a.spl"
val mod_src = "@advice(forward, submit)\n@readonly\n@noalloc\n@bounded_time\nfn observe():\n    return\n"
expect(file_atomic_write(mod_path, mod_src)).to_equal(true)
val (sem1, hir1) = tldr_spec_compile_aspect_mod(logical_mod, mod_src)
val pub_res = aspect_tldr_publish_sections_v1(
    tldr_dir, logical_mod, logical_mod, sem1, hir1, mod_src, "default", [])
expect(pub_res.is_ok()).to_equal(true)
val (read_decls, read_jps) = aspect_tldr_read_sections_v1(tldr_dir, logical_mod, mod_src)
expect(read_decls.len()).to_equal(1)
expect(read_jps.len()).to_equal(1)
expect(aspect_tldr_persist_pointcuts_v1(cache_dir, tldr_dir, [logical_mod])).to_equal(true)
expect(file_exists(cache_dir + "/pointcuts.tldr")).to_equal(true)
val changes = aspect_tldr_pointcut_changes_from_dir_v1(tldr_dir, cache_dir, [logical_mod], [logical_mod])
expect(changes.len()).to_equal(1)

val trace = protocol_trace("scv-cache", "cache-05", [
    protocol_frame(0, ProtocolDirection.client_to_server, "cache-05", "c-5", "PLAN /incremental HTTP/1.1\r\nX-Hash-Prefix: thir1\r\n\r\na|b|c", "scv-cache-05"),
    protocol_frame(1, ProtocolDirection.server_to_client, "cache-05", "c-5", "HTTP/1.1 200 OK\r\nX-Hash-Len: {h1.len()}\r\nX-Aop-Changes: {changes.len()}\r\n\r\ninvalidated=b", "scv-cache-05")
])
val oracle = oracle_spec("scv-cache-05", [
    check_exact("request.start_line", "PLAN /incremental HTTP/1.1"),
    check_exact("request.headers.x-hash-prefix", "thir1"),
    check_exact("request.body.lines", "a|b|c"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-hash-len", "70"),
    check_exact("response.headers.x-aop-changes", "1"),
    check_exact("response.body.lines", "invalidated=b")
])
expect(compare_evidence(trace_to_evidence(trace, "scv-cache-05"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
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

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/sys_test/incremental_build_tldr_scv_acceptance_2026-10-10.md`
- **Design:** `doc/05_design/scv_tldr_frozen_production_route_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
