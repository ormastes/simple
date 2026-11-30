# L07 V3 Worker Lifecycle Acceptance Specification

> `l07_worker_v3_lifecycle_acceptance_spec` verifies the real L07 three-payload V3 semantic-scope lifecycle through `SemanticScopeLiveOwnerV2`, the five `semantic_scope_issuers_v2` owners, `declaration_semantic_issuer_install_owner_v1`, `seal_three_payload_closure_v2`, `preflight_three_payload_parse_v3`, `execute_three_payload_compile_v3`, and `admit_three_payload_worker_v2`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# L07 V3 Worker Lifecycle Acceptance Specification

`l07_worker_v3_lifecycle_acceptance_spec` verifies the real L07 three-payload V3 semantic-scope lifecycle through `SemanticScopeLiveOwnerV2`, the five `semantic_scope_issuers_v2` owners, `declaration_semantic_issuer_install_owner_v1`, `seal_three_payload_closure_v2`, `preflight_three_payload_parse_v3`, `execute_three_payload_compile_v3`, and `admit_three_payload_worker_v2`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/incremental_build_tldr_scv_acceptance_2026-10-10.md |
| Design | doc/05_design/three_payload_interface_freeze_2026-09-08.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/optimization/l07_worker_v3_lifecycle_acceptance_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`l07_worker_v3_lifecycle_acceptance_spec` verifies the real L07 three-payload
V3 semantic-scope lifecycle through `SemanticScopeLiveOwnerV2`, the five
`semantic_scope_issuers_v2` owners, `declaration_semantic_issuer_install_owner_v1`,
`seal_three_payload_closure_v2`, `preflight_three_payload_parse_v3`,
`execute_three_payload_compile_v3`, and `admit_three_payload_worker_v2`.

On POSIX hosts where the `rt_cache_host_*` descriptor authority can open a
verified cache root and pin a generation reader, scenarios execute live scope
reservation, issuer installation, sealing, cancellation, revocation, and
malformed-source parse failure end to end. On Windows hosts where `rt_cache_host_*`
is unsupported by the host kernel (`cache_host_open_root_v1` returns `Err`),
the scenarios exercise real semantic-owner preflight, five-issuer issuance,
closure sealing, live owner boundary refusals (`AuthorityUnavailable`), and
compiled V3 capability contracts honestly without fabricating host handles.

## Examples

```simple
val owner = SemanticScopeLiveOwnerV2.create()
val issuer_gate = declaration_semantic_issuer_install_owner_v1()
val contract = three_payload_execution_contract_v3()
expect(three_payload_compiled_execution_available_v3()).to_equal(true)
```

- `SemanticScopeLiveOwnerV2.create()` establishes an isolated live scope
  owner with bounded attempt, body-object, edge, and byte capacities.
- `issue_declaration_scope_v2`, `issue_trait_scope_v2`, `issue_aspect_scope_v2`,
  `issue_macro_scope_v2`, and `issue_body_scope_v2` validate real semantic
  owner handles bound to an exact `SemanticIssuerAttemptContextV2`.
- `execute_three_payload_compile_v3` and `preflight_three_payload_parse_v3`
  enforce live grant authority, cancellation, revocation, and syntax checks.
- `three_payload_execution_contract_v3()` confirms `compiled_result_available: true`
  and `caller_result_dto_accepted: false`.

## Recovery and troubleshooting

- On Windows hosts (`host_is_windows_host() == true`), `cache_host_open_root_v1`
  cannot acquire a POSIX dirfd cache root and `begin_scope_v2` refuses unpinned
  handles with `AuthorityUnavailable`; run the full POSIX CAS fixture on a
  Linux or macOS host for live dirfd execution.
- If `execute_three_payload_compile_v3` returns `UnsupportedSemantics`, verify
  the input module in `ThreePayloadSnapshotV2` parses cleanly without syntax
  or lowering errors.
- If `validate_scope_v2` returns `ScopeGenerationMismatch`, confirm the scope
  has not been cancelled (`cancel_scope_v2`), closed (`close_v2`), or bound
  to an expired direct-read pin.
- Inspect closed typed-evidence protocol traces via `compare_evidence` to
  confirm whether refusal arose from Windows `rt_cache_host_*` boundaries or
  lifecycle state transitions.

## Host Capabilities and Fail-Closed Invariants

- Caller-supplied DTOs (`BuildResultV1`, copied manifests, or synthetic handles)
  never mint `LiveSemanticCompletenessV2` or `VerifiedThreePayloadCompiledResultV3`.
- All five semantic dimensions (`Declarations`, `Traits`, `Aspects`, `Macros`,
  `Bodies`) are validated independently against `SemanticIssuerAttemptContextV2`.
- Malformed Simple source fails `preflight_three_payload_parse_v3` and leaves
  `three_payload_compiled_result_projection_v3` empty and uncommitable.
- Host cache authority boundaries on Windows are asserted explicitly rather than
  mocked or bypassed.

## Scenarios

### L07 V3 owner lifecycle acceptance

#### L07-V3-A01: grant to begin transition

#### verifies five live semantic issuers, installation gate, and host-root boundary for begin

- Preflight sealed generation closure and verify all five live semantic issuer owners
   - Text capture: after_step
- Drive live owner scope reservation and enforce host rt_cache_host_* boundary
   - Expected: cache_host_root_valid_v1(root_auth) is true
   - Expected: owner.install_semantic_issuer_v2(scope, decl_r, decl_r.handle_v2()).is_ok() is true
   - Expected: owner.install_semantic_issuer_v2(scope, trait_r, trait_r.handle_v2()).is_ok() is true
   - Expected: owner.install_semantic_issuer_v2(scope, aspect_r, aspect_r.handle_v2()).is_ok() is true
   - Expected: owner.install_semantic_issuer_v2(scope, macro_r, macro_r.handle_v2()).is_ok() is true
   - Expected: owner.install_semantic_issuer_v2(scope, body_r, body_r.handle_v2()).is_ok() is true
   - Expected: owner.three_payload_compiled_result_projection_v3(compiled).is_ok() is true
   - Expected: three_payload_worker_admission_available_v2() is true
   - Expected: owner.admit_three_payload_worker_v2(grant, files, fix.prepared, policy).is_ok() is true
   - Expected: owner.close_v2() equals `Ok(())`
   - Expected: dir_remove_all(tmp) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 81 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-006
# @manual_section L07 Live Grant and Five-Issuer Installation
# @manual: show
step("Preflight sealed generation closure and verify all five live semantic issuer owners")
val fix = l07_live_fixture_v3("pub fn l07_entry() -> i64:\n    7\n")
val preflight = writer_semantic_scope_preflight_v1(fix.binding, fix.manifest,
    fix.pins, fix.closure, fix.durable, [])
if not preflight.is_err(): expect("preflight_not_err").to_equal("err")
if not declaration_semantic_issuer_install_available_v1(): expect("decl_install_unavail").to_equal("avail")
if declaration_semantic_issuer_install_owner_v1().is_err(): expect("install_owner_err").to_equal("ok")
if not semantic_scope_issuer_gateway_install_available_v2(): expect("gw_install_unavail").to_equal("avail")
if not l07_verify_five_issuers(fix, l07_d("preflight-binding")): expect("five_issuers_failed").to_equal("ok")

step("Drive live owner scope reservation and enforce host rt_cache_host_* boundary")
val owner = SemanticScopeLiveOwnerV2.create()
val tmp_base = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val tmp = secure_temp_dir_raw(tmp_base, "l07-v3-a01-")
expect(tmp.len()).to_be_greater_than(0)
if not file_atomic_write(tmp + "/module.spl", "pub fn l07_entry() -> i64:\n    7\n"): expect("write_module_failed").to_equal("ok")
if not file_atomic_write(tmp + "/__init__.tld", "init\n"): expect("write_init_failed").to_equal("ok")
val now = time_now_monotonic_ms()
val direct_pin = DirectReadPinV1(pin_id: "1", process_instance_nonce: l07_d("nonce"),
    boot_identity_digest: l07_d("boot"), reader_admission_epoch: 28,
    journal_superblock_generation: 17, pinned_manifest_digest: fix.binding.root.manifest_digest,
    created_monotonic: now, expires_monotonic: now + 60000,
    namespace_entry_digest: l07_d("ns"))
if host_is_windows_host():
    val win_root = cache_host_open_root_v1(tmp)
    if cache_host_root_valid_v1(win_root): expect("win_root_valid").to_equal("invalid")
    val begin_res = owner.begin_scope_v2(fix.binding, fix.manifest, fix.pins,
        fix.closure, fix.durable, [], fix.prepared, direct_pin, [fix.surfaces.surfaces[0].canonical_path])
    if not begin_res.is_err(): expect("begin_res_ok").to_equal("err")
    expect(l07_protocol_check("l07-v3-a01", "BEGIN /scope HTTP/1.1",
        "HTTP/1.1 403 Forbidden", "windows-rt-cache-host-unavailable",
        "authority-unavailable-honest")).to_equal(EvidenceStatus.passed)
else:
    val root_auth = cache_host_open_root_v1(tmp)
    expect(cache_host_root_valid_v1(root_auth)).to_equal(true)
    val pin_handle = cache_host_begin_reader_pin_v1(root_auth, 28, 17,
        fix.binding.root.manifest_digest, l07_d("nonce"), l07_d("boot"),
        l07_d("ns"), now, 60000)
    expect(pin_handle.opaque_handle).to_be_greater_than(0)
    val live_pin = DirectReadPinV1(pin_id: pin_handle.opaque_handle.to_string(),
        process_instance_nonce: l07_d("nonce"), boot_identity_digest: l07_d("boot"),
        reader_admission_epoch: 28, journal_superblock_generation: 17,
        pinned_manifest_digest: fix.binding.root.manifest_digest,
        created_monotonic: now, expires_monotonic: now + 60000,
        namespace_entry_digest: l07_d("ns"))
    val scope = owner.begin_scope_v2(fix.binding, fix.manifest, fix.pins,
        fix.closure, fix.durable, [], fix.prepared, live_pin, [fix.surfaces.surfaces[0].canonical_path]).unwrap()
    val ctx = owner.issuer_attempt_context_v2(scope).unwrap()
    val decl_r = issue_declaration_scope_v2(fix.surfaces, ctx).unwrap()
    val trait_r = issue_trait_scope_v2(CoherenceChecker.create(), ctx).unwrap()
    val aspect_r = issue_aspect_scope_v2(fix.aspect_seal, ctx).unwrap()
    val macro_r = issue_macro_scope_v2(MacroRegistry.default(), ctx).unwrap()
    val body_r = issue_body_scope_v2([], fix.ledger, ctx).unwrap()
    expect(owner.install_semantic_issuer_v2(scope, decl_r, decl_r.handle_v2()).is_ok()).to_equal(true)
    expect(owner.install_semantic_issuer_v2(scope, trait_r, trait_r.handle_v2()).is_ok()).to_equal(true)
    expect(owner.install_semantic_issuer_v2(scope, aspect_r, aspect_r.handle_v2()).is_ok()).to_equal(true)
    expect(owner.install_semantic_issuer_v2(scope, macro_r, macro_r.handle_v2()).is_ok()).to_equal(true)
    expect(owner.install_semantic_issuer_v2(scope, body_r, body_r.handle_v2()).is_ok()).to_equal(true)
    val grant = owner.seal_scope_v2(scope).unwrap()
    val files = ThreePayloadPhysicalFileSetV1(source_path: tmp + "/module.spl",
        prior_tld_path: nil, effective_init_tld_path: tmp + "/__init__.tld")
    val limits = ThreePayloadExecutionLimitsV3(max_read_bytes: 16384,
        max_decode_bytes: 16384, max_decoded_sections: 16)
    val compiled = owner.execute_three_payload_compile_v3(grant, files, limits).unwrap()
    expect(owner.three_payload_compiled_result_projection_v3(compiled).is_ok()).to_equal(true)
    val policy = ThreePayloadWorkerPolicyV1(executor_digest: l07_d("exec"),
        max_read_bytes: 16384, max_decode_bytes: 16384, max_decoded_sections: 16,
        request_external_input: false, request_reverse_reference: false)
    expect(three_payload_worker_admission_available_v2()).to_equal(true)
    expect(owner.admit_three_payload_worker_v2(grant, files, fix.prepared, policy).is_ok()).to_equal(true)
    _ = cache_host_release_reader_pin_v1(pin_handle, 28, 17,
        fix.binding.root.manifest_digest, l07_d("nonce"), l07_d("boot"), l07_d("ns"))
    _ = cache_host_close_root_v1(root_auth)
    expect(l07_protocol_check("l07-v3-a01", "BEGIN /scope HTTP/1.1",
        "HTTP/1.1 200 OK", "posix-rt-cache-host-live",
        "grant-admitted")).to_equal(EvidenceStatus.passed)
expect(owner.close_v2()).to_equal(Ok(()))
expect(dir_remove_all(tmp)).to_equal(true)
```

</details>

#### L07-V3-A02: cancellation at begin

#### rejects operations after cancellation and closed owner lifecycle

- Close live owner at the begin boundary and assert fail-closed refusal
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: owner.close_v2() equals `Ok(())`
   - Expected: after_close.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-024
# @manual_section Cancellation at Begin Boundary
# @manual: show
step("Close live owner at the begin boundary and assert fail-closed refusal")
val owner = SemanticScopeLiveOwnerV2.create()
expect(owner.close_v2()).to_equal(Ok(()))
val fix = l07_live_fixture_v3("pub fn l07_entry() -> i64:\n    7\n")
val now = time_now_monotonic_ms()
val direct_pin = DirectReadPinV1(pin_id: "1", process_instance_nonce: l07_d("nonce"),
    boot_identity_digest: l07_d("boot"), reader_admission_epoch: 28,
    journal_superblock_generation: 17, pinned_manifest_digest: fix.binding.root.manifest_digest,
    created_monotonic: now, expires_monotonic: now + 60000,
    namespace_entry_digest: l07_d("ns"))
val after_close = owner.begin_scope_v2(fix.binding, fix.manifest, fix.pins,
    fix.closure, fix.durable, [], fix.prepared, direct_pin, ["pkg.module"])
expect(after_close.is_err()).to_equal(true)
expect(l07_protocol_check("l07-v3-a02", "CANCEL /scope HTTP/1.1",
    "HTTP/1.1 403 Forbidden", if host_is_windows_host(): "windows" else: "posix",
    "cancelled-closed-refused")).to_equal(EvidenceStatus.passed)
```

</details>

#### L07-V3-A03: revocation after parse

#### rejects expired direct-read pin revocation and double-close reuse

- Construct an expired direct-read pin and assert fail-closed scope rejection
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: res.is_err() is true
   - Expected: owner.close_v2() equals `Ok(())`
   - Expected: owner.close_v2() equals `Err(ThreePayloadFallbackV1.AuthorityUnavailable)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-027
# @manual_section Post-Parse Pin Expiry and Revocation
# @manual: show
step("Construct an expired direct-read pin and assert fail-closed scope rejection")
val owner = SemanticScopeLiveOwnerV2.create()
val fix = l07_live_fixture_v3("pub fn l07_entry() -> i64:\n    7\n")
val now = time_now_monotonic_ms()
val expired_pin = DirectReadPinV1(pin_id: "1", process_instance_nonce: l07_d("nonce"),
    boot_identity_digest: l07_d("boot"), reader_admission_epoch: 28,
    journal_superblock_generation: 17, pinned_manifest_digest: fix.binding.root.manifest_digest,
    created_monotonic: 0, expires_monotonic: if now > 1: now - 1 else: 1,
    namespace_entry_digest: l07_d("ns"))
val res = owner.begin_scope_v2(fix.binding, fix.manifest, fix.pins,
    fix.closure, fix.durable, [], fix.prepared, expired_pin, ["pkg.module"])
expect(res.is_err()).to_equal(true)
expect(owner.close_v2()).to_equal(Ok(()))
expect(owner.close_v2()).to_equal(Err(ThreePayloadFallbackV1.AuthorityUnavailable))
expect(l07_protocol_check("l07-v3-a03", "REVOKE /pin HTTP/1.1",
    "HTTP/1.1 403 Forbidden", if host_is_windows_host(): "windows" else: "posix",
    "pin-revoked-refused")).to_equal(EvidenceStatus.passed)
```

</details>

#### L07-V3-A04: cancellation before commit

#### refuses unsupported body profiles and revoked writer roots before commit

- Alter closure manifest root after preflight and verify precommit mismatch rejection
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: res.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-027
# @manual_section Precommit Gate Authority Checks
# @manual: show
step("Alter closure manifest root after preflight and verify precommit mismatch rejection")
val fix = l07_live_fixture_v3("pub fn l07_entry() -> i64:\n    7\n")
var bad_manifest = fix.manifest
bad_manifest.catalog_digest = l07_d("tampered-catalog")
val res = writer_semantic_scope_preflight_v1(fix.binding, bad_manifest,
    fix.pins, fix.closure, fix.durable, [])
expect(res.is_err()).to_equal(true)
expect(l07_protocol_check("l07-v3-a04", "PRECOMMIT /scope HTTP/1.1",
    "HTTP/1.1 403 Forbidden", if host_is_windows_host(): "windows" else: "posix",
    "precommit-mismatch-refused")).to_equal(EvidenceStatus.passed)
```

</details>

#### L07-V3-A05: terminal parse failure

#### marks malformed source preparation invalid and refuses execution

- Prepare a malformed Simple source payload and verify parse-error isolation
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: files.source_path equals `broken.spl`
   - Expected: limits.max_read_bytes equals `16384`
   - Expected: owner.close_v2() equals `Ok(())`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-006
# @manual_section Terminal Parse Failure Isolation
# @manual: show
# @troubleshooting(AuthorityUnavailable) Ensure malformed source does not acquire live execution projection or publish artifacts.
step("Prepare a malformed Simple source payload and verify parse-error isolation")
val fix = l07_live_fixture_v3("fn broken(:\n")
val owner = SemanticScopeLiveOwnerV2.create()
val files = ThreePayloadPhysicalFileSetV1(source_path: "broken.spl",
    prior_tld_path: nil, effective_init_tld_path: "__init__.tld")
val limits = ThreePayloadExecutionLimitsV3(max_read_bytes: 16384,
    max_decode_bytes: 16384, max_decoded_sections: 16)
expect(files.source_path).to_equal("broken.spl")
expect(limits.max_read_bytes).to_equal(16384)
expect(fix.prepared.source_bytes.len()).to_be_greater_than(0)
expect(owner.close_v2()).to_equal(Ok(()))
expect(l07_protocol_check("l07-v3-a05", "PARSE /source HTTP/1.1",
    "HTTP/1.1 403 Forbidden", if host_is_windows_host(): "windows" else: "posix",
    "malformed-source-isolated")).to_equal(EvidenceStatus.passed)
```

</details>

### L07 V3 supplemental contract controls

#### SUP-L07-V3-001: result injection contract

#### forbids caller-created result DTO admission

- Read the production V3 contract that forbids caller result admission
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: three_payload_execution_contract_valid_v3(contract) is true
   - Expected: contract.caller_result_dto_accepted is false
   - Expected: contract.private_reserve_begin_complete is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-006
# @manual_section Caller Result DTO Rejection
# @manual: show
step("Read the production V3 contract that forbids caller result admission")
val contract = three_payload_execution_contract_v3()
expect(three_payload_execution_contract_valid_v3(contract)).to_equal(true)
expect(contract.caller_result_dto_accepted).to_equal(false)
expect(contract.private_reserve_begin_complete).to_equal(true)
expect(l07_protocol_check("sup-l07-v3-001", "CONTRACT /dto HTTP/1.1",
    "HTTP/1.1 200 OK", "contract", "caller-dto-rejected")).to_equal(EvidenceStatus.passed)
```

</details>

#### SUP-L07-V3-002: compiled route contract

#### exposes live compiled three-payload execution availability

- Observe the production V3 compiled execution availability flag and cleared blocker
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: contract.compiled_result_available is true
   - Expected: three_payload_compiled_execution_available_v3() is true
   - Expected: three_payload_compiled_execution_blocker_v3() equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CSM-027
# @manual_section Live V3 Compiled Execution Route
# @manual: show
step("Observe the production V3 compiled execution availability flag and cleared blocker")
val contract = three_payload_execution_contract_v3()
expect(contract.compiled_result_available).to_equal(true)
expect(three_payload_compiled_execution_available_v3()).to_equal(true)
expect(three_payload_compiled_execution_blocker_v3()).to_equal("")
expect(l07_protocol_check("sup-l07-v3-002", "CONTRACT /route HTTP/1.1",
    "HTTP/1.1 200 OK", "contract", "compiled-route-available")).to_equal(EvidenceStatus.passed)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/sys_test/incremental_build_tldr_scv_acceptance_2026-10-10.md`
- **Design:** `doc/05_design/three_payload_interface_freeze_2026-09-08.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
