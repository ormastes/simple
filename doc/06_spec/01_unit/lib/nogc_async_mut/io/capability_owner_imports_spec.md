# Async I/O capability owner imports

> Runtime and library maintainers verify that the async driver can import its

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Async I/O capability owner imports

Runtime and library maintainers verify that the async driver can import its

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Runtime and library maintainers verify that the async driver can import its
pure capability constructors without broadening transport or hardware claims.

## Assumptions and preconditions

Run from the repository root with SIMPLE_BINARY selecting the compiler and
SIMPLE_LIB its source tree. No network connection, timer operation, RDMA
device, or hardware provider is required for these pure model cases.

## Traceability and operator workflow

REQ-SSPEC-UNIT binds the constructor and configuration-gate regressions.
Run `simple test test/01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl --no-db --no-session-daemon --mode=interpreter`.

## Verification and evidence

The pure constructor must copy its explicit flags and leave packet I/O,
SR-IOV and RDMA false. All four enablement/domain combinations exercise the
configuration predicate. The separately discovered timer behavior is covered
by driver_timer_wait_spec.spl rather than mixed into these two model cases.

## Unsupported behavior and limitations

Configuration intent does not establish RDMA hardware readiness, DMA safety,
native backend qualification, performance targets, or MC/DC probe evidence.

## Troubleshooting and generation history

Import visibility failures identify a provider boundary; do not replace them
with fabricated hardware support. The two existing passing model scenario
bodies remain unchanged. Authored 2026-11-30 for
async_io_capability_owner_import_visibility_2026_11_30.

## Scenarios

### Async I/O capability owner imports

#### copies explicit constructor flags without inventing accelerator support

- Construct pure capability data through its intended public owner
   - Expected: caps.backend_name equals `contract-probe`
   - Expected: caps.supports_async is false
   - Expected: caps.supports_batch_io is true
   - Expected: caps.supports_sendfile is false
   - Expected: caps.supports_zero_copy is true
   - Expected: caps.supports_packet_io is false
   - Expected: caps.supports_sriov is false
   - Expected: caps.supports_rdma is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Construct pure capability data through its intended public owner")
val caps = net_backend_capabilities("contract-probe", false, true, false, true)
expect(caps.backend_name).to_equal("contract-probe")
expect(caps.supports_async).to_equal(false)
expect(caps.supports_batch_io).to_equal(true)
expect(caps.supports_sendfile).to_equal(false)
expect(caps.supports_zero_copy).to_equal(true)
expect(caps.supports_packet_io).to_equal(false)
expect(caps.supports_sriov).to_equal(false)
expect(caps.supports_rdma).to_equal(false)
```

</details>

#### requires explicit enablement and a nonzero configured domain

- Check all configuration combinations without claiming hardware readiness
   - Expected: rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: false, protection_domain: 0u32)) is false
   - Expected: rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: false, protection_domain: 7u32)) is false
   - Expected: rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: true, protection_domain: 0u32)) is false
   - Expected: rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: true, protection_domain: 7u32)) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Check all configuration combinations without claiming hardware readiness")
expect(rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: false, protection_domain: 0u32))).to_equal(false)
expect(rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: false, protection_domain: 7u32))).to_equal(false)
expect(rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: true, protection_domain: 0u32))).to_equal(false)
expect(rdma_is_enabled(RdmaTransportConfig(backend_name: "probe", explicit_enable: true, protection_domain: 7u32))).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ca8c3f9eae4fde494768834f1fc2099516b48c5f7927f80f6da525ef6d91c0b9`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ca8c3f9eae4fde494768834f1fc2099516b48c5f7927f80f6da525ef6d91c0b9`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ca8c3f9eae4fde494768834f1fc2099516b48c5f7927f80f6da525ef6d91c0b9`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **90/100**; effective score: **90/100**; blockers: **0**.

SSpec documentization score: 90/100
source: 01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=80 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl:1:1: advice SSDOC-COV-001 [coverage] (-20): the authored requirement defines adverse behavior but no adverse scenario is named
  why: Specifications should explain behavior outside the happy path.
  improve: Add adverse-path scenarios required by the source, or record a reasoned suppression.
01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl:45:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'copies explicit constructor flags without inventing accelerator support' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.spl:58:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'requires explicit enablement and a nonzero configured domain' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/nogc_async_mut/io/capability_owner_imports_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
