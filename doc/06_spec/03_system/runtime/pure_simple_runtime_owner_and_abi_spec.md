# Pure Simple Runtime Owner, Layout, Provenance & ABI Cutover — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [pure_simple_runtime_owner_and_abi_spec.spl](../../../../test/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.spl))
**Source SHA-256:** `0a692f803f06507354397bbaf24e33412e27b74b12414678b5e9ff06ffb3ed70`
**Requirements Covered:** `REQ-PRSB-001`, `REQ-PRSB-002`, `REQ-PRSB-003`, `REQ-PRSB-004`, `REQ-PRSB-005`, `NFR-PRSB-001`, `NFR-PRSB-002`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying family-granular runtime-symbol ownership resolution (`simple-runtime-owner-policy/v1`), pure-Simple `rt_array_len` fast/slow path and `enum_wire` layout compatibility, cross-owner memory group coherence checks, link-to-source provenance (`simple-runtime-provenance/v1`), receipt-gated baseline retirement (`simple-runtime-migration-receipt/v1`), and `v1-legacy-rt` rejection under `v2-pure-simple`.

## Audience

Runtime, compiler backend, linker, and release engineers.

## Scope

Covers family-granular runtime selection (`pure_array` vs unqualified `ownership_mem`), pure-array header layout fast paths, provenance validation, and ABI generation handshake enforcement.

## Assumptions and Preconditions

- [runtime_owner_policy_v1.sdn](../../../../config/policy/runtime_owner_policy_v1.sdn) is present and valid.

## Primary Workflow

1. Resolve `pure_array` and `ownership_mem` families via `llvm_runtime_owner_resolve_family_v2` and verify mixed-owner memory groups fail closed.
2. Validate tagged array fast-path eligibility, zero allocation/future counts, invalid-handle fallback, `enum_wire` compatibility, and tagged byte checks.
3. Verify clean `v2-pure-simple` provenance ledgers, reject seeded `rt_*` symbol leaks and unattributed baseline drops, and confirm `v1-legacy-rt` artifacts fail closed before execution.

## Unsupported and Limitations

- Full Stage 4 multi-host ELF/PE/Mach-O linking of every migrated runtime family remains gated on native platform runners.

## Scenarios

- **Family-Granular Owner & Coherence (`REQ-PRSB-001`, `REQ-PRSB-004`):** `pure_array` resolves to `simple` and cedes 3 symbols; unqualified `ownership_mem` returns `UNQUALIFIED_RUNTIME_FAMILY`; mixed `ownership_mem` groups return `OWNERSHIP_GROUP_CONFLICT`.
- **Pure Array Fast Path (`REQ-PRSB-003`, `NFR-PRSB-002`):** Valid header yields `len=3`, `fast=true`, `allocs=0`, `fut=false`; invalid handles return `0` without colliding with `enum_wire` multi-field arity.
- **Provenance, Retirement & ABI Handshake (`REQ-PRSB-002`, `REQ-PRSB-005`, `NFR-PRSB-001`):** Clean `v2-pure-simple` ledger passes; seeded `rt_array_len` fails with `RESIDUAL_LEGACY_RT_SYMBOL`; receipt-less drops fail; `v1-legacy-rt` plugins are rejected with `ABI_GEN_LEGACY_REJECTED`.

## Evidence Captures

```text
exec captures:
- array_owner=simple;ceded_count=3;blocked_mem=UNQUALIFIED_RUNTIME_FAMILY;missing_fam=ERR_UNKNOWN_FAMILY;mixed_err=OWNERSHIP_GROUP_CONFLICT
- len=3;fast=true;allocs=0;fut=false;bad_len=0;enum_ok=true;enum_bad=false;bytes_ok=3;bytes_err=-22
- ledger_ok=PROVENANCE_VALID;leak_err=RESIDUAL_LEGACY_RT_SYMBOL;unattributed=UNATTRIBUTED_BASELINE_DROP;receipt_ok=RETIREMENT_RECEIPT_VERIFIED;old_admit=false;old_code=ABI_GEN_LEGACY_REJECTED
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.spl`.

## Generation History

- `2026-12-10`: Authored pure-Simple runtime owner and ABI system manual (`AUTHORED`).
