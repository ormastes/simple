# Carbon Architecture v1 — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture

**Date:** 2026-12-10 (KST)
**Status:** Approved Carbon Architecture (`release/1.0.0` at `6510f4de3fb`)
**Replan Reference:** [conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md](../03_plan/release/1.0.0/conceptual_interface_sdn_sspec_help_config_carbon_review_replan_2026-12-10.md)

---

## 1. MDSOC+ Layering & Unit DAG Topology

```mermaid
flowchart TD
    CID_APP["src/app/interface (app-tools)"] --> STRUCT["src/lib/common/structural/cid_*_v1.spl (std-structural L4)"]
    DOCGEN["src/app/spipe_docgen (app-spipe)"] --> STRUCT
    CLI["src/app/cli (app-cli, unchanged 1669 closure)"] --> REG["command_registry + help_surface_generated_data"]
    UI["src/lib/common/ui (std-ui-model L11)"] --> SDN["src/lib/common/sdn/* + lossless_patch_v1 (std-encoding L1)"]
    STRUCT --> SDN
    STRUCT --> CRYPTO["src/lib/common/crypto/sha256 (std-crypto L3)"]
    LINT["src/compiler/90.tools/lint (c-tools)"] --> IFTR["IFTR001..IFTR010 (interface_*)"]
```

### 1.1 Dependency Rules (Strict Inward Direction)
1. **`std-encoding` (`src/lib/common/sdn/lossless_patch_v1.spl`):** Imports only `std.common.sdn.{value,strict_v1,strict_types_v1,buffer_edit,query}` (`std-encoding`, L1). Zero upward imports to `std-crypto` or `std-structural`.
2. **`std-structural` (`src/lib/common/structural/cid_*_v1.spl`):** Imports only `std-core` (L0), `std-encoding` (L1), and `std-crypto` (L3). Zero imports from `std-ui-model` (L11), `std-tooling` (L12), `app-*`, or `compiler.*`.
3. **`std-ui-model` (`src/lib/common/ui/{access_cli_grammar,access_adapter,semantic_contract}.spl`):** Uses `std-encoding` for `ACCESS_OUTPUT_SDN` without creating cycles with `std-structural`.
4. **`app-cli` (`src/app/cli/`):** Zero new module files added to `src/app/cli/main.spl`'s transitive static closure (`CLI_MAIN_CLOSURE_CEILING = 1669` preserved); `help_surface_generated_data.spl` stays hash-synchronized in-place.
5. **`app-tools` (`src/app/interface/main.spl`):** Standalone CLI capsule for `scan`, `check`, `sync`, `generate`, `explain`, `help`, `config-help`, `config-explain`; consumes `std-structural`, `std-encoding`, `std-crypto`, and `std.nogc_sync_mut.io.file_ops`.

---

## 2. Authority, Secret & Runtime Isolation Boundaries

| Boundary | Authoritative Owner | Non-Bypassable Invariant |
|---|---|---|
| **Bootstrap / Provider Lock** | Immutable `.sci` (`cli_help_gen`, `sci_extension_builder`) | No runtime config directory scanning or hot-reload applied to launcher/provider admission tables. |
| **Config Schema vs Values vs Policy** | `simple.config.schema/v1` vs `*.config.sdn` vs `ConfigAuthorityLockV1` | Schema lookup (`config help`) never initializes providers or reads user values/secrets; `ConfigAuthorityLockV1` enforces hard bounds across all 7 precedence layers; `secret://` refs redact to `[REDACTED:secret_ref]`. |
| **Single-Flight & Cohort Leases** | `CidConfigGroupRuntimeV1` | One physical load per `(group_id, generation)` across N concurrent callers; active `Ready` revisions stay pinned until all `ConfigGroupLeaseV1` handles release; failed reload leaves prior `Ready` cohort active. |
| **Traceability & Suppression** | `cid_trace_verify_v1.spl` + `IFTR001..IFTR010` | Structural errors (duplicate IDs, cycles, secret literals, lossy reverse sync, concurrent hash conflict) cannot be suppressed; suppressions require explicit rule, subject, reason, owner, and expiry; `Planned` unattempted siblings never roll up as `Verified`. |
