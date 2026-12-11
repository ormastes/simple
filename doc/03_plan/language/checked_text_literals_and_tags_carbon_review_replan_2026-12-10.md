# Carbon Review & Replan — Checked Text Literals and Typed Attribute Tags

**Date:** 2026-12-10
**Branch / Audited Baseline:** `origin/release/1.0.0` (`e9f42912c2a`)
**Source Decision Document:** [checked_text_literals_and_tags.md](checked_text_literals_and_tags.md)
**Carbon Architecture v1:** [checked_text_literals_and_tags_carbon_v1.md](../../04_architecture/language/checked_text_literals_and_tags_carbon_v1.md)
**Carbon Detail Design:** [checked_text_literals_and_tags_carbon_design_2026-12-10.md](../../05_design/language/checked_text_literals_and_tags_carbon_design_2026-12-10.md)
**Agent Tasks:** [checked_text_literals_and_tags_carbon.md](../agent_tasks/checked_text_literals_and_tags_carbon.md)
**SPipe System Test Plan:** [checked_text_literals_and_tags.md](../sys_test/checked_text_literals_and_tags.md)

---

## 1. Live `release/1.0.0` Carbon Baseline & Zero-Duplication Ledger

Auditing [checked_text_literals_and_tags.md](checked_text_literals_and_tags.md) against `origin/release/1.0.0` (`e9f42912c2a`) establishes exact Carbon library pack boundaries and prevents parallel parsers, registries, or lint engines:

| Plan Area | Live `release/1.0.0` Owner(s) | Carbon Pack | Zero-Duplication Carbon Decision |
|---|---|---|---|
| **IPv4/IPv6 Pure Parse Core** | `src/lib/common/net/addr.spl` (`Ipv4Addr`, `Ipv6Addr`, `IpAddr`) | `simple_common` (`1.19.0 -> 1.20.0`) | Place `IpParseErr`, `Ipv4Addr.parse`, `Ipv6Addr.parse`, and `IpAddr.parse` directly inside `std.common.net.addr` and share them for both compile-time checked literals and dynamic parsing. Zero duplicate IP validators in `src/compiler/`. |
| **Checked Suffix Registry & Cache Keys** | `src/compiler/00.common/suffix_registry.spl`, `src/compiler/90.tools/suffix_registry.spl` | `compiler_front` (`1.11.0`), `compiler_codegen` (`1.10.0`) | Extend `SuffixEntry` with optional checked-text metadata (`input_kind`, `admits_raw`, `admits_multiline`, `grammar_version`, `validator_id`, `const_repr_kind`) and `resolve_checked_visible`; re-export/align in `90.tools/suffix_registry.spl` instead of building a second suffix registry. |
| **Typed Attribute Tags & Layout Equivalence** | `src/compiler/00.common/_Attributes/layout_attrs.spl`, `decl_attrs.spl`, `attributes.spl` | `compiler_front` (`1.11.0`) | Replace string-only `extract_string_arg` calls in tag positions with `extract_tag_arg` and a table-driven domain catalog (`AttrTagDomainSchema`) covering closed, extensible pass-through, and free-text parameters. |
| **Frontend Validation & Lowering** | `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl`, `decorator_check.spl`, `_FlatAstBridge/convert_nodes.spl`, `core/interpreter/eval.spl` | `compiler_front` (`1.11.0`) | Preserve `_path` (`Path` + `LazyPathTemplate`) unchanged; validate `_ip`/`_ipv4`/`_ipv6`/`_file` pre-DCE and lower valid literals directly to typed AST/HIR constants (`IpAddr.V4(...)`, `IpAddr.V6(...)`, `Path`). |
| **Diagnostics, Lint & EasyFix Migration** | `config/policy/diagnostic_policy.sdn`, `src/compiler/35.semantics/lint/*`, `src/compiler/90.tools/lint/*` | `compiler_hir` (`1.12.0`), `compiler_codegen` (`1.10.0`) | Register `E_INVALID_LITERAL_FORMAT`, `E_UNKNOWN_TAG`, `E_UNSUPPORTED_TARGET_FEATURE`, `W_UNKNOWN_TAG`, and `SPL-TAG-001` (`quoted_attribute_tag`) in the single canonical `StaticLintRule` + `DiagnosticRulePolicy` pipeline; update `sffi_lint.spl` & `mdsoc_plus_ecs_advisory.spl` to accept bare tags before migrating `src/`. |
| **CLI `--check-literals` Mode** | `src/app/cli/check.spl` | `compiler_driver` / CLI | Wire `--check-literals` inside existing `run_check` dispatch without adding files to `src/app/cli/main.spl` closure (`<= 1669`). |

---

## 2. Carbon Wave Breakdown (`CTL-W0..W5`)

| Wave | Scope | Verification Gate |
|---|---|---|
| **CTL-W0** | Sync `release/1.0.0`, inventory baseline, author Carbon + SPipe planning pack | `build-carbon-libs.shs --check-versions` green (`0` cycles) |
| **CTL-W1** | Pure parsing core in `std.common.net.addr` (`IpParseErr`, `Ipv4Addr.parse`, `Ipv6Addr.parse`, `IpAddr.parse`) + lexical path validator | `test/01_unit/lib/common/net/ip_addr_parse_spec.spl` PASS |
| **CTL-W2** | `SuffixRegistry` checked bindings, `layout_attrs`/`decl_attrs` tag domains, `diagnostic_policy.sdn` entries | `checked_suffix_registry_spec.spl` + `attribute_tag_validation_spec.spl` PASS |
| **CTL-W3** | Frontend pre-DCE validation, span mapping, constant lowering, bridge/interp parity, `--check-literals` | `path_literal_spec.spl`, `lazy_path_literal_spec.spl`, `checked_text_literals_spec.spl` PASS |
| **CTL-W4** | Updated `sffi_lint`/`mdsoc_plus_ecs_advisory`, new `SPL-TAG-001` + EasyFix + bare-tag migration across `src/` | `attribute_tag_lint_spec.spl`, `typed_attribute_tags_spec.spl`, `0` `SPL-TAG-001` on migrated `src/` |
| **CTL-W5** | Update `doc/07_guide/language/syntax.md` + `units.md`, generate `doc/06_spec/03_system/language/policy/*.md`, bump Carbon packs, audit & merge PR | All audits + compiler/lib/MCP checks + PR merged to `release/1.0.0` |

---

## 3. Carbon DOD Constraints

1. **Zero slim-core closure growth:** New logic lives inside existing `00.common`, `10.frontend`, `35.semantics`, `90.tools`, and `std.common.net` modules (or standalone test-only specs), verified by `slim_core_closure_ratchet_spec.spl`.
2. **Dual-reader before writer migration:** Bare `@repr(C)` and `@export(C)` readers (`layout_attrs.spl`, `decl_attrs.spl`, `sffi_lint.spl`, `mdsoc_plus_ecs_advisory.spl`) and bootstrap parser compatibility are verified before running the bare-tag migration across `src/`.
3. **Carbon pack version hygiene:** Bump `semver` / `abi_minor` in `config/build/carbon_lib_packs.sdn` for every modified pack whose public interface changed, and verify `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` passes with `0` cycles.
4. **Cooperative review plan:** `N/A` — single high-capability Carbon execution lane with full unit, SPipe, audit, and PR diff verification.

---

## 4. Bare-Tag Migration & Held Kernel Policy Disposition

Executing `apply_attribute_tag_easyfix_source` (`SPL-TAG-001`) across `src/` (excluding `src/compiler_rust/` and `src/runtime/vendor/`) produced:

- **Files scanned:** `20594`
- **Migrated files:** `100`
- **Migrated `SPL-TAG-001` findings:** `670` (canonicalized to bare `@repr(C)`, `@export(C)`, etc.)
- **Remaining `SPL-TAG-001` findings in migrated `src/`:** `0`
- **Updated dual-reader checks & advisories:** `src/compiler/00.common/_Attributes/{layout_attrs,decl_attrs,attributes}.spl`, `src/compiler/35.semantics/lint/{sffi_lint,mdsoc_plus_ecs_advisory,param_tag}.spl`, `scripts/check/check-backend-plugin-produced-exports.shs`, `scripts/check/check-x86-64-vmm-address-space-source.shs`.

### Held SHA-Pinned `src/os/kernel/` Policy Files (`7` files present)

The following policy sources carry `owner_source_sha256` integrity pins verified by freestanding kernel contract checks; editing their `@export("C")` annotations in place would break SHA pins without regenerating freestanding policy artifacts, so they remain held (dual readers accept both `@export("C")` and `@export(C)`):

| File | Disposition | Contract Owner |
|---|---|---|
| `src/os/kernel/arch/cortex_m33/access_policy.spl` | Held (`owner_source_sha256` pin) | `scripts/check/check-cortex-m-access-policy-source-contract.shs` |
| `src/os/kernel/arch/cortex_m33/scalar_parser_fs_policy.spl` | Held (`owner_source_sha256` pin) | `scripts/check/check-cortex-m-access-policy-source-contract.shs` |
| `src/os/kernel/arch/arm32/cosmos/cosmos_ftl_policy.spl` | Held (`owner_source_sha256` pin) | `scripts/check/check-cosmos-ftl-policy.shs` |
| `src/os/kernel/arch/arm32/cosmos/cosmos_ftl_nfc_backend_policy.spl` | Held (`owner_source_sha256` pin) | `scripts/check/check-cosmos-ftl-policy.shs` |
| `src/os/kernel/arch/riscv64/boot_tcp_policy.spl` | Held (`owner_source_sha256` pin) | `src/os/kernel/arch/riscv64/` SHA pin |
| `src/os/kernel/arch/riscv64/freestanding_policy.spl` | Held (`owner_source_sha256` pin) | `src/os/kernel/arch/riscv64/` SHA pin |
| `src/os/kernel/boot/riscv_noalloc_pmm.spl` | Held (`owner_source_sha256` pin) | `src/os/kernel/boot/` SHA pin |

*(Note: `src/os/kernel/arch/arm32/cosmos/cosmos_nvme_media_policy.spl` is absent on this branch.)*

---

## 5. Linked SPipe System Specs & Manuals

- Executable SPipe specs:
  - [`checked_text_literals_spec.spl`](../../../test/03_system/language/policy/checked_text_literals_spec.spl)
  - [`typed_attribute_tags_spec.spl`](../../../test/03_system/language/policy/typed_attribute_tags_spec.spl)
- Scenario manuals:
  - [`checked_text_literals_spec.md`](../../06_spec/03_system/language/policy/checked_text_literals_spec.md)
  - [`typed_attribute_tags_spec.md`](../../06_spec/03_system/language/policy/typed_attribute_tags_spec.md)

