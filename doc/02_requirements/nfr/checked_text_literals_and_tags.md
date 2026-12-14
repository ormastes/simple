# Non-Functional Requirements — Checked Text Literals and Typed Attribute Tags

**Date:** 2026-12-10
**Status:** Active Implementation (`release/1.0.0`, Carbon-reviewed)
**Source Plan:** [checked_text_literals_and_tags.md](../../03_plan/language/checked_text_literals_and_tags.md)

---

## NFR Targets & Verification Mechanisms

| ID | Target | Verification Mechanism |
|---|---|---|
| `NFR-CTL-001` | **Zero slim-core closure growth:** `src/app/cli/main.spl` closure count remains `<= 1669` and `default_composition.spl` remains `<= 26`. | `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` |
| `NFR-CTL-002` | **Zero host I/O or non-determinism during compile-time validation:** Literal and tag validators never open files, resolve DNS, read wall clock, or read environment variables. | Pure validator inspection + `scripts/audit/direct-env-runtime-guard.shs` + `scripts/audit/compiler-sync-io-audit.shs` |
| `NFR-CTL-003` | **Zero runtime parse/validation overhead for admitted constants:** Compiled/lowered `"127.0.0.1"_ip` emits constant construction without invoking `.parse()` or emitting panic branches. | Lowering inspection + SPipe scenario `checked_text_literals_spec.spl` |
| `NFR-CTL-004` | **Deterministic portable cache keys:** `checked_literal_cache_key_v1` hashes binding ID, type ID, validator fingerprint, grammar version, cache format version, decoded bytes, and target triple/ABI without host pointers or intern slots. | Unit spec `checked_suffix_registry_spec.spl` + SPipe scenario `checked_text_literals_spec.spl` |
| `NFR-CTL-005` | **UTF-8 / escape byte-accurate diagnostic spans:** Multibyte prefixes preceding a bad octet or token produce exact relative and source byte spans. | Unit spec `ip_addr_parse_spec.spl` + SPipe scenario `checked_text_literals_spec.spl` |
| `NFR-CTL-006` | **Carbon pack version & ABI discipline:** Every modified Carbon library pack (`simple_common`, `compiler_front`, `compiler_hir`, `compiler_codegen`, `compiler_driver`) passes `--check-versions` with `0` cycles and bumped `semver`/`abi_minor` where public APIs change. | `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` |
| `NFR-CTL-007` | **Layout & ABI equivalence:** `@repr(C)` produces identical `LayoutAttr` (`TypeLayoutKind.C`, `is_preserve_order: true`, field offsets/alignment) as `@repr("C")`. | Unit spec `attribute_tag_validation_spec.spl` + SPipe scenario `typed_attribute_tags_spec.spl` |
| `NFR-CTL-008` | **ASCII-only policy SDN & zero `.spl` files in `doc/06_spec`:** `config/policy/diagnostic_policy.sdn` stays ASCII-only and `find doc/06_spec -name '*_spec.spl' \| wc -l` is `0`. | `scripts/check/` audits + `find doc/06_spec` check |
