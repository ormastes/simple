# prebuilt_library_reuse_spec

> System-level verification for Wave 2 (`BP-W2-PREBUILT`): prebuilt Carbon library pack reuse, strict layered cache/identity separation, read-only `.lib.sdn` / `carbon_lib_packs.sdn` resolution with zero recompile work (`parsed=0, typed=0, lowered=0, emitted=0`), compatibility admission, and exact invalidation across private body, public API, generic/inline, macro/AOP, and target/flag mutations.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# prebuilt_library_reuse_spec

System-level verification for Wave 2 (`BP-W2-PREBUILT`): prebuilt Carbon library pack reuse, strict layered cache/identity separation, read-only `.lib.sdn` / `carbon_lib_packs.sdn` resolution with zero recompile work (`parsed=0, typed=0, lowered=0, emitted=0`), compatibility admission, and exact invalidation across private body, public API, generic/inline, macro/AOP, and target/flag mutations.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Build Performance |
| Status | Active |
| Source | `test/03_system/compiler/build_perf/prebuilt_library_reuse_spec.spl` |
| Updated | 2026-12-07 |
| Wave | `BP-W2-PREBUILT` |

## Purpose and audience

Readers: compiler, build-system, and release engineers verifying that prebuilt Carbon domain library packs (`libsimple_<pack>-<semver>-<triple>-<tier>.a` + `.lib.sdn`) are resolved read-only from app compile and dependency input paths with strict layered cache separation and exact invalidation.

## Operator workflow

```sh
SIMPLE_LIB=src simple-test-runner.exe test test/03_system/compiler/build_perf/prebuilt_library_reuse_spec.spl --mode=interpreter
```

## Verification guidance

- Parse CAS cells (`parse-cas-v1`) must never substitute for semantic interface, body-specialization, archive, executable, or runtime-package artifacts.
- Two distinct applications resolving identical immutable prebuilt libraries must record `parsed=0, typed=0, lowered=0, emitted=0` and keep distinct consumer manifests and attempt-private linker copies.
- Compatibility checks fail closed on target triple, CPU tier, ABI major/minor, semantic mode, `debug`/`spy`/`release` build profile, compiler identity, runtime identity, and archive SHA-256 tamper.
- Private non-inlined function body edits rebuild only the edited library and relink dependent executables (`RELINK_ONLY`) while leaving dependent libraries and unrelated consumers `UP_TO_DATE`; public API, `@inline`/generic, constant, macro/AOP, and target/flag mutations invalidate the exact affected downstream closure.

## Scenarios

### Wave 2 BP-W2-PREBUILT: Prebuilt Carbon library reuse and layered cache

#### reuses immutable prebuilt libraries across two distinct applications with parsed=0 typed=0 lowered=0 emitted=0

- Stage immutable prebuilt `simple_common` and `simple_nogc_sync_mut` archives and `.lib.sdn` sidecars
- Resolve prebuilt libraries read-only for `app_alpha` and `app_beta` via `target_resolve_prebuilt_carbon_libs_v1`
- Verify `parsed=0`, `typed=0`, `lowered=0`, `emitted=0`, `reused_pack_count=2`, and read-only `exports_index`
- Stage distinct attempt-private linker inputs for both apps via `native_dependency_inputs_load_with_compat_v1` and `native_dependency_inputs_resolve_prebuilt_v1`
- Confirm immutable prebuilt archives remain byte-identical after both app resolutions

#### enforces strict layered cache separation so a Parse CAS HIT never implies or substitutes for an object or archive HIT

- Compute all 6 layered cache identities (`parse_cas_key`, `semantic_iface_key`, `body_spec_key`, `archive_key`, `executable_key`, `runtime_pkg_key`) and verify pairwise separation
- Verify `frontend_shared_parse_implies_object_hit_v1` and `prebuilt_parse_hit_substitutes_archive_v1` always return `false`
- Verify `artifact_kind_matches_cache_layer_v1` rejects `parse-cas` for archive/object/binary kinds
- Verify `frontend_shared_parse_cell_encode_v1` rejects archive and action-receipt payloads
- Publish and decode a Parse CAS cell (`parse-v1/<key>.spc`) and confirm `verify_parse_hit_never_substitutes_artifact_v1` refuses `parse-cas` substitution
- Verify sidecars tagged `cache_layer: "parse-cas"` fail closed with `LayerViolation:ParseCasCannotSubstituteArchive`

#### verifies compatibility keys for target, ABI, semantic mode, debug/Spy vs release, and compiler/runtime identity

- Verify target triple mismatch (`ArchiveMissing` / `TripleMismatch`), ABI major out-of-window (`AbiOutOfWindow`), and ABI minor newer (`AbiMinorTooNew`) are refused
- Verify `SemanticModeMismatch`, `BuildProfileMismatch` (`debug` vs `release`, `spy` vs `release`), `CompilerIdentityMismatch`, and `RuntimeIdentityMismatch`
- Verify archive byte tampering fails closed with `HashMismatch`

#### separates private body edit, public API edit, generic/inline edit, macro/AOP edit, and target/flag change with exact downstream invalidation

- Private non-inlined body edit: edited library `REBUILD_LIB` (`private-body`), dependent library `UP_TO_DATE` (`parsed=0, emitted=0`), dependent executable `RELINK_ONLY` (`parsed=0`), unrelated app `UP_TO_DATE`
- `@inline` / generic body edit: `iface_digest` unchanged, `spec_facts_digest` changes -> edited library `REBUILD_LIB` (`spec-facts-leak`), affected downstream library & executable `REBUILD_AND_RELINK` (`dep-spec-facts`), unrelated app `UP_TO_DATE`
- Macro / AOP (`macro`, `@aspect`) body edit: `spec_facts_digest` changes -> exact affected downstream invalidation
- Public API edit: blocked with `VERSION_BUMP_REQUIRED` until bumped, then rebuilds exact affected downstream closure while leaving unrelated app `UP_TO_DATE`
- Target / build-profile flag change: `compat_digest` changes -> invalidates affected packs and downstream dependents while leaving unrelated unchanged packs `UP_TO_DATE`

</details>
