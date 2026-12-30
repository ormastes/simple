# Nativeall text/byte facade exports missing

**Status:** CLOSED (`fixed`, `2026-12-23`) — standalone Windows x86_64 MSVC archive link confirmed both facade symbols resolve from `simple_runtime` inside `simple_native_all.lib` (`crit_archive_supplies_facade`). Prior status: FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

Canonical bug `nativeall_text_byte_facade_exports_missing_2026_11_07`, claimed by root session `01a1afac/nativeall-text-bytes`; this lane does not modify the shared database. Independent lane at source base `5dba5390b5892dafb363e670aed11acb7741480c`.

The retained strict Windows nativeall link contains two rooted missing names, `rt_string_to_byte_array` and `rt_string_from_byte_array`. The two existing C byte facades in runtime_core_io_exports.c use public runtime APIs. The independent audit rejects whole registration of the two broader C provider TUs because other members have caller ABI, UTF-8 policy and cohort compatibility issues; it does not identify a C-private heap crossing in these byte facades. Existing Rust file_ops.rs already owns rt_text_to_bytes and rt_bytes_to_text and the matching RuntimeValue array/string lifecycle, so two typed Rust wrappers provide the narrow owner-coherent repair without importing unrelated provider exports.

Repair adds two unconditional typed no_mangle exports in that Rust owner. Encoding delegates directly to rt_text_to_bytes. Decoding delegates to rt_bytes_to_text, mapping its invalid-input NIL result to rt_string_new(NULL, 0) for the facade's non-optional empty text convention. Existing helper NIL behavior, packed/boxed byte validation, UTF-8 lossy replacement policy, allocation and copy paths remain unchanged.

Authored actual-owner tests `text_byte_facade_*` cover UTF-8 and embedded NUL round trips, packed and boxed arrays, malformed UTF-8 replacement, empty values, NIL/non-array inputs, out-of-range and non-integer elements, and freeing source arrays/strings before asserting copied results. All allocations and frees use real managed runtime constructors and matching runtime array/string owners.

Duplicate-owner source proof: base git grep of compiler_rust finds only interpreter alias/test references for these names, no Rust definitions. runtime/build.rs c_sources omits runtime_core_io_exports.c and runtime_native.c under both default cpu-simd and native-all-provider; its conditional additions do not include those C owners. native_all Cargo uses the same simple-runtime crate with native-all-provider, and lib.rs reexports that crate. This is source composition proof, not a rebuilt archive admission.

Root reviewed the source/tests and authorized one bounded default-cpu-simd runtime owner attempt. Attempt 1 terminated with Cargo status 101 before tests: runtime_backend_plugin.c includes ../compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h, omitted by this sparse checkout. No tests executed in attempt 1. Root authorized an input-only repair using the successful process-runtime full owned source materialization, followed by one second attempt. Attempt 1 guard stayed within limits (job peak 531193856 bytes; target peak 250781696 bytes; minimum free 7618277376 bytes). Attempt 2 PASS: all three new named text_byte_facade_ tests executed, zero failed, 1414 existing tests filtered out. Bootstrap compile completed in 2m10s; job peak 1271377920 bytes, RSS peak 1167597568 bytes, target peak 281616384 bytes, minimum disk free 7251488768 bytes, resource_error none. No passing tests rerun. Runtime/nativeall archive admission, pure-Simple caller tests, source-matched P2/SSpec and core/MCP qualification: UNRUN. Existing full unsafe-backlog baseline failure is not rerun; this lane modifies no SPL source or audit maps.

Owned evidence: `C:/dev/simple/.git/worktrees/nativeall-text-bytes-d88f/evidence/`. Frozen Windows resource guard SHA256 3c72d99ecbbaf704749261e23ebc4865fbf8f4b4f6252614fab0ce003c442293 copied byte-for-byte from the process-capture lane; attempt 1 ran under its enforced job limits.

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held on `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`).
- `cargo test -p simple-runtime --lib text_byte_facade_`: `3 passed; 0 failed`.
- **Reason kept `verification_pending`:** Runtime/nativeall archive admission and pure-Simple caller tests remain pending.

## 2026-12-23 Verification & Closure (`w5b-lane-e-20261223`, `windows_x86_64`)

- **Verdict:** `CLOSED` (`fixed`, `crit_archive_supplies_facade` PASS on `windows_x86_64` MSVC `14.44.35207`).
- **Archive:** `p4-runtime/simple_native_all.lib` (`120,223,744` bytes, SHA-256 `28f5d8d04a77a2d456255739086f1dd0ef52ae6d4c111c676e979526c27e4ab7`, identical to `pinned-e645221d6c30/.../simple_native_all.lib`).
- **Standalone MSVC link (`link.exe /DLL /MACHINE:X64 /INCLUDE:rt_string_to_byte_array /INCLUDE:rt_string_from_byte_array /MAP:facade9.map`):** exit `0`, zero undefined symbols; both `rt_string_from_byte_array` (`0001:000112ba`) and `rt_string_to_byte_array` (`0001:000112da`) resolve from `simple_native_all:simple_native_all-926988498091aa03.simple_runtime.simple_runtime.c4bad28c4e5d5df3-cgu.08.rcgu.o.rcgu.o`.
- **Specs:** `test/01_unit/scripts/text_byte_facade_exports_prevention_spec.spl` `1/1 PASS` on Windows `SEED` (`--mode=interpreter`). Non-deciding `text_byte_facade_native_spec.spl` was cancelled on `SEED` (3.6 GB RSS) and `P3A` (cold 112k-line SCV scan).
- **Evidence:** `doc/08_tracking/evidence/wave5b_lane_e_nativeall_facade_2026-12-23.md`.
