# Wave R3 Evidence: Excluded Specs Speedup & Remaining 6-Spec Diagnosis (2026-12-22)

- **Branch:** `work/rel100-carbon-wave-r3-excluded-specs-speedup-20261222`
- **Base commit (`R_BASE`):** `f44a9429e0d97992418a0350c917d821af11e994`
- **Implementation commit (`FIX_SHA`):** `1bd66fbc4888e3a09652c2103a30292f828e9c3f`
- **Host / runtime:** `linux_aarch64`, frozen bootstrap seed `<wave-r-base-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`), `systemd-run --user --scope -q -p MemoryMax=4G env SIMPLE_LIB=src`
- **Boundary check:** Zero edits to `src/os/`, `src/compiler_rust/`, `src/lib/common/database/`, `todo_db.sdn`, `scripts/check_release_payload.shs`, `font_types.spl`, ProRes/DNxHR/HLS/NVMe. Zero Cargo commands. Zero weakened assertions.

## 1. Root-Cause Optimizations Landed in `1bd66fbc4888e3a09652c2103a30292f828e9c3f`

### 1a. `src/lib/common/ui/theme_package_wire.spl`
- Replaced per-byte `byte_at(i)` loops with bulk `value.bytes()` (measured `0.097ms` vs `115ms` on 23,735-byte Aetheric dark theme CSS — **1,180x** faster).
- Collapsed `_theme_wire_hex_encode` from 6 passes (including double UTF-8 re-validation of 47KB/98KB pure-ASCII hex) into 1 LUT hex-encode pass with ASCII fast-path and `bytes_to_text(...)`, retaining full `validated_utf8_bytes_to_text_linear` + roundtrip byte equality whenever any byte `>= 0x80` is present.
- Updated `_theme_wire_hex_decode` to use `value.bytes()`, inline hex nibble decoding (removing 145k+ AST helper calls per install-wire decode), and skip redundant UTF-8 re-validation/roundtrip copy for pure-ASCII payloads while preserving full validation for non-ASCII bytes.
- Switched `_theme_wire_check_envelope` to `for code in raw:` and `_theme_wire_hash_valid` to `value.bytes()`.
- Fixed COW reassignment (`active_shadows = active_shadows.push(...)` -> `active_shadows.push(...)`; same for `inactive_shadows`).

| Microbenchmark (`aetheric_dark_theme_render_snapshot`, 98,628-byte install wire) | Before | After | Speedup |
|---|---|---|---|
| `theme_package_install_wire_v1_encode` | `3,033 ms` | **`500 ms`** | **6.07x** |
| `theme_package_install_wire_v1_decode` | `3,370 ms` | **`993 ms`** | **3.39x** |
| `simple_web_content_full_html_with_install_wire` | `3,378 ms` | **`2,499 ms`** | **1.35x** |
| `simple_web_content_full_html_matches_install_wire` | `3,370 ms` | **`2,488 ms`** | **1.35x** |

### 1b. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_{types,css_rules}.spl`
- Added `prop_index: Dict<text, i32>` (last-wins) and `memo_dict: Dict<text, text>` to `CssVarResolutionState`, replacing `O(P)` backward property scans and `O(M)` memo scans in `_css_resolve_vars` with `O(1)` Dict lookups.
- Retained stripped `<style>` block contents between pass 1 and pass 2 of `_extract_css_vw_with_rule_limit` so pass 2 avoids re-scanning `<style>` tags and re-running `_css_strip_comments`.
- Fast-skipped `var(--name)` references (`dd >= 4 and css.substring(dd - 4, dd) == "var("`), cached `{`/`}` search offsets, and advanced `pos = brace + 1` when `brace < colon` inside `_css_collect_scoped_custom_props`.

| Phase trace (`SIMPLE_WEB_PHASE_TRACE=1`, 23,735-byte Aetheric CSS) | Before | After | Delta |
|---|---|---|---|
| `ppc_props_us` | `230,831 us` | **`155,624 us`** | **-32.6%** |
| `ppc_var_us` | `297,796 us` | **`98,834 us`** | **3.01x faster** |
| `pp_css_us` | `885,269 us` | **`599,897 us`** | **-32.2%** |
| `phase=parse` | `1,017 ms` | **`707 ms`** | **-30.5%** |
| `draw_ir_themed_us` | `1,669 ms` | **`1,408 ms`** | **-15.6%** |
| `artifact_themed_us` | `2,197 ms` | **`1,941 ms`** | **-11.7%** |

## 2. Verification: Excluded Spec & Sibling Unit Specs

| Spec | Command | Result | Wall / RSS |
|---|---|---|---|
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` (before, 2026-08-27 §2a) | `timeout 900 bin/simple test` | `rc=1` | `394s` |
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` (before, Wave R3 baseline) | `timeout 50 test --mode=interpreter` | `timeout (rc=124)`, 0 reported | `50.03s` |
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` (**after**) | `timeout 120 test --mode=interpreter` | **`28 executed, 27 passed, 1 failed (rc=1)`** | **`65.62s` / `1,115 MB`** |
| `test/01_unit/lib/common/ui/theme_package_wire_spec.spl` | `run` | **`17/17 PASS`** | — |
| `test/01_unit/lib/common/ui/theme_wire_number_codepoint_bound_spec.spl` | `run` | **`6/6 PASS`** | — |
| `test/01_unit/lib/common/ui/theme_package_wire_native_abi_probe_spec.spl` | `run` | **`2/2 PASS`** | — |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_var_aetheric_theme_sheet_host_spec.spl` | `test --mode=interpreter` | **`2/2 PASS`** | `4.06s` |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_var_unresolved_fail_closed_spec.spl` | `test --mode=interpreter` | **`8/8 PASS`** | `4.17s` |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_box_shadow_and_supports_spec.spl` | `test --mode=interpreter` | **`22/22 PASS`** | `1.82s` |

Notes on `simple_web_window_renderer_spec.spl`:
- Cut wall time **6.0x** (`394s -> 65.62s`) and completes all 28 examples cleanly without timing out.
- Single failure is pre-existing (matches 2026-08-27 §2a `rc=1`): `keeps unchanged content identity stable and changes it on mutation` (`expected 2172276232888889231 to equal 2172276232893633702` across two independent caches on identical HTML).
- Still **>60s** (`65.62s`) and `rc=1`, so this spec stays **OPEN** honestly.

## 3. Honest Status of All 6 Remaining Non-Frozen Specs

1. `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` — **IMPROVED (`394s -> 65.62s`, `27/28`, 1 pre-existing `rc=1` failure)**; stays open.
2. `test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl` — **DIAGNOSED (`timeout 70.42s rc=124`, `MAXRSS=3.03 GB`)**: module load alone takes `~31s` (`3.0 GB` RSS); `BrowserRuntimeState.create` one-time template build takes `2.73s` (`clone_state_us=5.4ms`); `dowhile_50k` takes `4.52s`; `run` mode completes `10/45` examples in `70.42s` with **3 failures**:
   - `bounds hostile recursive script execution`: `Expected the recursion limit to terminate the script`
   - `shares one execution budget across nested script loops`: `expected 0 to equal 1`
   - `rejects cross-origin history state URLs without changing the document principal`: `expected [invalid history URL blocked] to contain cross-origin history URL blocked: https://evil.test/planted`
3. `test/01_unit/lib/common/search/unicode_17_0_0_spec.spl` — **INSPECTED (`>60s` AST-interpreter throughput)**: `_unicode_scalar_parity_fingerprint()` loops over all 1,112,064 Unicode scalars with ~14 `_unicode_fold` + property/NFC/lowercase calls per scalar (~28M+ AST statements) plus 20,034-line `NormalizationTest.txt` corpus.
4. `test/01_unit/compiler/50.mir/hwir_zca_target_trap_exhaustive_oracle_spec.spl` — **INSPECTED (`>60s` AST-interpreter throughput)**: 2 configs × 65,536 parcels × 2 prepared strict HWIR evaluators = 262,144 graph evaluations (~393M ops in AST interpreter) plus 131k per-parcel `expect(...)` calls. `host_evaluator.spl` already uses integer opcodes, precomputed masks, and `O(1)` `slot_by_name` Dict.
5. `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer_spec.spl` — **NOT RE-RUN SOLO** (2,780 lines, 123 examples, 520s §2a `rc=1`; benefits from the CSS rule/var speedup above).
6. `test/01_unit/lib/common/web/browser_session_fetch_wasm_chain_spec.spl` — **NOT RE-RUN SOLO** (6,878 lines, 250 examples, 726s §2a `rc=0`).

**Overall tracker status:** **`open` (P3)** — `18/40` real specs remain non-passing `<60s` solo (`12` frozen `src/os` specs in `ormastes/simple-os` + `6` non-frozen specs).
