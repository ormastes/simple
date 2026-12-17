# Arity census re-audit: the declaration is not ground truth

**Date:** 2026-08-04
**Status:** DEFERRED (2026-12-17) - owner decision needed on the 393 remaining census rows (blocker blk_c10_owner_decision); the gate (advisory push row push-called-but-undefined-functions) is wired and its scanner fixed.

## Why this re-audit happened

A repo-wide call-site arity census checked 237,215 call sites and reduced
1,012 raw candidates to 154 "real" mismatches. It treated every **declaration**
as ground truth by construction: a cluster where N call sites disagreed with
one declaration was always scored as N call-site defects.

Its largest cluster was `wine_vm_commit` — reported as 4 declared parameters
and 96 call sites passing 3. That was **inverted**. The real signature always
had three parameters; `src/lib/common/wine_vm_adapter.spl` was an 89-line stub
that commit `3734fb4a868` re-grew from a 15-line remnant by guessing the API
after a tree wipe destroyed the real 322-line module. Every call site was
correct, and there were 109 of them, not 96.

**The rule the census lacked:** when every call site disagrees with a
declaration in the same way, that is evidence *against the declaration*.

## Measurement trap that nearly repeated the same error

The re-audit's first pass ran against a **stale local checkout**
(`53492af8dc4`), not `origin/main`. At that stale tree `wine_vm_adapter.spl`
was still 89 lines and `awk_tool.spl` still 421 lines, so both looked like
open defects. At the true base both were already restored (322 and 648 lines).
Roughly 127 of the 154 candidates were already dead before this audit started.

**Always re-derive the base from `git ls-remote` before scoring a census.** A
census scored against a stale tree manufactures defects that other lanes have
already fixed.

## Re-classification of all 154 candidates

| Class | Count | What |
|-------|-------|------|
| (ii) **declaration wrong** | **105** | 96 `wine_vm_commit` + 9 `dyn_torch_tensor_*` |
| (i) call sites wrong | 28 | genuine caller defects (20 already fixed by other lanes) |
| (iii) not a call at all | 21 | prose, doctests, AOP pointcuts, deliberate negative fixtures |

Plus the 9 `SAMEFILE` rows the census reported alongside the 154: 5
`_exec_action` (declaration side — `awk_tool.spl` truncation, since restored)
and 4 that are not calls (AOP pointcuts, `>>>` doctests).

**The census's central assumption failed on 68% of its own findings.** It was
right about the direction on only 28 of 154.

### (ii) Declaration wrong — 105

- **`wine_vm_commit` ×96** — the originating case. Fixed upstream before this
  audit; `wine_vm_adapter.spl` is 322 lines at base and declares
  `(space, base, perms)`. All 109 call sites agree.
- **`dyn_torch_tensor_{sum,mean,max,min}_dim`, `argmax`, `argmin`, `slice` ×9**
  — **fixed here, `3c45274ba4b`.** See below.

### (i) Call sites wrong — 28

Still open (8): `terminal_execute` ×1 (passes a `timeout_ms` the declaration
has no parameter for), `scv_export_git_fast_import` ×1 (omits `since`),
`read_log` ×1 (passes 1 of 3), `gui_adapter_new` ×1 (passes 0 of 1),
`compile_options_hash_compute` ×2 (5 of 7; 26 sibling call sites pass 7),
`generate_csrf_token` ×2 (0 of 2, in the stale `test/unit/` duplicate tree
only — the `test/01_unit/` copy is correct).

Already fixed by other lanes (20): `glass_tokens_to_css` ×18,
`build_tree_with_title` ×2 — plus `tool_awk` ×1, counted under `awk_tool.spl`.

Not padded, deliberately: the correct argument *value* is not derivable
(what timeout? which `since` revision? which GUI mode?). Padding a call site
with a guessed value is the same error as guessing a declaration.

### (i) but dead code — the callers never compiled

Two clusters have **unanimous** call-site disagreement yet a coherent,
complete, self-consistent declaration. Unanimity did **not** mean the
declaration was wrong here:

- **`ifconfig` 3/3 pass 0 args.** `src/os/userlib/net.spl` declares
  `ifconfig(if_index: u32) -> Result<NetIfInfo, text>` and implements it over
  syscall 77 for one interface. All three callers write `val ifaces =
  ifconfig()` and then `for iface in ifaces` / `ifaces.len()` — iterating a
  `Result`. The callers were written against an `ifconfig() -> [NetIfInfo]`
  that has never existed.
- **`verify_rv64_qemu_user_proof_contract` 4/4 pass 1 arg.**
  `riscv_formal.spl` declares `(code_start: i64, exit_code: i64)` and forwards
  to `rt_ghdl_verify_return_zero_contract(code_start, exit_code, "rv64")`.
  All four callers pass a single `output` text.

**Refinement of the rule:** unanimous call-site disagreement is evidence
against the declaration *only when the declaration shows independent stub or
reconstruction signs*. When the declaration is coherent and the callers are
incoherent — calling `.len()` on a `Result` — the callers are the dead side.
Check which side is internally consistent, not just which side is outnumbered.

### (iii) Not calls — 21

The census's docstring filter let these through:

- `glass_tokens_to_css` ×6 and `tool_awk` ×2 — **markdown prose** inside spec
  files (`- glass_tokens_to_css() emits ...`, `| tool_awk | Entry fn: ... |`).
- `hart64_step_body`, `hart32_step_body` — **AOP pointcut syntax**,
  `on pc{ execution(* hart64_step_body(..)) }`. Not calls.
- `spawn_isolated` ×2 — `>>>` doctest lines using trailing-closure syntax.
- `cooperative_green_spawn`, `green_spawn`, `multicore_green_spawn`,
  `multicore_green_spawn_sliced`, `thread_spawn` ×5 — deliberate negative
  fixtures under `test/fixtures/concurrency_api_misuse/`, whose filenames are
  literally `*_wrong_arity.spl`. Wrong arity is the point.

## Fixed: 7 cross-crate ABI arity defects (`3c45274ba4b`)

`src/runtime/torch_sffi.h` is the authority — it is what the linker binds to.
Seven `extern fn rt_torch_torchtensor_*` in
`src/lib/common/torch/dyn_sffi_ops.spl` declared **one parameter fewer** than
the C header, and the public `dyn_torch_tensor_*` wrappers propagated it:

| symbol | C header | Simple (before) |
|--------|----------|-----------------|
| `rt_torch_torchtensor_sum_dim` | `(handle, dim, bool keepdim)` | `(handle, dim)` |
| `rt_torch_torchtensor_mean_dim` | `(handle, dim, bool keepdim)` | `(handle, dim)` |
| `rt_torch_torchtensor_max_dim` | `(handle, dim, bool keepdim)` | `(handle, dim)` |
| `rt_torch_torchtensor_min_dim` | `(handle, dim, bool keepdim)` | `(handle, dim)` |
| `rt_torch_torchtensor_argmax` | `(handle, dim, bool keepdim)` | `(handle, dim)` |
| `rt_torch_torchtensor_argmin` | `(handle, dim, bool keepdim)` | `(handle, dim)` |
| `rt_torch_torchtensor_slice` | `(handle, dim, start, end, step)` | `(handle, dim, start, end)` |

Calling a C function through a declaration one argument short leaves the
trailing parameter reading whatever is in the register — silent, not a
compile error.

Three independent lines of evidence put the defect on the declaration:

1. The **C header** declares the longer arity.
2. **All 9 call sites** in `torch_ndarray.spl` already passed it.
3. **`src/lib/gc_async_mut/torch/backend.spl` and `ops.spl`** import these same
   symbols and call them with the full arity
   (`rt_torch_torchtensor_sum_dim(h, dim, keepdim)`,
   `rt_torch_torchtensor_argmax(logits, 1, false)`).

Padding the call sites — the census's prescription — would have cemented the
wrong ABI in place.

**Proof by value:** a cross-check of every `extern fn rt_torch_*` against
`torch_sffi.h` reported **13** arity mismatches before, **6** after.
**Sabotage-verified:** restoring the 2-parameter `sum_dim` extern makes the
check report it again; shortening the `argmax` wrapper makes its call site
diverge again; both clean after restore.

## Open: 6 more torch ABI mismatches (not fixed — would require a guess)

The 6 survivors take a `SplArray* dims` in C but are declared with five scalar
dimension parameters in Simple:

| symbol | C header | Simple |
|--------|----------|--------|
| `rt_torch_tensor_zeros` | `(SplArray* dims)` | `(d0, d1, d2, d3, ndim)` |
| `rt_torch_tensor_ones` | `(SplArray* dims)` | `(d0, d1, d2, d3, ndim)` |
| `rt_torch_tensor_rand` | `(SplArray* dims)` | `(d0, d1, d2, d3, ndim)` |
| `rt_torch_tensor_randn` | `(SplArray* dims)` | `(d0, d1, d2, d3, ndim)` |
| `rt_torch_tensor_empty` | `(SplArray* dims)` | `(d0, d1, d2, d3, ndim)` |
| `rt_torch_tensor_full` | `(SplArray* dims, double)` | `(d0, d1, d2, d3, ndim, fill)` |

Fixing these needs the array-marshalling contract, not an arity edit. Filed
rather than guessed.

## Wipe-casualty sweep across owned `src/`

Method: for every `src/**.spl` at base, compare the current blob against the
largest historical blob for that path. 722 files are under 70% of their
historical maximum — but most are legitimate refactors, so a size drop alone
proves nothing. The discriminator that matched the `wine_vm_adapter` /
`awk_tool` signature is: **the file lost `fn` definitions, and a lost symbol
is still referenced somewhere while being defined nowhere in the tree.** A
split moves the definition, so it stays defined and is filtered out.

### The discriminator's own first version was fail-open — corrected

v1 of the check reported four casualties. **Three were false**, and the
fourth named the wrong symbols. Two fail-open bugs:

- Its "defined today" set counted only `fn NAME`, missing the **`me NAME(...)`
  method-declaration form**, so every method read as undefined. `_find_class_proto`,
  `_is_object_frozen`, `_json_stringify` and `_json_parse_allocated` were
  reported as lost from the JS interpreter; all four are alive and well as
  `me` methods on sibling classes.
- Its "referenced" test matched the declaration site itself and matched names
  inside **string literals**. `prepare_helper_context` in `vhdl_backend.spl`
  was only ever a `me` declaration; `_spawn_from_resolved_bytes` in
  `syscall.spl` appeared only inside `to_contain("...")` assertions.

**A dangling-symbol check that does not model every declaration form the
language offers reports live code as dead.** The corrected version adds `me`
to the defined set, strips string literals, and excludes declaration lines.

### Confirmed results (corrected discriminator)

**95 files** carry at least one lost symbol that is called somewhere and
defined nowhere, spanning **533 distinct symbols**. This is far larger than
the census's scope and needs its own lane. Representative:

| module | current | last intact | dangling symbols |
|--------|---------|-------------|------------------|
| `src/os/tls13/tls13.spl` and 3 more | 611 B | 82,412 B | `_append_bytes` |
| `src/lib/nogc_sync_mut/js/engine/interpreter.spl` | 23,099 B | 165,652 B (13%) | `_resolve_fetch_url`, `_simple_fetch_base_url`, `_simple_fetch_cookie_header`, `_simple_fetch_marker` |
| `src/compiler/80.driver/driver_pipeline.spl` | 237 B | 32,422 B | `get_optimization_config`, `optimize_mir` |
| `src/lib/gc_async_mut/gpu/browser_engine/dom.spl` | 14,421 B | 81,790 B | `be_dom_get_attribute`, `be_dom_get_tag_name`, `be_dom_find_path_to_id` |
| `src/lib/gc_async_mut/gpu/browser_engine/layout.spl` | 7,170 B | 73,082 B | `layout_block`, `layout_inline`, `layout_table` |
| `src/lib/common/text_advanced.spl` | 662 B | 39,684 B | `expandtabs`, `gsub`, `index_of_any`, `is_title`, … |
| `src/lib/gc_async_mut/gpu/browser_engine/text_painter.spl` | 11,690 B | 16,168 B | `browser_render_vector_font_probe_pixels` |

Spot-verified as genuine: `_append_bytes` is defined **nowhere** in owned
`src/` yet called from `src/os/crypto/x25519_mlkem768/hybrid.spl` (3 sites)
and referenced from `handshake13.spl`, `aes_gcm_siv.spl` and
`structural/parse/runtime.spl`. `_resolve_fetch_url` and
`_simple_fetch_base_url` are called in `interpreter_native.spl` in both tier
copies with no definition anywhere. `browser_render_vector_font_probe_pixels`
is imported and called by two specs.

Already repaired before this audit, recorded for the family:
`src/lib/common/wine_vm_adapter.spl` (89 → 322 lines) and
`src/os/tools/shell/awk/awk_tool.spl` (421 → 648 lines; had lost 9 functions
and referenced 3 — `_resolve_multi_expr`, `_exec_printf`, `_exec_assign` —
that it no longer defined).

### Read the symbol list, not the file list

The **file** list is noisy; the **symbol** list is the real signal. A file can
shrink to 1% of its historical size for a perfectly good reason:
`src/os/tls13/tls13.spl` is 14 lines because it is now a deliberate facade —
*"Split from src/os/tls13/tls13.spl to keep module cohesion under the 800-line
source limit"* — that re-exports its parts with `export use`. Nothing was
lost there. What is genuinely broken is `_append_bytes`, and that is true
independently of which file is supposed to hold it.

### Why nothing here was restored

None of these is a clean truncation that history can simply undo. The two
examined closely are **divergent rewrites**, and restoring wholesale would
destroy newer work: `text_painter.spl`'s historical version defines 14
functions the current one lacks, but the current one defines **15 the
historical one lacks** and carries 288 lines that never existed in it
(`_strip_tags`, `_wrap_text`, `_estimate_char_width_px`, the famous-site
corpus layout paths). Two lineages, not one truncation.

Repair needs a per-symbol decision about which lineage is authoritative —
exactly the judgement that, skipped, produced the `wine_vm_adapter` stub in
the first place. Filed rather than guessed.

## Recommendation for the census tooling

1. **Score direction, not just mismatch.** For every cluster, report the arg
   count distribution over *all* call sites. A 100%-disagreement cluster is a
   declaration suspect; a 4-of-34 cluster is a call-site suspect.
2. **Check the declaring file for stub signs** — dramatically shorter than its
   historical maximum, referencing symbols it does not define, re-created from
   a remnant.
3. **Prefer an external authority where one exists.** For `extern fn`, the C
   header settles it with no inference at all.
4. **Re-derive the base from `ls-remote`** before scoring anything.

## Triage 2026-09-13 (BUGFIX-7 lane)

Already has 1 fix landed; remainder is a large repo-wide arity census (237,215 call sites checked) with filed residuals, beyond a single-bug budget. No change made.

## Triage 2026-11-11 (lane p3-ne20) — verdict: LIVE (left open)

Re-checked on origin/release/1.0.0 (worktree @9202f187777): this row's
remaining items are all deliberately-filed judgment decisions, not fixable
defects — (1) the 6 torch ABI mismatches (`rt_torch_tensor_{zeros,ones,rand,
randn,empty,full}`) need the array-marshalling contract design, not an arity
edit; (2) the 8 unpadded call-site defects were left unpadded *on principle*
(guessing `timeout_ms`/`since`/GUI-mode values repeats the census's own
error); (3) the 533-symbol wipe-casualty sweep needs per-symbol lineage
authority decisions (95 files, divergent-rewrite pairs like text_painter.spl).
All three are owner/design-lane work this P3 lane must not guess at. Status
left as-is (the header records the landed fix `3c45274ba4b` and "remainder
filed below", which remains accurate). Lane evidence:
`build/review/p3fix-ne20-20261111.sdn`.


## Update 2026-11-29 — Lane 2B (`runtime-tooling-docs`) arity fix & live re-audit

**Verdict: OPEN (all 8 call-site-wrong items + 6 torch ABI mismatches now resolved; wipe-casualty sweep remains).**

- **Fixed in this lane:** `src/app/test_daemon/daemon.spl:560` called `gui_adapter_new()` with 0 arguments against `fn gui_adapter_new(mode: text) -> GuiAdapter:` in `src/app/test_daemon/adapters/gui_adapter.spl:96`. Defaulted `mode: text = "headless"` (matching the existing `"" -> "headless"` fallback and sibling 0-arg adapter constructors) and added 2 unit test cases in `test/01_unit/app/test_daemon/test_daemon_gui_routing_spec.spl`.
  - Verified live: `SIMPLE_LIB=src bin/simple test test/01_unit/app/test_daemon/test_daemon_gui_routing_spec.spl --mode=interpreter --no-cache` -> `22 total, 22 passed, 0 failed` (`exit=0`).
- **Verified already resolved upstream:**
  - The remaining 7 call-site-wrong items (`terminal_execute` gained `timeout_ms: i64 = 300000`, `scv_export_git_fast_import` callers pass 4 args, `read_log` has no 1-arg `src/os/userlib/log.spl` caller, `compile_options_hash_compute` gained default args from parameter 8 onward, `generate_csrf_token` stale `test/unit/` copy removed).
  - The 6 torch constructor ABI wrappers in `src/lib/common/torch/dyn_sffi_ops.spl` fail closed with `"unbacked_provider_abi"`, while `src/lib/nogc_sync_mut/torch/sffi.spl` declares `dims: [i64]`.
  - `src/lib/common/wine_vm_adapter.spl` (322 lines) and `src/os/tools/shell/awk/awk_tool.spl` (648 lines) remain restored.
- **Remaining open:** the 533-symbol wipe-casualty sweep across 95 files requiring per-symbol lineage authority decisions.

Shard `doc/08_tracking/bug/db/arity_census_reaudit_declaration_side_defects_2026-08-04.sdn` created (`status = open`, `updated_at = 2026-11-29`).

## Update 2026-11-30 — lane p3-w2 (base `3c31accdba0`): representative dangling symbols re-checked per caller

Checked per calling file (alias imports and facade re-exports included), not
by a tree-wide "defined somewhere" count, which would be fail-open for
module-private `_names`:

| representative row | state at base |
|---|---|
| `_append_bytes` (tls13 / `hybrid.spl`) | resolved: `hybrid.spl:42` imports `x25519_mlkem768_append_bytes as _append_bytes` from `hybrid_support`; the other callers each define a private copy |
| `_resolve_fetch_url`, `_simple_fetch_base_url`, `_simple_fetch_cookie_header`, `_simple_fetch_marker` | defined in `src/lib/nogc_sync_mut/js/engine/interpreter.spl:103-194`, re-exported by the `nogc_async_mut` facade. **Declaration-side gap fixed here:** the `gc_async_mut` facade (`src/lib/gc_async_mut/js/engine/interpreter.spl`) did not re-export the six fetch helpers that its own `interpreter_native.spl:17` imports from it. The seed loader resolved them anyway, so nothing was red on this seed; strict facade resolution would fail. Pinned by a new case in `test/01_unit/lib/common/tree_wipe/tree_wipe_restored_symbols_spec.spl` (4/4 pass on `simple-local-20261127l.exe`). |
| `get_optimization_config`, `optimize_mir` (`driver_pipeline.spl`) | still dangling, 0 definitions; the only caller is the dev harness `src/app/compile/test_dc_leak.spl:72-73`. Not fixed: the harness is stale beyond these two names (it treats the tuple returns of `load_sources_impl` / `parse_all_impl` / `lower_and_check_impl` as `bool`; the live replacement for the two calls is `optimize_mir_level(level)`). Repair or deletion of the harness is an owner call. |
| `expandtabs`, `gsub`, `index_of_any`, `is_title` (`text_advanced.spl`) | resolved: all defined again in `src/lib/common/text_advanced.spl` (957-1446) with spec coverage |
| browser_engine `dom.spl` / `layout.spl` / `text_painter.spl` rows | not re-checked: browser/HTML work is postponed for this lane |

Still OPEN: the remainder of the 533-symbol / 95-file sweep needs the
per-symbol lineage decisions recorded above.

## Update 2026-12-08 — `wine_vm_adapter.spl` caller/declaration audit & spec expansion

- Audited every `pub fn` declaration in `src/lib/common/wine_vm_adapter.spl` against all callers in `src/` and `test/`: zero declaration-side arity mismatches (`wine_vm_commit`, `wine_vm_reserve_fixed`, `wine_vm_protect`, `wine_vm_process_space_new`, `wine_vm_map_executable_image`, `wine_vm_allocate_thread_stack`, `wine_vm_no_host_code_jump_gate`, `wine_vm_production_gate` all match callers).
- Confirmed `src/lib/common/torch/dyn_sffi_ops.spl` is already retired; `be_dom_find_path_to_id` (`dom_accessors.spl:990`) and `browser_render_vector_font_probe_pixels` (`text_painter.spl:47`) are present; `src/app/compile/test_dc_leak.spl:72-73` remains an owner-call stale dev harness.
- Cleaned duplicate header comment in `test/01_unit/lib/common/wine_vm_adapter_spec.spl` and added unit coverage for the remaining 5 public APIs (`wine_vm_process_space_new`, `wine_vm_map_executable_image`, `wine_vm_allocate_thread_stack`, `wine_vm_no_host_code_jump_gate`, `wine_vm_production_gate`).
- Verified (`--mode=interpreter`):
  - `test/01_unit/lib/common/wine_vm_adapter_spec.spl`: `12 total, 12 passed, 0 failed`.
  - `test/01_unit/lib/common/wine_vm_gate_spec.spl`: `6 total, 6 passed, 0 failed`.
  - `test/01_unit/lib/common/tree_wipe/tree_wipe_restored_symbols_spec.spl`: `4 total, 4 passed, 0 failed`.
- Status stays `open` for the remaining per-symbol wipe-casualty lineage sweep.
