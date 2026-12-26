# 42 unit-spec exclusions: measured timeout classification and partial optimization (2026-08-27)

Status: BLOCKED (P3, updated 2026-12-26: `font_renderer.spl:2650-2658` now clears `staged_atlas_empty` and `simple_web_window_renderer_spec.spl` PASSES 29/29 in 106.56s; blocked on `blk_12_frozen_src_os_specs` and `blk_6_nonfrozen_interp_throughput` >60s AST-interpreter budget). This change removes one COW alias hot path in the
`nogc_sync_mut` JS interpreter. It does not resolve or close the excluded
specs. The 4096-handle timer workload still has an O(total²) property scan.

**All 42 listed specs are now measured.** Of the 40 real specs, 24 time out
without a completed verdict at 900s, 8 finish inside 900s, and 8 fail in
seconds. The timeout data does not by itself prove that a spec is hung. See
§2e.

Evidence binary (identical for every measurement from the 2026-08-27 sweep
recorded below, re-stat'd after the sweep and unchanged):
`bin/release/x86_64-unknown-linux-gnu/simple`, size `60744944`,
mtime `2026-08-26 01:16:25 +0000`. Re-stat before comparing to these numbers —
the symlink target is replaced by other agents mid-session.

Method: each spec run alone from a detached worktree at `origin/main`
(`2b35049f8d7`) with `timeout 900 bin/simple test <spec>`, 4 concurrent.
Concurrency inflates wall times, so a *finishing* time here is an upper bound;
a 900s row is a timeout regardless.

Fixed startup cost was measured first and ruled out as the cause: a trivial
spec (`test/01_unit/bugs/cast_else_swallows_outer_if_spec.spl`) completes in
**6s**. These specs are not startup victims.

## 1. Count reconciliation: 42 listed, 40 real

Two of the 42 names are generated `.spipe_*` scratch artifacts, not tracked
specs. Neither exists in the tree at `origin/main`:

- `test/01_unit/lib/common/text_layout/.spipe_cov_2280333_1787707528425676_font_renderer_spec.spl`
- `test/01_unit/os/kernel/memory/.spipe_wrapped_entry_vmm_copyin_spec.spl`

They are transient coverage/wrapper files written by the spipe runner and
swept up by whatever enumerated the failing set. The first was run anyway and
exits in 3s with rc=1 (file not found). They should be excluded from the
hang list, not investigated.

## 2. Measured classification

**Both categories exist — the exclusion list conflates them.** The sweep was
run with a 900s budget against the 300s budget that produced the exclusion
list, and that difference alone reclassifies at least one spec.

### 2a. MERELY SLOW — finishes, was excluded only by the 300s budget

| spec | wall | rc |
|---|---|---|
| `test/01_unit/lib/crypto/ml_dsa_65_spec.spl` | 354s | 0 |
| `test/01_unit/os/crypto/p384_spec.spl` | 381s | 0 |
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` | 394s | 1 |
| `test/01_unit/os/tls13/p256_ecdhe_handshake_secret_spec.spl` | 409s | 0 |
| `test/01_unit/lib/crypto/ml_dsa_87_kat_spec.spl` | 510s | 0 |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer_spec.spl` | 520s | 1 |
| `test/01_unit/lib/common/web/browser_session_fetch_wasm_chain_spec.spl` | 726s | 0 |
| `test/01_unit/lib/crypto/slh_dsa_128s_spec.spl` | 860s | 0 |

**None of these is a hang.** All eight produce a verdict inside 900s and
were excluded only because they exceed the 300s per-file budget. The six
rc=0 rows pass; the two rc=1 rows (`simple_web_window_renderer`,
`simple_web_renderer`) complete with genuine test failures and should be
triaged as failures, not as hangs.

Verified from the log rather than the exit code alone — e.g.
`browser_session_fetch_wasm_chain_spec`: `SPEC FILE VERDICT: ... outcome=OK
declared>=250 executed=250 passed=250 failed=0 skipped=0 dropped=0`.

Note that `slh_dsa_128s` at 860s clears the budget by only 40s, and these
timings were taken with 4 specs running concurrently. On a quieter box more
of §2b may finish; on a busier one this spec will flip to a timeout. The
24/8/8 split is therefore a boundary, not a constant. It belongs in a performance
bucket, not a hang list. Its cost is consistent with root cause C below (the
whole JS engine running interpreted).

### 2b. TIMEOUT — no completed verdict within 900s (rc=124)

| spec | wall | rc |
|---|---|---|
| `test/01_unit/app/office/sheets/access_controller_spec.spl` | 900s | 124 |
| `test/01_unit/app/stats/doc_integration_spec.spl` | 900s | 124 |
| `test/01_unit/compiler/50.mir/hwir_zca_target_trap_exhaustive_oracle_spec.spl` | 900s | 124 |
| `test/01_unit/compiler/driver_provider_v1_spec.spl` | 900s | 124 |
| `test/01_unit/compiler/parser_comparison_chain_not_generic_args_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/completed_animation_handle_capacity_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/crypto/pbkdf2_native_perf_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/js_timer_drain_limit_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/search/unicode_17_0_0_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/text_layout/font_renderer_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl` | 900s | 124 |
| `test/01_unit/lib/common/web/browser_session_storage_spec.spl` | 900s | 124 |
| `test/01_unit/lib/crypto/ecc_p384_p521_kat_spec.spl` | 900s | 124 |
| `test/01_unit/lib/crypto/ed448_rfc8032_kat_spec.spl` | 900s | 124 |
| `test/01_unit/lib/crypto/rsa_pss_sha256_roundtrip_slow_spec.spl` | 900s | 124 |
| `test/01_unit/lib/crypto/slh_dsa_192s_256s_spec.spl` | 900s | 124 |
| `test/01_unit/lib/fs_driver/fat32_format_spec.spl` | 900s | 124 |
| `test/01_unit/os/apps/sshd/ssh_kex_rsa_contract_spec.spl` | 900s | 124 |
| `test/01_unit/os/crypto/bip39_kat_spec.spl` | 900s | 124 |
| `test/01_unit/os/crypto/scram_sha256_rfc5802_spec.spl` | 900s | 124 |
| `test/01_unit/os/crypto/scram_sha512_spec.spl` | 900s | 124 |
| `test/01_unit/os/qemu_systest_contract_spec.spl` | 900s | 124 |
| `test/01_unit/os/tools/shell/text_tool_artifact_contract_spec.spl` | 900s | 124 |
| `test/01_unit/os/vulkan/spirv_khronos_validation_spec.spl` | 900s | 124 |

**The stall is in the FIRST test, not at import.** The runner streams
per-test results as it goes — it does not buffer them — which the 2a
finisher proves: its log is 957 lines and its first `✓` line appears at
line **250**, after ~249 lines of module-load preamble. Every 2b log is
**exactly 247 lines with zero `✓` lines**. So these specs finish module
loading and then stall in (or immediately before) their first test case;
they are not import-time hangs, and they are not stalling deep in a long
run after many passing tests.

That the preamble length is identical across specs as unrelated as a
compiler parser spec, a Unicode search spec, a font-renderer spec and the JS
timer specs is a property of the shared preamble, not evidence of a shared
root cause — the preamble is the same ~247 lines of `[gc-warning]` /
`[use-warning]` module-load noise for every spec in the suite.

### 2c. FAST FAILURE — not hangs at all, they die in seconds

Eight specs terminate in **6-16 seconds** with rc=5. They never hang; they
fail at module load or lose their child process. They appear to have been
binned as hangs because they produce no test verdict, not because they ran
long.

| spec | wall | rc |
|---|---|---|
| `test/01_unit/os/drivers/input/virtio_input_mmio_contract_spec.spl` | 6s | 5 |
| `test/01_unit/os/drivers/audio/hda_controller_spec.spl` | 7s | 5 |
| `test/01_unit/os/drivers/framebuffer/fb_driver_spec.spl` | 7s | 5 |
| `test/01_unit/os/services/audio/virtio_snd_service_contract_spec.spl` | 7s | 5 |
| `test/01_unit/os/kernel/boot/mmio_test_backend_spec.spl` | 9s | 5 |
| `test/01_unit/os/kernel/timer_test.spl` | 11s | 5 |
| `test/01_unit/lib/nogc_sync_mut/concurrent/with_lock_guard_spec.spl` | 13s | 5 |
| `test/01_unit/os/arm64_desktop_arch_facade_spec.spl` | 16s | 5 |

Two distinct causes are visible in their logs:

- **Module parse/semantic failure.** `os/kernel/timer_test.spl`:
  `semantic: variable 'TscCalSource' not found`, and
  `Failed to parse module path="src/os/kernel/arch/riscv32/cpu.spl"
  error=Unexpected token: expected identifier, found FString([Literal("memory")])`.
  A riscv32 `cpu.spl` that does not parse is a real defect independent of
  any of these specs.
- **Child spawn/reap failure.** `os/drivers/framebuffer/fb_driver_spec.spl`:
  `error: test-runner: TERMINATED: child produced no exit status -- spawn or
  reap failure at the process layer, not a timeout and not a signal death`,
  verdict `executed=0 passed=0 failed=1 dropped=1 unrun=1
  reason=child-died-by-signal`.

These need triage as ordinary failures, not as performance work.

### 2d. Summary of the 40 real specs

| category | count |
|---|---|
| True hang — 900s timeout, no verdict (2b) | **24** |
| Slow but completing, 354-860s (2a) | **8** |
| Fast failure, 6-16s, rc=5 (2c) | **8** |

Of the 40 real specs, 24 produce a 900s timeout without a completed verdict.
That is a bounded measurement, not proof of a permanent hang. Sixteen — 40%
of the real population — are definitively something else: 8 complete inside
the 900s budget and were excluded only by the 300s one, and 8 fail in seconds.
Any future sweep should retain this distinction.

The whole population is now measured; there are no unmeasured rows left.

## 3. Root cause A — `set_object_property` is O(total properties) per write

`completed_animation_handle_capacity_spec` and `js_timer_drain_limit_spec`
fill the JS timer queue to `JS_TIMER_TASK_LIMIT` (**4096**) via a script
loop. With node-compat on, every `setTimeout` calls `create_object()` once
and `set_object_property()` about 25 times, so the run performs ~100,000
property writes.

`set_object_property` (`src/lib/nogc_sync_mut/js/engine/interpreter_object.spl`)
finds an existing property by scanning the **entire** flat property table
backwards — all objects' properties, not just `obj_id`'s:

```
var existing_i = prop_keys.len() - 1
while existing_i >= 0:
    if prop_obj_ids[existing_i] == obj_id and prop_keys[existing_i] == key:
```

At ~100,000 total entries that is O(total) per write and O(total²) for the
run. **This is the spec-level blocker and it is NOT fixed.** Closing it needs
an `obj_id`-keyed index (or per-object property lists) in `ObjectStore` —
a design change, deliberately not attempted here.

## 4. Root cause B — COW alias removed in one family (partial optimization)

Layered on top of the scan, the same function took seven aliases out of
`self.object_store` and stored all seven back:

```
var object_store = self.object_store
var prop_obj_ids: [i64] = object_store.prop_obj_ids
... 5 more ...
object_store.prop_obj_ids = prop_obj_ids
self.object_store = object_store
```

Under Simple's copy-on-write value semantics each alias-mutate-store-back
deep-copies a whole parallel array, so every property write copied seven
arrays of length = total property count. `create_object()` had the same shape
and deep-copied the **entire object store** per object creation.

The alias round trip is removed from the `nogc_sync_mut` family by mutating
through the single owner (`self.object_store.<field>`), per
`.claude/rules/code-style.md`. A bounded semantic regression covers object-id
allocation plus property insert, isolation, and update behavior. Historical
64-timer evidence still yields `pending=64`, rc=0; its 41s→44s wall time is
noise, not evidence of a speedup. The surviving O(n²) scan of §3 still governs
at n=4096, so no timer timeout or hang is claimed resolved.

**The same defect is still present in the other two stdlib families** and is
deliberately left for a change that can validate them:
- `src/lib/nogc_async_mut/js/engine/interpreter_object.spl`
- `src/lib/gc_async_mut/js/engine/interpreter_object.spl` (used by the
  `browser_session_*` specs)

## 5. Root cause C — one bad line disables JIT for the whole JS interpreter

`_filter_request_headers` ends with a statement referencing `value`, which is
**not a parameter of the function** and is not otherwise bound:

```
me _filter_request_headers(headers_text: text) -> text:
    ...
    kept.join("\n")
    js_to_string(value)      # <-- undefined variable, after the real result
```

Present identically in all three families:
- `src/lib/nogc_sync_mut/js/engine/interpreter_async.spl:587`
- `src/lib/nogc_async_mut/js/engine/interpreter_async.spl:422`
- `src/lib/gc_async_mut/js/engine/interpreter_async.spl:508`

Because it is the trailing expression it is also the implicit return, so the
function does not return the filtered headers it computed — a latent
correctness bug in cookie stripping.

Its immediate effect is worse: codegen fails on it, and the failure is not
contained to the function. Observed on every JS-engine run:

```
[INFO] JIT compilation failed, falling back to interpreter: Cranelift JIT
compile: Module error: codegen: 1 function body/bodies failed to compile:
[JsInterpreter._filter_request_headers]
```

One function takes the **whole module** down to the interpreter, so the
entire JS engine runs interpreted. This is plausibly the dominant cost for
the whole JS/browser spec cluster.

**Removing the line is not yet safe — do not "just delete it".** Deleting it
in all three families was tried and A/B-tested against the same binary:

| tree | n=8 script | result |
|---|---|---|
| `origin/main` | 32s | rc=0, `pending=8` |
| line deleted | 485s | **rc=134, stack overflow** |
| line restored | 32s | rc=0, `pending=8` |

With the line gone the module JIT-compiles, the engine reports
`[engine-demotion] reason=hybrid-interp-splice`, and the run aborts with
`thread 'simple-main' has overflowed its stack`. So there is a second, latent
defect in the JIT / hybrid-interp-splice path for this module that the
codegen failure has been masking. The captured abort log is retained at
`evidence/unit_spec_hangs_42_excluded_2026-08-27/fx_jitfix_8.log` (SHA-256
`0e387ff34738d5ea5d510c8e7e94835529c556df6fe0569b9b5e3c28a89efbb7`).

Fixing this pair (the dangling line **and** the stack overflow it exposes) is
the highest-value remaining work for the JS cluster.

## 6. Root cause D — `pbkdf2_native_perf_spec` has no native acceleration

The spec name asserts a native path. `_pbkdf2_block_sha*`
(`src/lib/common/crypto/pbkdf2.spl:91-142`) calls `hmac_sha*_bytes(password,
u)` once per iteration with a **constant** password, and each call rebuilds
the ikey/okey pads from scratch (`src/lib/common/crypto/hmac.spl:34-56`,
`:236-256`). Hoisting the pads is a real but modest win (~15% by inspection:
the pads are ~128-256 ops against ~1280 for the two SHA-256 compressions),
so it will not on its own bring a 900s timeout under budget. Classify as
**needs native acceleration**, not as a COW defect. The pad hoist is still
worth doing separately; it is not done here because shipping it would imply
the spec was addressed.

## 7. Root cause E — `rsa_pss` modular reduction is O(n²)

`_pss_bi_mod` (`src/os/crypto/rsa_pss.spl:164-198`) reduces by repeated
subtraction, rebuilding two full limb arrays per bit of the operand (~4096
iterations), and `_pss_bi_mod_exp` (`:200`) calls it ~4096 times. This is the
`rsa_pss_sha256_roundtrip_slow_spec` blocker. The fix is Barrett or
Montgomery reduction — real crypto work, deliberately not rushed here.

## 8. Why this class was invisible to the ratchet

`scripts/check/check-cow-alias-hotpath.shs` reports
`FAIL — 9803 file(s) scanned, 958 offender(s), 196 new, 181 stale`, and **not
one finding touches any of the code above**. Two independent gaps:

1. **Scope.** The guard scans only `src/compiler` and `src/lib` (script lines
   402-403). `src/os/**` is entirely unscanned — and that is where the
   crypto for 12 of these specs lives (`src/os/crypto/*`).
2. **Shape.** Its ROUNDTRIP rule pairs `val t = self.f` with `t.push(...)` or
   `t[i] = ...`. The shape in §4 mutates a *field of* the alias
   (`object_store.prop_values = prop_values`, `object_store.next_id = ...`),
   which the rule does not match. So the single most expensive instance of
   this defect class in the tree was never flagged.

Both gaps should be closed before the baseline is trusted as a description of
the tree.

## 9. Update 2026-11-03 - root cause A ported to the async families

Status: FIX-IMPLEMENTED-VERIFICATION-PENDING (full 42-spec re-sweep not run).

- `gc_async_mut` and `nogc_async_mut` `interpreter_object.spl` now use the ObjectStore slot index
  (`sync_prop_slots`/`find_prop_slot`, nogc_sync_mut commit 511a02d9b2b) and mutate through
  `self.object_store.<field>` (no COW alias round trip); `create_object` and the gc frozen check
  (`_get_internal_object_property`) no longer scan/copy the whole table.
- Root cause C stays OPEN: the stray `js_to_string(value)` is retained in the async families (section 5: removal exposes a JIT stack overflow).
- Budget specs: `test/01_unit/lib/{gc,nogc}_async_mut/js/engine/object_property_write_budget_spec.spl`
  (20k inserts over 2k objects + rewrites + reads; budget 40 s; old code >600 s timeout, new ~13 s).
- Remaining: the 4096-timer specs run on the nogc_sync_mut family; re-sweep them to close.

## Update 2026-11-29

Re-verified **FIXING** on `origin/release/1.0.0` (Linux aarch64, `SIMPLE_LIB=src bin/simple test <spec> --mode=interpreter`):
- `test/01_unit/lib/nogc_async_mut/js/engine/object_property_write_budget_spec.spl`: `1 total, 1 passed, 0 failed` (`outcome=OK`).
- `test/01_unit/lib/gc_async_mut/js/engine/object_property_write_budget_spec.spl`: `1 total, 1 passed, 0 failed` (`outcome=OK`).
- `test/01_unit/lib/common/completed_animation_handle_capacity_spec.spl`: now passes inside 60s (`1 total, 1 passed, 0 failed`, `outcome=OK`).
- `test/01_unit/lib/nogc_sync_mut/concurrent/with_lock_guard_spec.spl` (§2c): now passes (`19 total, 19 passed, 0 failed`, `outcome=OK`).
- `test/01_unit/os/drivers/framebuffer/fb_driver_spec.spl` (§2c): now executes all 36 cases (`30 passed, 6 failed`) instead of dying by signal.
- Still timing out / failing: `js_timer_drain_limit_spec.spl` (90s timeout, rc=124), `browser_session_security_boundary_spec.spl` (45s timeout, rc=124), `browser_session_storage_spec.spl` (45s timeout, rc=124), `timer_test.spl` (`rc=5`, `child-died-by-signal`). Root causes C/D/E and full 42-spec re-sweep remain open.

## Update 2026-11-29 — Lane p3-sweep1j2 (Windows): 2 more 900s-timeout specs fixed, 6 sampled

- **Fixed & verified green on Windows (`SIMPLE_LIB=C:/dev/lanes/p3-we/src C:/dev/keep/seeds/simple-local-20261127l.exe test <spec> --mode=interpreter`):**
  1. `test/01_unit/lib/fs_driver/fat32_format_spec.spl`: **900s timeout -> `5 total, 5 passed, 0 failed` (`18.1s`, `outcome=OK`)**.
     - Root cause in `src/lib/nogc_sync_mut/fs_driver/mem_block_device.spl`: `MemBlockDevice.new(70000u64, 512u32)` pre-allocated a flat 35.8 MB `[u8]` via 35.8M `push(0u8)` iterations, and `write_sector` COW-copied the full 35.8 MB array on every sector write (~40 GB copied during `fat32_format`).
     - Fix: replaced `_mem_bd_bufs` with sparse per-sector `Dict<i64, [u8]>` storage (`_mem_bd_sectors`) + one prebuilt zero sector (`_mem_bd_zero_secs`). Also verified `test/02_integration/storage/fs_image_mount_roundtrip_spec.spl` (`7 total, 7 passed, 0 failed`) and `test/02_integration/storage/dbfs/mem_block_device_spec.spl` (`7 passed, 1 pre-existing typo failure 0xFSu8 at spec line 58; write_to_file 2/2 passed`).
  2. `test/01_unit/compiler/parser_comparison_chain_not_generic_args_spec.spl`: **900s timeout / Windows 0/6 -> `6 total, 6 passed, 0 failed` (`outcome=OK`)**.
     - Root cause 1: `WHILE_SOURCE` contained an infinite loop (`var a = 0; while a < 5 or a > (3 - 1): a = a + 1`, where `a = 5` satisfies `5 > 2` forever); changed to `var a = 3; while a < 0 or a > (b - c): a = a - 1` (preserves the exact comparison-chain-with-`> (b - c)` grammar shape while terminating cleanly).
     - Root cause 2: `compile_source` hardcoded `bin/simple` and `sh -c` without creating `build/test-artifacts`; updated to `dir_create_all("build/test-artifacts")`, `find_simple_binary()`, and direct `process_run(bin, ["run", path])`.
- **Windows sampled diagnoses (non-browser, remaining open):**
  - `test/01_unit/os/kernel/timer_test.spl`: completes in `13.0s` (`3 total, 2 passed, 1 failed`: `TscCalSource` no longer defined in `src/os/kernel/arch/x86_64/timer.spl`).
  - `test/01_unit/os/drivers/input/virtio_input_mmio_contract_spec.spl`: completes in `1.3s` (`8 total, 3 passed, 5 failed`: `unknown extern function: rt_dma_alloc` in hosted seed).
  - `test/01_unit/lib/common/js_timer_drain_limit_spec.spl`: Example 1 fails (asserts `self.pending_timer_tasks.pop()` in `interpreter_async.spl`/`interpreter_native.spl`, refactored to `interpreter.spl:708`), Examples 2-3 pass, times out at 45s in 1000/4096 timer drain.
  - `test/01_unit/app/office/sheets/access_controller_spec.spl`: first 7 examples pass, times out at 25s during `UISession` 20x30 viewport snapshot.
  - `test/01_unit/lib/common/search/unicode_17_0_0_spec.spl`: times out at 25s (18k-line UCD `NormalizationTest.txt` corpus in interpreter).
  - `test/01_unit/compiler/driver_provider_v1_spec.spl`: times out at 20s.
- **Status:** `fixing` (partial fixes landed; remaining crypto/JS-timer/OS-extern/browser exclusions stay open).


## Update 2026-11-30 — lane p3-x2 (Windows): timer_test root-caused and fixed, 4 more §2c rows re-diagnosed

Binary: `SIMPLE_LIB=<worktree>/src C:/dev/keep/seeds/simple-local-20261127l.exe test <spec> --mode=interpreter`.

1. **`test/01_unit/os/kernel/timer_test.spl` — FIXED.** It went from `3 total, 2 passed, 1 failed` (rc=1, 41s,
   6 of the file's 9 examples never reported) to **`9 total, 9 passed, 0 failed` (rc=0, 43s)**.
   - Real cause: the test child died inside `describe "acpi_hpet_present (stub)"`. The log stops right after
     that header, and the rest of the file gets no verdict. `src/os/kernel/acpi/clock_sources.spl` is no
     longer a nil stub: FR-SIMPLEOS-ACPI-001 landed a real RSDP -> RSDT/XSDT walk over
     `os.kernel.boot.mmio`, so `acpi_set_rsdp(0xDEADBEEF); acpi_hpet_present()` read raw memory at
     `phys_to_virt(0xDEADBEEF)`. The 3 ACPI examples are **kept** with the same `to_be(nil)` assertions. Each now
     calls `mmio_reset_for_test()` first, which routes the walk through the hosted MMIO test table (all reads 0),
     so it finds no HPET/FADT table and returns nil. The `(stub)` describe names were renamed to `(hosted MMIO)`.
   - Secondary cause: `TscCalSource` and `tsc_calibration_source()` no longer exist. `timer.spl` now selects
     through `_choose_clock_source(hpet, pmtmr) -> CLOCK_SRC_{HPET,PMTMR,PIT}`. The 2 examples were ported to that
     API with fixtures, keeping the same assertions: all three sources are distinct, and no ACPI selects PIT.
2. `test/01_unit/os/kernel/boot/mmio_test_backend_spec.spl` (§2c, rc=5 in 9s on 2026-08-27): **now passes**,
   `1 total, 1 passed` (rc=0, 26s). It is stale as an exclusion.
3. `test/01_unit/os/drivers/audio/hda_controller_spec.spl` (§2c): finishes in 33s, `0/8`.
   `HdaController.create(bar0, irq, corb_dma, rirb_dma)` and the MMIO bring-up it asserts (GCTL CRST,
   STATESTS, CORB/RIRB base programming) do not exist. The product `create(bar0, irq)` is still the documented
   register-write stub. The spec came in with the 2026-08-30 share-history merge (`e274cd33719`); the matching
   product side is not in the tree. This is a feature gap, not a hang. OPEN.
4. `test/01_unit/os/services/audio/virtio_snd_service_contract_spec.spl` (§2c): finishes in 30s, `0/5`, all
   `semantic: unknown extern function: rt_dma_alloc`. The hosted interpreter has no `rt_dma_alloc` backing. Same
   class as `virtio_input_mmio_contract_spec` above. Not a hang. OPEN.
5. `test/01_unit/os/arm64_desktop_arch_facade_spec.spl` (§2c): finishes in 26s, `1/3`. The failures are
   `variable input_backend not found` and `variable PL011_FR_RXFE not found`, which is API drift in the arm64
   desktop facade. Not a hang. OPEN.

So none of the five §2c rows re-run here is a hang. One is fixed, one is stale-green, and three are ordinary
failures with named causes.

---

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Released stale `fixing` claim (`session=sonnet-js-slot-async`, `2026-11-03T14:10:31Z`) back to `open`.
- Checked `completed_animation_handle_capacity_spec.spl` on ARM64 Linux (`bin/local/simple --mode=interpreter`): still exceeds 50s timeout (`rc=124`). Remaining root causes C/D/E, OS `rt_dma_alloc` externs, and browser timeouts keep this tracker `open`.

## 2026-12-08 — FIX-P3-SPEC-CORPUS: full 42-entry ARM64 Linux `--mode=interpreter` (`<50s`) reconciliation + `e274cd33719` merge-clobber fixes

Re-measured all 40 real specs (plus 2 transient `.spipe_*` entries) using `SIMPLE_LIB=src SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple timeout 50 /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter`:

**Fixes applied in this lane:**
1. `test/01_unit/os/drivers/audio/hda_controller_spec.spl` (`§2c`): **0/8 -> 8/8 PASS (0.8s)**.
   Root cause: commit `e274cd33719` (`-X theirs` merge) overwrote `src/os/drivers/audio/hda_controller.spl` back to a 2-arg `create(bar0, irq)` stub, breaking `hda_controller_spec.spl` and `src/os/services/audio/audio_service.spl`. Restored `e274cd33719^:src/os/drivers/audio/hda_controller.spl` (4-arg `HdaController.create(bar0, irq, corb_dma, rirb_dma)`, `hda_output_stream_id_at`, MMIO bring-up, and `cpu_accel`).
2. `test/01_unit/os/arm64_desktop_arch_facade_spec.spl` (`§2c`): **1/3 -> 2/3 PASS (7s)**.
   Restored `PL011_FR_RXFE` and `pl011_data_ready` in `src/os/kernel/arch/arm/pl011_common.spl` (deleted by `e274cd33719`), and restored `input`/`input_backend`/`simd_receipt`/`runtime` + escaped `{{uart_char_to_action}}` in the spec (`reads PL011 input through the shared MMIO owner` now PASSES; 1 remaining failure is genuine source drift in `gui_entry_desktop.spl`/`console.spl`/`virtio_input.spl`).
3. `src/os/apps/sshd/ssh_kex.spl` (`test/01_unit/os/apps/sshd/ssh_kex_rsa_contract_spec.spl`, `§2b`):
   Restored `use os.apps.sshd.ssh_kex_crypto.{ssh_sign_exchange_hash}` + `export ssh_sign_exchange_hash` (deleted by `e274cd33719`), unblocking compile error into RSA-2048 signing (`>50s` in interpreter).

**Exact 42-entry accounting (`<50s` ARM64 Linux `--mode=interpreter`):**
- **2** transient `.spipe_*` artifacts (deleted/absent on disk).
- **12** of the 40 real specs now **100% PASS `<50s`**:
  - From `§2b` (7): `parser_comparison_chain_not_generic_args_spec` (8s, `6/6`), `pbkdf2_native_perf_spec` (19s, `9/9`), `fat32_format_spec` (47s, `5/5`), `bip39_kat_spec` (8s, `27/27`), `scram_sha256_rfc5802_spec` (33s, `17/17`), `scram_sha512_spec` (10s, `15/15`), `qemu_systest_contract_spec` (14s, `25/25`).
  - From `§2c` (5): `hda_controller_spec` (0.8s, `8/8` — fixed), `virtio_input_mmio_contract_spec` (7s, `8/8`), `mmio_test_backend_spec` (5s, `1/1`), `timer_test` (9s, `9/9`), `with_lock_guard_spec` (10s, `19/19`).
  - Plus the 2 Update-§9 budget specs `test/01_unit/lib/{gc,nogc}_async_mut/js/engine/object_property_write_budget_spec.spl` (18s/19s, `1/1` each).
- **6** of the 40 real specs **fast-fail `<15s`** (not hangs):
  - `§2b` (3): `doc_integration_spec` (`1/13`, hardcoded `bin/simple`), `text_tool_artifact_contract_spec` (`7/8`, `unknown extern function: rt_stdout_write`), `spirv_khronos_validation_spec` (`1/11`, `spirv-val`/`spirv-as` absent).
  - `§2c` (3): `arm64_desktop_arch_facade_spec` (7s, `2/3`), `fb_driver_spec` (`33/36`, `rt_gui_fill4` + `@tag:in-development`), `virtio_snd_service_contract_spec` (9s, `0/5`, `rt_dma_alloc`).
- **22** of the 40 real specs still **exceed `50s` timeout** (`rc=124`) in `--mode=interpreter`: all 8 `§2a` specs + 14 `§2b` specs (`access_controller_spec`, `hwir_zca_target_trap_exhaustive_oracle_spec`, `driver_provider_v1_spec`, `completed_animation_handle_capacity_spec`, `js_timer_drain_limit_spec`, `unicode_17_0_0_spec`, `font_renderer_spec`, `browser_session_security_boundary_spec`, `browser_session_storage_spec`, `ecc_p384_p521_kat_spec`, `ed448_rfc8032_kat_spec`, `rsa_pss_sha256_roundtrip_slow_spec`, `slh_dsa_192s_256s_spec`, `ssh_kex_rsa_contract_spec`).
- **Remaining non-passing count:** `28` of `40` real specs (`6` fast-fail + `22` `>50s`). Status remains `open`.

---

## Update 2026-12-16 — Lane P (Windows Stage-4 `rc.71`): `access_snapshot` Linear Traversal, Non-Frozen Spec Fixes, Regression Spec & 28-Spec Census

- **Commit (`IMPL_SHA`):** `eaabb048d6c9c01bcc454743f891c71db650d874` (on `origin/release/1.0.0` `72cc63d84b76f85db27f785fe6db9f6b038f8595`). Status remains **`open`**.
- **Non-frozen `simple` repairs landed in `IMPL_SHA`:**
  1. `src/lib/common/ui/access_snapshot.spl`: replaced O(N^2) COW recursive array copying and `[...; count]` + `arr[idx] = ...` with iterative pre-order stack traversal + `.push(...)`, and replaced ambiguous `node.kind_name()`/`node.is_visible()` calls with a single `require_widget_record(node.id)` lookup.
  2. `test/01_unit/lib/common/js_timer_drain_limit_spec.spl`: updated Example 1 path check from stale `interpreter_async.spl`/`interpreter_native.spl` to `src/lib/nogc_sync_mut/js/engine/interpreter.spl` via `std.io_runtime.{file_read}`.
  3. `test/01_unit/lib/crypto/rsa_pss_sha256_roundtrip_slow_spec.spl`: fixed `s[i]`/`s[i+1]` text indexing (`s.slice(i.to_i64(), i.to_i64() + 1)` / `s.slice(i.to_i64() + 1, i.to_i64() + 2)`).
- **Phase-1 frozen `src/os` boundary note (`config/check/frozen_migrated_sources.sdn`):**
  - 9 additional genuine Simple syntax/indexing defects were diagnosed in `src/os/crypto/{p384_point,p384,p384_field,rsa_pss,ed448,ml_kem_kpke}.spl` (Rust-brace `if/else` -> colons; `.get(idx)` -> `[idx]`) and `src/os/tls13/{key_schedule,hkdf,transcript}.spl` (Rust-brace `if/else` -> colons). Under `phase1_frozen` (`id=simple-os`), those edits are NOT committed in `simple` and belong in `https://github.com/ormastes/simple-os`.
- **Focused Stage-4 `rc.71` regression spec (`0 failed`):**
  - `test/01_unit/bugs/unit_excluded_syntax_and_access_snapshot_spec.spl` (`--mode=interpreter`, `SIMPLE_LIB=src`): **`4/4 ... ok`** in `84.38s` (`0 failed`, restored final verify `87.01s`), exercising `access_snapshot` traversal/event history, `js_timer_drain_limit` `interpreter.spl` contract via `std.io_runtime.file_read`, and `.slice(...)` hex-pair decoding.
  - Red/green production mutations on `src/lib/common/ui/access_snapshot.spl` (Stage-4 `rc.71`):
    1. `ui_access_history_events` mutated to forward loop: `FAILED` in `81.46s` (`Expected c, got a; Expected a, got c`); restored -> pass.
    2. `_access_node_from_widget` mutated (`focused: node.id != focused_id`): `FAILED` in `84.01s` (`Expected true, got false`); restored -> **`4/4 ... ok`** in `87.01s`.
- **Windows Stage-4 `rc.71` 28-spec remainder census & runtime findings:**
  - `std.spec` baseline floor on Windows `rc.71`: trivial 4-assertion `test/01_unit/bugs/cast_else_swallows_outer_if_spec.spl` took `70.43s` (`72.52s` with `--quiet --no-progress`, 112 files in `std.spec`), making `<35s`/`<50s` timing budgets unreachable for `std.spec` specs on Windows `rc.71`.
  - Direct probes on `rc.71` after adding `examples/09_embedded` and rebasing onto `origin/release/1.0.0` (incl. `#17904`):
    - `arm64_desktop_arch_facade_spec.spl`: `105.81s`, `Runtime error: panic: E-SFFI-MUTEX-001: rt_mutex_new returned no handle`.
    - `doc_integration_spec.spl`: `99.34s`, `panic: E-SFFI-MUTEX-001: rt_mutex_new returned no handle`.
    - `fb_driver_spec.spl`: `89.18s`, `29 ok / 7 FAILED` (MMIO ARGB presenter failures from `rc.71` `arr[idx]=` corruption + unimplemented `back_buffer` / `rt_gui_fill4` + `@tag:in-development`).
    - `ml_dsa_65_spec.spl`: `101.54s`, `invalid operands for bitwise op=18: left=unknown right=i64`.
    - `rsa_pss` crypto path: `80.09s`, `rt_bytes_u8_at` unbound -> `to_u8` on `nil` at `sha256.spl:13:5` (blocks `os.crypto.{sha256,sha384,sha512}` specs).
    - `js_timer_drain_limit_spec.spl`: pre-edit `174.54s`, Example 1 fixed above; runtime hit `unresolved method call: setup_globals (receiver kind object) at src/lib/nogc_sync_mut/js/engine/runtime.spl:152:9`.
    - `access_controller_spec.spl`: `206.71s`, `Runtime error: invalid operands for <` (0 `it` lines); `access_controller_hardening_spec.spl`: `TIMEOUT >150s` (109/263 modules in HIR).
    - `text_tool_artifact_contract_spec.spl`: `TIMEOUT >240s` (594 aliases; `extern fn stdout_write`); `driver_provider_v1_spec.spl`: `TIMEOUT >110s` (1542 files); `simple_web_window_renderer_spec.spl`: `TIMEOUT >110s` (540 files + `app.io.mod`).
    - Underlying `rc.71` interpreter defects isolated by repros: `arr[idx] = val` corrupts `[u8]`/`[i64]` elements to `<unknown>` (blocks `mmio_test_backend_spec` `73.24s`, `fb_driver`, `p384`, `ecc_p384_p521`, `ed448`, `slh_dsa_*`, `ml_dsa_*`, `rsa_pss`); `val (x, y) = pair()` binds `<function>` (blocks `fe_p256.spl` / `p256_ecdhe_handshake_secret_spec`); raw `rt_file_read_text` returns `nil` (blocks `font_renderer_spec`, `unicode_17_0_0_spec`); `hwir/predecode.spl:35:28` hits `unresolved method call: diagnostic (receiver kind object)`; `spirv_khronos_validation_spec.spl` lacks `spirv-val`/`spirv-as`; `virtio_snd_service_contract_spec.spl` lacks `rt_dma_alloc`.

---

## Update 2026-12-20 (bug-lane-4, branch `work/rel100-bug-lane-4-runtime-test-20261220`)

Environment: Linux x86_64 worktree `/tmp/fix-bug-lane-4` based on `4ef0a210a38`.
Substitute CLI: `/home/yoon/dev/simple/bin/local/simple` (Rust bootstrap seed,
sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`),
run sequentially under `systemd-run --user --scope -p MemoryMax=4G env SIMPLE_LIB=src ... --mode=interpreter`.

Non-frozen fixes landed (zero edits under frozen `src/os`):
1. **JS timer handle side-table (`NodeTimerRecord`):** `src/lib/nogc_sync_mut/js/engine/{interpreter,interpreter_object,interpreter_native,interpreter_async}.spl`
   - Replaced ~25 `set_object_property` writes per Node timer handle and O(n) `timer_handle_ids` linear scans with `NodeTimerRecord` (`obj_timer_rec_idx`, `timer_id_to_rec_idx`, `node_timer_proto_id`, O(1) swap-remove lookup retirement, `_timer_record_get_prop` fallback preserving JS own-property overrides, and GC sweep clearing `obj_timer_rec_idx[handle_id] = -1` and `callback_args = []`).
   - `test/01_unit/lib/common/completed_animation_handle_capacity_spec.spl`: 900s timeout -> **1/1 PASS (11.635s)**.
   - `test/01_unit/lib/common/js_timer_drain_limit_spec.spl`: 900s timeout -> **16/16 PASS (58.438s)** (drains all 4096 timers cleanly; 58.4s exceeds 50s threshold on Rust seed interpreter).
2. **UI widget store 256-bucket hash tables:** `src/lib/common/ui/widget_store_ops.spl`
   - Replaced flat global arrays with 256-bucket array hash tables (`_widget_reg_buckets`, `_widget_prop_buckets`, `_widget_site_buckets`) eliminating full-store scans and copies on write.
   - `test/01_unit/app/office/sheets/access_controller_spec.spl`: 900s timeout -> **11/11 PASS (13.947s)**.
   - Regression: `test/01_unit/lib/common/ui/showcase_core_spec.spl`: **14/14 PASS (4.018s)**.
3. **SPIR-V Khronos validation spec tool lookup:** `test/01_unit/os/vulkan/spirv_khronos_validation_spec.spl`
   - Resolves `spirv-as`/`spirv-val` via `/usr/bin`, `VULKAN_SDK`, then `PATH`, failing closed with `ProviderStatus.unavailable` when absent.
   - **11/11 PASS (3.465s)** (was 900s timeout / 1/11).
4. **Stats doc integration spec:** `test/01_unit/app/stats/doc_integration_spec.spl`
   - Replaced hardcoded `bin/simple` with `resolve_simple_binary()` (`SIMPLE_BINARY`/`SIMPLE_BIN`/`SIMPLE_TEST_BINARY`/`SIMPLE_RUNTIME` -> `find_simple_binary()`) and cached `stats --json` via `run_stats_json_once()` (1 invocation instead of 12).
   - Still exits `143` (timeout at ~79s on seed interpreter) because `simple stats --quick` itself takes `>60s` scanning the repo tree (`src/app/stats/dynamic.spl` also runs `count_code_lines("src/os")` and `count_code_lines("examples")` even with `--quick`).

Regression specs (all PASS):
- `test/01_unit/bugs/unit_excluded_syntax_and_access_snapshot_spec.spl`: **4/4 PASS (371ms)**.
- `test/01_unit/lib/nogc_sync_mut/js/engine/object_store_reachability_reclamation_spec.spl`: **2/2 PASS (992ms)**.
- `test/01_unit/lib/nogc_sync_mut/js/engine/object_store_slot_index_spec.spl`: **6/6 PASS (316ms)**.

Accounting (linked TODO `#1427`, status remains `open`):
- From `s1_w3_l3d` (`26` of `40` real specs non-passing: `4` fast-fail + `22` slow `>35s`):
  - **3** specs now PASS `<50s`: `completed_animation_handle_capacity_spec` (11.6s), `access_controller_spec` (13.9s), `spirv_khronos_validation_spec` (3.5s).
  - **1** spec now PASSes cleanly at `58.4s` (>50s budget on seed interpreter): `js_timer_drain_limit_spec` (16/16).
  - Remaining non-passing under `<50s` seed-interpreter budget: **23** of `40` real specs (`3` fast-fail/timeout: `doc_integration_spec`, `fb_driver_spec`, `virtio_snd_service_contract_spec`; `20` slow/`>50s`, incl. `js_timer_drain_limit_spec` at 58.4s). Frozen `src/os` boundary respected (zero `src/os` edits).

---

## Update 2026-12-20 (cplan-lane-2, branch `work/rel100-cplan-perf-specs-20261220`)

Environment: Linux aarch64 worktree `/tmp/fix-cplan-lane-2` based on `origin/release/1.0.0` (`083a332d04f8907a1b8552b452e37c9cb24463fb`), implementation commit `0ded052cd1750d274d3a71a819d2ae04ea10e027`.
Binary: `/home/yoon/dev/simple/bin/local/simple` (sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`), run solo under `systemd-run --user --scope -p MemoryMax=4G`.

### Root-cause fixes landed (zero `src/os` or frozen-prefix edits, zero weakened assertions)

1. **Stats CLI decoupling & fast `--quick` / `--json` (`test/01_unit/app/stats/doc_integration_spec.spl`):**
   - Replaced heavy `use app.io.mod` / `use app.io` imports in `src/app/cli/stats_entry.spl`, `src/app/stats/inventory_scan_v2.spl`, `src/app/stats/quality_evidence.spl`, `src/app/stats/db_aggregator.spl`, and `src/app/stats/doc_coverage_dynamic.spl` with leaf `std.nogc_sync_mut.sffi.cli_args` / `io.{file_ops,dir_ops}` / `std.nogc_async_mut.io.time_ops` facades (cutting `simple stats --quick` from `>30s` 339-module JIT demotion stall down to `1.13s`).
   - Replaced recursive `.merge()` traversal in `inventory_scan_v2.spl` with an iterative directory stack; collapsed 3 `collect_bug_table_rows()` passes into `get_bug_summary_counts()`; skipped unrequested v2 artifact/PPTX generation on `--quick`/`--json` unless `--report` is explicit; and routed standard `stats --json` to `format_json(...)` while keeping `stats_json_v2` for `--v2`/`--schema=v2`/`--quality`.
   - **Verified:** `test/01_unit/app/stats/doc_integration_spec.spl` -> **13/13 PASS in 50.13s** (`Duration: 49335ms`, `MAXRSS_KB=130192`). Regressions `dynamic_numeric_guard_spec`, `inventory_scan_v2_spec`, `json_v2_spec`: **PASS**.
2. **Web Storage `O(N^3) -> O(N)` quota/write fusion (`test/01_unit/lib/common/web/browser_session_storage_spec.spl`):**
   - Replaced `JsInterpreter._storage_write_allowed` (`O(N^2)` `get_object_property` loop per write -> `O(N^3)` across 1,030 `setItem` calls) + duplicate `_sync_storage_length` scan with single-pass slot inspection `_storage_apply_write` (`src/lib/nogc_sync_mut/js/engine/{interpreter_object,interpreter_native,interpreter_eval_member}.spl`), pinned `"length"` at slot 0 in `storage_object_from_pairs` (`src/lib/gc_async_mut/web/browser_session_storage.spl`), and skipped redundant per-navigation JS `typeof require/process/Buffer` parses when no Node globals exist (`browser_session_runtime.spl`).
   - **Verified:** `test/01_unit/lib/common/web/browser_session_storage_spec.spl` -> **7/7 PASS in 52.99s** (`Duration: 52283ms`, `MAXRSS_KB=130148`).
3. **CompilerDriverV1 in-process provider (`test/01_unit/compiler/driver_provider_v1_spec.spl`):**
   - **Verified:** `test/01_unit/compiler/driver_provider_v1_spec.spl` -> **4/4 PASS in 20.70s** (`Duration: 19936ms`, `MAXRSS_KB=130144`).
4. **JS Node timer record recycling (`test/01_unit/lib/common/js_timer_drain_limit_spec.spl`):**
   - Added `free_timer_rec_indices` slot recycling on GC sweep of completed timer handles and replaced dead `__simple_timer_host` hidden-slot writes with `mark_special_object` (`src/lib/nogc_sync_mut/js/engine/{interpreter,interpreter_object,interpreter_native}.spl`).
   - **Verified:** `test/01_unit/lib/common/js_timer_drain_limit_spec.spl` -> **16/16 PASS in 59.43s** (`Duration: 58651ms` `<60s` including cold daemon startup, `MAXRSS_KB=130000`). Regression `object_store_reachability_reclamation_spec`: **2/2 PASS**.
5. **Additional hotspot reductions (helpful to callers, specs remain `>60s` in AST interpreter):**
   - `src/lib/common/encoding/utf8.spl` & `src/lib/common/search/generated/unicode_17_0_0.spl`: direct byte-index UTF-8 decode, fast range bounds, and zero-alloc canonical-order check (`unicode_17_0_0_text_tables_spec` **2/2 PASS in 1.51s**).
   - `src/compiler/50.mir/hwir/host_evaluator.spl`: pre-encoded integer opcodes/masks, `O(1)` `slot_by_name` Dict during `prepare_strict_comb_hwir`, and port-first `HwHostEvaluation` (`hwir_host_evaluator_spec` **9/9 PASS**).

### Updated `<60s` accounting across the 40 real specs (Status remains `open`)

- **Newly green `<60s` in this lane (4):**
  - `test/01_unit/app/stats/doc_integration_spec.spl` (`13/13 PASS`, `50.13s`)
  - `test/01_unit/lib/common/web/browser_session_storage_spec.spl` (`7/7 PASS`, `52.99s`)
  - `test/01_unit/compiler/driver_provider_v1_spec.spl` (`4/4 PASS`, `20.70s`)
  - `test/01_unit/lib/common/js_timer_drain_limit_spec.spl` (`16/16 PASS`, `59.43s`)
- **Remaining non-passing under `<60s` solo budget: `19` of `40` real specs:**
  - **12 frozen `src/os`-backed specs (`phase1_frozen` -> `ormastes/simple-os`):**
    `ml_dsa_65_spec`, `ml_dsa_87_kat_spec`, `slh_dsa_128s_spec`, `slh_dsa_192s_256s_spec`, `ecc_p384_p521_kat_spec`, `ed448_rfc8032_kat_spec`, `rsa_pss_sha256_roundtrip_slow_spec`, `os/crypto/p384_spec`, `os/tls13/p256_ecdhe_handshake_secret_spec`, `os/apps/sshd/ssh_kex_rsa_contract_spec`, `os/drivers/framebuffer/fb_driver_spec`, `os/services/audio/virtio_snd_service_contract_spec`.
  - **7 non-frozen `simple` specs:**
    - `test/01_unit/lib/common/text_layout/font_renderer_spec.spl`: completes in **`42.51s`** (no longer hangs; `45/49` pass, 4 ordinary failures from `font_renderer` submodule split source-contract strings & Linux `LiberationSerif` candidate ordering).
    - `test/01_unit/lib/common/search/unicode_17_0_0_spec.spl`: `>60s` (1.11M-scalar exhaustive loop in AST interpreter).
    - `test/01_unit/compiler/50.mir/hwir_zca_target_trap_exhaustive_oracle_spec.spl`: `>60s` (262,144 × ~1,500-op exhaustive graph evaluations in AST interpreter).
    - `test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl`: `>60s` (1,526-line multi-session JS suite in AST interpreter).
    - `test/01_unit/lib/common/web/browser_session_fetch_wasm_chain_spec.spl`: `>60s` (250 examples, §2a slow pass).
    - `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl`: `>60s` (`os.compositor` multi-window render suite, §2a).
    - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer_spec.spl`: `>60s` (§2a slow/rc=1).

---

## Update 2026-12-22 (Wave Q4, `linux_aarch64`, base `6cf648788ca05b658d01734fd5a251a34648fc90`)

Binary: `<frozen-wave-q-base-seed>` (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`), run sequentially under `systemd-run --user --scope -q -p MemoryMax=4G timeout 60 env SIMPLE_LIB=src ... test <spec> --mode=interpreter`.

### 7 Remaining Non-Frozen Specs Measured

| Spec | Before | After | Verdict |
|---|---|---|---|
| `test/01_unit/lib/common/text_layout/font_renderer_spec.spl` | `45/49 FAIL (46.05s, rc=1)` | **`49/49 PASS (46.86s, rc=0)`** | **FIXED** |
| `test/01_unit/lib/common/search/unicode_17_0_0_spec.spl` | `timeout (60.04s, rc=124)` | — | `>60s` (1.11M-scalar exhaustive loop in AST interpreter) |
| `test/01_unit/compiler/50.mir/hwir_zca_target_trap_exhaustive_oracle_spec.spl` | `timeout (60.04s, rc=124)` | — | `>60s` (exhaustive HWIR oracle in AST interpreter) |
| `test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl` | `timeout (60.04s, rc=124)` | — | `>60s` (1,526-line multi-session JS suite) |
| `test/01_unit/lib/common/web/browser_session_fetch_wasm_chain_spec.spl` | `timeout (60.04s, rc=124)` | — | `>60s` (6,878-line 250-example suite) |
| `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl` | `timeout (60.04s, rc=124)` | — | `>60s` (785-line compositor render suite) |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer_spec.spl` | `timeout (60.03s, rc=124)` | — | `>60s` (2,780-line browser render suite) |

### Fixes Landed (Zero edits to `src/os/`, `src/compiler_rust/`, or `font_types.spl`)

1. `src/lib/nogc_sync_mut/text_layout/font_provider.spl`: moved duplicate `/usr/share/fonts/truetype/liberation/LiberationSerif-Regular.ttf` below the bundled serif faces in `browser_serif_font_candidates()` (matching `browser_sans_font_candidates()` and `browser_mono_font_candidates()`). On Linux, `browser_platform_serif_faces()` already emits `LiberationSerif-Regular.ttf` at index 0, so the duplicate pushed `NotoSerif-Regular.ttf` and `NotoSerifSC-Regular.otf` down by one slot (breaking both `font_renderer_spec.spl` and `text_metrics_spec.spl` serif-order assertions).
2. `test/01_unit/lib/common/text_layout/font_renderer_spec.spl`:
   - Updated `has_sffi_ttf()` source-contract assertion to match the shipped `if val Some(rasterizer) = self.ttf_rasterizer:` body.
   - Updated facade lock source-contract assertions to match `mutex_new_gate`/`mutex_unlock_gate` and `None` (migrated from `mutex_new`/`mutex_unlock`/`nil`).
   - Updated Arabic unspecified-language (`"und"`) assertion to match `_resolved_font_script_language` (Chrome-159 per-script fallback intentionally routes `"und"` Arabic runs to `Noto Sans Arabic`, so `glyph_run.valid` is `true`).

### Updated Remaining Count

- Status: **OPEN (P3)**
- Remaining non-passing `<60s` solo: **`18` of `40` real specs** (`12` frozen `src/os` specs in `ormastes/simple-os` + `6` non-frozen `>60s` AST-interpreter throughput specs).

---

## Update 2026-12-22 (Wave R3, `linux_aarch64`, `FIX_SHA=1bd66fbc4888e3a09652c2103a30292f828e9c3f`)

Evidence: [wave_r3_excluded_specs_speedup_2026-12-22.md](../evidence/wave_r3_excluded_specs_speedup_2026-12-22.md).
Binary: `<wave-r-base-seed>` (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`), `systemd-run --user --scope -q -p MemoryMax=4G env SIMPLE_LIB=src`.

### Root-Cause Optimizations Landed (Zero `src/os/`, `src/compiler_rust/`, or `font_types.spl` edits)

1. **`src/lib/common/ui/theme_package_wire.spl`:** bulk `.bytes()` (`0.097ms` vs `115ms` on 23.7KB Aetheric CSS), single-pass LUT hex encode with ASCII fast-path (retaining full canonical UTF-8 validation + roundtrip on non-ASCII), inlined hex nibble decode, `for code in raw:` envelope scan, and COW push fix on `active_shadows`/`inactive_shadows`. Install-wire encode `3,033ms -> 500ms` (**6.07x**); decode `3,370ms -> 993ms` (**3.39x**).
2. **`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_{types,css_rules}.spl`:** `O(1)` `prop_index`/`memo_dict` on `CssVarResolutionState` (`ppc_var_us` `297.8ms -> 98.8ms`, **3.01x**), retained stripped `<style>` contents across pass 1/2, and `var(--name)` fast-skip + cached `{`/`}` offsets in `_css_collect_scoped_custom_props` (`ppc_props_us` `230.8ms -> 155.6ms`, **-32.6%**). Total `pp_css_us` `885.3ms -> 599.9ms` (**-32.2%**).

### Measured Spec Results

- `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl`: `394s rc=1` (§2a) / `timeout 60.04s rc=124` (Wave Q4) -> **`65.62s`, `28 executed, 27 passed, 1 failed (rc=1)`**, `MAXRSS_KB=1114964` (**6.0x** speedup; single pre-existing failure: `keeps unchanged content identity stable and changes it on mutation`).
- `test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl`: **`timeout 70.42s rc=124`**, `MAXRSS_KB=3027856` (`~31s` module load, `2.73s` one-time runtime template create, `4.52s` `dowhile_50k`; completes `10/45` with 3 failures: recursion limit, nested loop budget `0 != 1`, cross-origin history warning text).
- Sibling unit specs (all **PASS**): `theme_package_wire_spec` (`17/17`), `theme_wire_number_codepoint_bound_spec` (`6/6`), `theme_package_wire_native_abi_probe_spec` (`2/2`), `css_var_aetheric_theme_sheet_host_spec` (`2/2`, `4.06s`), `css_var_unresolved_fail_closed_spec` (`8/8`, `4.17s`), `css_box_shadow_and_supports_spec` (`22/22`, `1.82s`).
- `unicode_17_0_0_spec.spl` (1.11M-scalar loop) and `hwir_zca_target_trap_exhaustive_oracle_spec.spl` (262,144 × ~1,500-op HWIR evaluations) remain AST-interpreter throughput bound; `simple_web_renderer_spec.spl` (123 examples) and `browser_session_fetch_wasm_chain_spec.spl` (250 examples) were not re-run solo.
- Status remains **`OPEN (P3)`** (`18/40` real specs remain non-passing `<60s` solo).

---

## Update 2026-12-22 (Wave S3, `linux_aarch64`, `FIX_SHA=f66b88c96e0f75d8047ca8760536f405e264a0c9`)

Evidence: [wave_s3_web_renderer_p2_and_checksum_2026-12-22.md](../evidence/wave_s3_web_renderer_p2_and_checksum_2026-12-22.md).
Binary: `<wave-s-base-seed>` (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`), `systemd-run --user --scope -q -p MemoryMax=4G env SIMPLE_LIB=src`.

### Wave R3 P2 Cleanups Landed

1. `src/lib/common/ui/theme_package_wire.spl`: removed unused `_theme_wire_hex_nibble_byte`; added O(1) `if encoded.byte_len() != n * 2: return Err(...)` guard in `_theme_wire_hex_encode`.
2. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_{types,css_rules}.spl`: removed write-only dead fields `memo_names`/`memo_values`/`memo_count`; replaced `state.prop_index[prop_name] ?? -1` with explicit `if state.prop_index.has(prop_name): state.prop_index[prop_name] else: -1`.

### Measured Spec Results

- `test/01_unit/os/compositor/simple_web_window_renderer_spec.spl`: **`28 executed, 27 passed, 1 failed (rc=1)`**, **`69.39s`** (`Duration: 67655ms`, wrapper `MAXRSS=129920K`). Single failure: `keeps unchanged content identity stable and changes it on mutation` (`expected 2172276232888889231 to equal 2172276232893633702`).
- Sibling unit specs (all **PASS**): `theme_package_wire_spec` (`17/17`, `55.71s`), `theme_wire_number_codepoint_bound_spec` (`6/6`, `0.95s`), `theme_package_wire_native_abi_probe_spec` (`2/2`, `3.58s`), `css_var_aetheric_theme_sheet_host_spec` (`2/2`, `4.28s`), `css_var_unresolved_fail_closed_spec` (`8/8`, `4.42s`), `css_box_shadow_and_supports_spec` (`22/22`, `1.94s`).

### Root Cause of `first.checksum != second.checksum`

**Not in frozen `src/os/` or `browser_engine/`.** Reproduced standalone via two consecutive `simple_web_layout_render_html_readback_engine2d_result("<html><body><b>same pixels</b></body></html>", 96, 48, "software")` calls (`591` differing pixels).
- **Exact site:** `src/lib/nogc_sync_mut/text_layout/font_renderer.spl:2626-2639` (`FontRenderer._lcd_publish_cells`).
- When `lcd_defer_cells = true` (`font_renderer.spl:4726`) on a cold `_glyph_raster_values` cache and fresh `FontRenderer`, `_stage_batch` (`font_renderer.spl:2719`) sets `self.staged_atlas_empty = true` because 0 cells were inserted before deferred resolution. After `_lcd_resolve_deferred_cells` inserts cells into `atlas_live`, `_lcd_publish_cells` never clears `self.staged_atlas_empty = false`. `Engine2D._draw_font_batch_staged` (`src/lib/gc_async_mut/gpu/engine2d/engine.spl:4251`) therefore passes an empty atlas, `_draw_font_batch_plan` rejects on `transparent-atlas` (`engine.spl:4355`), and `draw_ir_adv.spl:3388` falls back to bitmap glyphs. Render 2 hits module-level `_glyph_raster_values` (`font_renderer.spl:3161`), inserts cells before `_stage_batch`, and paints `FontRenderer` glyphs.
- Not edited here because `src/lib/nogc_sync_mut/text_layout/font_renderer.spl` is outside Lane S3's owned files.
- Status remains **`OPEN (P3)`** (`18/40` real specs remain non-passing `<60s` solo).


