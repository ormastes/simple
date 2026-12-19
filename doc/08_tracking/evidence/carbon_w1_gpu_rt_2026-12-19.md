# Carbon Release 1.0.0 — Lane W1-E (`w1-gpu-rt`) Evidence Report (2026-12-19)

## 1. Environment & Tooling Provenance

- **Lane**: `W1-E` (`w1-gpu-rt` — GPU Engine2D, Concurrent Mutex, Font Rasterization & API Registry)
- **Worktree**: `/home/yoon/dev/wt-rel100-carbon/w1-gpu-rt` (base commit `b9d4e0ff052`)
- **Host / Environment ID**: `linux_aarch64_gb10` (NVIDIA GB10 GPU, driver `580.173.02`, CUDA `13.0`, Vulkan ICD `/usr/share/vulkan/icd.d/nvidia_icd.json`)
- **Scratch Directory**: `TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp` (`/dev/shm` unused)
- **Binaries & Exact SHA-256 Digests**:
  - `PURE_SIMPLE_RC74`: `/home/yoon/dev/wt-rel100-goal/rc74-spk/bin/simple-runtime`
    - `artifact_digest`: `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`
    - `stage`: `phase3b`, `execution_mode`: `native`, `backend`: `llvm`
  - `GPU_SEED_SIMPLE`: `/home/yoon/dev/simple/bin/local/simple`
    - `artifact_digest`: `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
    - `stage`: `seed`, `execution_mode`: `interpreter` / `jit` (compiled with Cargo `--features vulkan,cuda`)
  - `TIP_SEED_SIMPLE`: `/home/yoon/dev/wt-rel100-goal/cargo-target/bootstrap/simple`
    - `artifact_digest`: `0cb9ed9fc4352e7dfad98d71c350ffdb7ec021d69284029c5c8938936d1774a2`
    - `stage`: `seed`, `execution_mode`: `interpreter` / `jit` (compiled without Cargo `--features vulkan`)

---

## 2. Target Verification & Outcomes

### 2.1 TODO `#511` — `src/lib/gc_async_mut/gpu/engine2d/engine.spl` (Status: `blocked`)

- **Changes Made**:
  1. `src/lib/gc_async_mut/gpu/engine2d/engine.spl:4243-4298`: Replaced unguarded `val active = self.cuda_backend; if active.is_none(): ... elif ... else: var cuda: RenderBackend = active` with `if val Some(cuda_found) = self.cuda_backend: var cuda: CudaBackend = cuda_found`, resolving `E1003 E-OPTION-UNGUARDED-ASSIGN` at line `4295`.
  2. `src/lib/gc_async_mut/gpu/engine2d/engine.spl:1245-1253, 1311-1317`: Added `heap_release_sole_u32_array(evicted.bitmap.pixels)` when ring-evicting `_e2d_sfnt_run_cache[dst]` past `_E2D_SFNT_RUN_CACHE_CAP` (`256`) and `heap_release_sole_array(g.pixels)` after copying glyph alpha pixels in `_engine2d_sfnt_rasterize_run_uncached`.
- **Verification & Measurements**:
  - `test/05_perf/gui/sfnt_run_cache_hit_memory_spec.spl` (`TIP_SEED_SIMPLE`): **1/1 PASS** (`jit=true`, `cap_bytes_per_hit=0 < 64`).
  - `3840x2160` (`4K`) GB10 GPU retained `Engine2D` steady-state probe (`GPU_SEED_SIMPLE` + `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json`, `jit=true`, 6 steady frames after warmup):
    - `vulkan`: **`cap_kb_per_frame = 2 KB`** (`rss_kb_per_frame = 10,810 KB`)
    - `cuda_vulkan`: `cap_kb_per_frame = 64,802 KB`
  - `test/05_perf/gui/ide_retained_engine_frame_leak_spec.spl`:
    - Compiles cleanly past HIR (`E1003` resolved), `executed=2`, `mismatches=0` on both `software` and GB10 `vulkan`.
    - `0/2 FAIL` on Seed JIT capacity ratchet (`6,888 / 6,899 / 6,050 KB/frame` on `GPU_SEED_SIMPLE`; `12,888 / 6,899 KB/frame` on `TIP_SEED_SIMPLE`, budget `< 64 KB/frame`).
- **Remaining Blockers (Outside Lane Ownership)**:
  1. `IdeGuiFrame` (`src/app/editor/ide_gui_frame.spl`) holds a second RC reference to `got.pixels` alongside `Engine2DReadback`, so `heap_release_sole_u32_array(got.pixels)` decrements `rc` from `2 -> 1` in `rc_explicit_free_admits` (`src/compiler_rust/runtime/src/value/rc_graph.rs:295`) without freeing the `6,000 KB` (`1536x1000x4`) buffer because Seed JIT S5 never releases dead struct temporaries.
  2. Uncached `>256`-run SFNT rasterization allocates ~`44.17 MB` per 24-glyph run inside `src/lib/common/encoding/sfnt_glyf.spl` due to Seed JIT S5 dead struct temporaries.

---

### 2.2 TODO `#801` — GB10 Vulkan `vkCreateDevice` Retry & Interop Verification (Status: `closed` / `completed`)

- **Root Cause of Prior `7/8`**:
  - `TIP_SEED_SIMPLE` (`cargo-target/bootstrap/simple`) was built without Cargo `--features vulkan` in `simple_runtime`, stubbing `rt_vulkan_supports_external_interop` and `rt_vulkan_device_uuid_identity` to `0`. In addition, without `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json`, the Vulkan loader probed Turnip (`freedreno`) on `/dev/dri/renderD128` before NVIDIA GB10.
- **Verification on Live NVIDIA GB10 Vulkan (`GPU_SEED_SIMPLE`, `8fa24ec3...`)**:
  - Command:
    ```bash
    VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json \
      SIMPLE_LIB=/home/yoon/dev/wt-rel100-carbon/w1-gpu-rt/src \
      /home/yoon/dev/simple/bin/local/simple test \
      test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl \
      test/01_unit/lib/gpu/engine2d/vulkan_create_device_retry_spec.spl \
      --mode=interpreter
    ```
  - `test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl`: **4/4 PASS** (`named: ok=true retries=12`)
  - `test/01_unit/lib/gpu/engine2d/vulkan_create_device_retry_spec.spl`: **8/8 PASS** (`explicit probe: ok=true retries=12 reason=viable: device provenance + fill/clip/blit pixel round-trip`)
  - Combined: **12/12 PASS (0 failures)**.

---

### 2.3 TODO `#1334` — 50-Frame CPU Content JIT RSS Probe (Status: `verification_pending`)

- **Verification & Measurements**:
  - `test/01_unit/lib/gc_async_mut/ui/gui_content_software_rss_regression_spec.spl` (`TIP_SEED_SIMPLE`): **1/1 PASS**.
  - With `engine.spl:4295` `E1003` fixed, `test/05_perf/gui/gui_content_oneshot_cpu_frame_rss_spec.spl` compiles and runs end-to-end (`executed=1`, `jit=true`, `full=22/22`):
    - `TIP_SEED_SIMPLE`: `0/1 FAIL` (`per_frame_kb = 33,727`, threshold `< 6,144 KB`)
    - `GPU_SEED_SIMPLE`: `0/1 FAIL` (`per_frame_kb = 33,710`, threshold `< 6,144 KB`)
  - Direct 50-frame probe (`SIMPLE_COMPILE_ON_START=1`):
    - Emits `[engine-demotion] reason=hybrid-interp-splice` across 61 externs (`rt_oneapi_*`, `rt_opengl_*`, `rt_webgpu_*`, `rt_intel_*`, `rt_font_*`, `rt_fb_*`).
    - `spare_eng=true`, `spare_font=true`, `per_frame_rss_kb = 33,579 KB`, `per_frame_cap_kb = 33,148 KB`.
- **Disposition**: Kept `verification_pending` until those externs are bridged on the JIT lane without `hybrid-interp-splice` demotion and Seed JIT S5 temporary struct array retention is resolved.

---

### 2.4 TODO `#1351` & Bug `native_aot_mutex_optional_scalar_payload_2026-12-13` (Status: `closed` / `completed`)

- **Root Cause & Implementation (`src/lib/nogc_sync_mut/concurrent/mutex.spl`)**:
  - Native AOT LLVM lowers `i64?` as a flat unboxed word where `RT_VALUE_NIL = 3` represents `None` and all other non-registered scalar integers pass directly through `rt_is_none` / `rt_unwrap_or_self`. Meanwhile, `rt_mutex_lock` returns the protected `RuntimeValue` word still int-tagged (`payload << 3`).
  - Implemented `_mutex_lock_gate_raw(handle: i64) -> i64?` (called by `mutex_lock_gate` and `mutex_lock_gate_handle`):
    - When `word.is_none()` (`word == 3`), returns `word` directly (avoiding `return nil` -> `rt_enum_new(1, 1, 3)`).
    - When `rt_is_interpreter_runtime() or rt_is_jit_runtime()`, returns `word` directly.
    - On Native AOT, decodes `val raw = rt_value_as_int(word)` via `extern fn rt_value_as_int(value: i64?) -> i64?` without calling `rt_enum_new`; for the `raw == 3` (`RT_VALUE_NIL` bit-pattern collision) edge case, returns a lazy immortal singleton `_mutex_gate_three_box()`.
- **Verification**:
  - Disassembly of compiled `native_mutex_gate_v2` confirmed zero `rt_enum_new` calls along the non-`3` lock/unlock hot path.
  - Native AOT build & execution (`PURE_SIMPLE_RC74`, `ffd2e436...`, `--backend=llvm`):
    ```bash
    SIMPLE_LIB=/home/yoon/dev/wt-rel100-carbon/w1-gpu-rt/src \
      /home/yoon/dev/wt-rel100-goal/rc74-spk/bin/simple-runtime native-build \
      --backend=llvm \
      --source src/lib \
      --source test/fixtures/compiler/native_mutex_integer_gate \
      --entry-closure \
      --entry test/fixtures/compiler/native_mutex_integer_gate/main.spl \
      -o "$TMPDIR/native_mutex_gate_v2"
    "$TMPDIR/native_mutex_gate_v2"   # RUN_RC=0
    ```
  - Verified payloads `0`, `17`, `-7`, `3` (`RT_VALUE_NIL` collision), absent invalid handle `0`, and **64 lock/unlock pairs across distinct signed payloads (`-32..31`)** with `rt_heap_alloc_count()` delta `== 0` and `rt_heap_registry_count()` delta `== 0`.
  - `test/03_system/compiler/native_mutex_integer_gate_spec.spl`: **1/1 PASS** (`reproducer_spec`).
  - `test/01_unit/lib/concurrent/mutex_lock_gate_payload_spec.spl`: **5/5 PASS** (`prevention_spec`).

---

### 2.5 TODO `#1421` & Bug `text_layout_noto_sans_sc_variable_blank_raster_2026_11_05` (Status: `closed` / `completed`)

- **Implementation (`src/runtime/runtime_font.c`)**:
  - Implemented self-contained, bounds-checked OpenType TrueType variable-font instancing (`fvar` + `avar` + `gvar`, `font_var_*` static helpers, zero new `rt_*` ABI symbols):
    - Axis normalization from user coordinates (e.g. `wght=100..900`) to `F2DOT14` `[-1.0, 1.0]` plus `avar` piecewise-linear segment remapping.
    - Tuple variation header decoding (shared and private packed point numbers, embedded peak tuples, intermediate start/end tuples, multi-axis scalar product, packed signed `X`/`Y` deltas).
    - OpenType IUP (`Interpolate Untouched Points`) per contour across touched reference points, composite glyph component offset deltas (with recursive sub-glyph resolution capped at depth `16`), and 4 phantom-point horizontal metric deltas (`advanceWidth` and `leftSideBearing`).
    - Axis fragment parsing in `rt_font_load` supporting `<path>;axes=wght=700`, `<path>#wght=700`, `<path>@wght=700`, and `<path>#<ttc_index>`.
- **Verification**:
  - Strict C compilation check:
    - `clang -Wall -Wextra -Wno-unused-function -Werror -Isrc/runtime -c src/runtime/runtime_font.c`: **0 warnings, rc=0**.
    - `gcc -Wall -Wextra -Wno-unused-function -Werror -Isrc/runtime -c src/runtime/runtime_font.c`: **0 warnings, rc=0**.
    - Note on `sh scripts/check/check-c-runtime-compiles-push.shs`: `src/runtime/runtime_font.c` compiled cleanly (`481 compiled clean`), while unrelated pre-existing `src/runtime/test/rt_transient_scope_compact_selfcheck.c` (outside lane ownership) failed on undeclared `F_ADD_SEALS`.
  - Direct C & Native AOT multi-weight ink measurements on `NotoSansSC[wght].ttf` (`32px`, `wght = 100 / 400 / 700 / 900`):
    - `'A'` (`U+0041`): ink sum `7,526 -> 17,714 -> 27,624 -> 32,879`, advance `12 -> 14`
    - `'中'` (`U+4E2D`): ink sum `11,896 -> 28,759 -> 43,969 -> 51,599`
    - `'文'` (`U+6587`): ink sum `11,812 -> 28,267 -> 43,520 -> 51,485`
  - Native AOT build & execution (`PURE_SIMPLE_RC74`, `ffd2e436...`, `--backend=llvm`, compiling edited `src/runtime/runtime_font.c` live into `$TMPDIR/noto_multiweight_gate`): **`NOTO_NATIVE_RC=0`**.
  - SSpec suite results (**25/25 PASS** across 6 specs):
    - `test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_variable_multiweight_native_spec.spl`: **1/1 PASS** (`prevention_spec`)
    - `test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_atlas_ink_spec.spl`: **2/2 PASS** (`reproducer_spec`)
    - `test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_variable_raster_ink_spec.spl`: **1/1 PASS**
    - `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_text_advances_clip_parity_spec.spl`: **7/7 PASS** (GB10 Vulkan)
    - `test/02_integration/gpu/engine2d_vulkan_gray_preblend_parity_spec.spl`: **7/7 PASS** (GB10 Vulkan)
    - `test/02_integration/gpu/engine2d_cuda_gray_preblend_parity_spec.spl`: **7/7 PASS** (GB10 CUDA 13.0)

---

### 2.6 TODO `#1549` — `check-rt-api-groups.shs` & `config/api/api_registry.sdn` Audit (Status: `blocked`)

- **Findings**:
  - `sh scripts/check/gen-api-registry.shs --out $TMPDIR/test_api_registry.sdn` succeeds (`rc=0`, `5,328` symbols) and eliminates all `6` dead `rt_exception_*` rows (`0` matches remaining vs `6` in committed `config/api/api_registry.sdn`).
  - However, `sh scripts/check/check-rt-api-groups.shs` fails (`rc=1`) both before and after running `gen-api-registry.shs`:
    - Committed `config/api/api_registry.sdn`: `1248 unregistered symbol(s), 2 ungrouped symbol(s), 32 group(s) over budget`.
    - Freshly regenerated `api_registry.sdn`: `8 unregistered symbol(s) (rt__shared_*), 107 ungrouped symbol(s) in 'misc', 61 group(s) over frozen call-site budget, 39 stale baseline entries`.
  - Because `scripts/check/check-push-must-pass.shs` enforces `check-rt-api-groups.shs` whenever `config/api/api_registry.sdn` is modified, `config/api/api_registry.sdn` was left untouched rather than arbitrarily inflating unrelated repo-wide call-site budgets.
  - Unwind cleanup verification remains green on this worktree:
    - `sh scripts/check/check-hir-expr-kind-exhaustive.shs`: **27/27 PASS**
    - 5 MIR/backend unwind specs (`mir_to_llvm_no_exceptions_spec` `3/3`, `recoverable_unwind_typed_dest_source_spec` `3/3`, `mir_verify_no_exceptions_spec` `1/1`, `call_graph_linear_unwind_spec` `2/2`, `call_terminator_unwind_destinations_spec` `4/4`): **13/13 PASS**.

---

## 3. Guard & Semantic Checks

- `sh scripts/audit/direct-env-runtime-guard.shs --working`: **PASS**
- `sh scripts/audit/direct-env-runtime-guard.shs --staged`: **PASS**
- `find doc/06_spec -name '*_spec.spl' | wc -l`: **`0`**
