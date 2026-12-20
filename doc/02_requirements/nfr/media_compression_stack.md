# Non-Functional Requirements — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Architecture: `doc/04_architecture/media_compression_stack.md`

> **Evidence Honesty Policy:** Design targets below are clearly separated from measured verification status. No benchmark throughput or RSS figures are fabricated in this document; measured numbers may only be recorded after running real corpus workloads through `src/lib/common/media/bench.spl`.

## NFR Summary Table

| NFR ID | Category | Target | Verification Mechanism | Current Status |
|---|---|---|---|---|
| `NFR-MEDIA-001` | Portability / Purity | Zero `extern fn rt_*`, zero C/FFI, zero GC, zero mandatory GPU driver dependency across `src/lib/common/{media,compress,image,audio,video}/**` | Static grep audit (`extern fn`, `rt_`) + `bin/local/simple check` | Verified on Wave 1 & Wave 2 Lane D |
| `NFR-MEDIA-002` | Security / Bounds | Every decoder validates header bounds, dimension multiplication overflow, and `ResourceBudget` before allocating output buffers | Adversarial/bounds unit specs (`check_dimensions`, truncated streams, `max_output_bytes`) | Verified on Wave 1 codecs |
| `NFR-MEDIA-003` | Maintainability | Every `.spl` module `<= 800` lines (SPipe hard ceiling); new Wave 2 modules target `<= 700` lines | Line-count check (`wc -l`) in verify gate | Wave 2 Lane D compliant (`bench.spl` <= 700 lines); Wave 1 `flac.spl` (913 lines) tracked for split |
| `NFR-MEDIA-004` | Performance Parity | Design targets vs C/native baselines under `PERF-001`: Parity `>= 0.95x`, Target `>= 1.10x`, Stretch `>= 1.20x` at matched dataset/exactness/PSNR/ratio | `evaluate_parity` + `compute_pareto_frontier` + SDN corpus harness (`bench.spl`) | Design target defined & evaluator verified; full native corpus benchmark runs pending |
| `NFR-MEDIA-005` | Data Format Policy | SDN by default for all manifests, policies, and benchmark reports; JSON only as explicit opt-in export | Inspect `config/media/format_policy.sdn` and `format_bench_report_sdn` output | Verified |
| `NFR-MEDIA-006` | Real-Time Audio | Real-time audio callbacks pinned strictly to CPU (`realtime_audio = true` never dispatches GPU); zero heap allocation per sample in `BiquadFilter` | Unit & system specs (`GPU-001`, `SND-002`) + code inspection | Verified |
| `NFR-MEDIA-007` | Build DAG Hygiene | `simple_common` pack has zero upward deps; runtime families (`nogc_sync_mut`, `gc_sync_mut`, `gc_async_mut`) remain thin adapters over `nogc_async_mut` | Carbon pack check (`config/build/carbon_lib_packs.sdn`) + adapter line-count check | Verified (adapters 24-27 lines each) |

## Detailed NFR Specifications

### `NFR-MEDIA-001`: Pure-Simple Zero-FFI Closure
- All codecs, DSP kernels, pixel converters, dispatchers, policy checkers, and benchmark evaluators under `src/lib/common/{media,compress,image,audio,video}` must compile and run in interpreter, native, embedded, and freestanding builds without C libraries, `libm`, assembly stubs, GC runtime hooks, or GPU driver bindings.
- Transcendental math in `src/lib/common/media/dsp.spl` uses pure-Simple range-reduced IEEE-754 polynomial approximations (`dsp_sin`, `dsp_cos`, `dsp_sqrt`) rather than `extern fn sin/cos/sqrt`.

### `NFR-MEDIA-002`: Upfront Trust-Boundary Budgets
- Default `ResourceBudget.default_budget()` caps input at 256 MiB, output at 512 MiB, pixels at 64 MP (`8192 x 8192`), frames at 65,536, and scratch at 128 MiB.
- `ResourceBudget.strict_embedded()` caps input at 4 MiB, output at 8 MiB, pixels at 1080p (`2,073,600`), frames at 1,200, and scratch at 2 MiB.
- Dimension checks must use division-based overflow guards (`width > max_pixels / height`) before computing `width * height`.

### `NFR-MEDIA-003`: File Size & Modularity Ceiling
- Strict SPipe rule: `<= 800` lines per `.spl` file (target `<= 700` lines for all new Wave 2 modules).
- Known Wave 1 tech debt: `src/lib/common/audio/flac.spl` is currently 913 lines and is scheduled for modular decomposition (stream framing vs LPC/Rice predictor vs CRC/metadata) without changing its public API.

### `NFR-MEDIA-004`: Honest Performance Parity & Pareto Discipline (`PERF-001`)
- **Design Targets (not yet measured on full native corpus):**
  - Minimum parity bar: `>= 0.95x` of reference baseline throughput (`ParityVerdict.ParityMet`).
  - Release target bar: `>= 1.10x` of reference baseline throughput (`ParityVerdict.Pass`).
  - Stretch target bar: `>= 1.20x` of reference baseline throughput (`ParityVerdict.StretchMet`).
- **Anti-Gaming Guardrails (enforced in code by `evaluate_parity`):**
  - Speedups are invalid (`ParityVerdict.InvalidComparison`) if `dataset_id` or `input_bytes` differ, if lossless `exact_match` is false, if lossy PSNR drops by more than `0.25 dB`, or if compression ratio drops below `0.95x` of baseline.
  - Both encode AND decode must meet the threshold (`min(enc_speedup, dec_speedup)`).

### `NFR-MEDIA-005`: SDN Default Serialization
- Format policy (`config/media/format_policy.sdn`) and benchmark reports (`format_bench_report_sdn`) emit canonical SDN tables with explicit `schema:` headers.
- Floating-point fields in SDN reports are formatted deterministically in pure Simple (`_format_f64_2dp`) so outputs match across interpreter and compiled native targets.

### `NFR-MEDIA-006`: Real-Time Audio Safety & Latency Predictability
- `select_execution_profile` unconditionally pins `realtime_audio: true` workloads to CPU (`Simd` or `Scalar`) and rejects forced `ExecutionProfile.GpuCompute` with `CodecError.UnsupportedProfile` to prevent GPU launch/sync jitter.
- `BiquadFilter` maintains fixed scalar state registers (`z1`, `z2`) with zero per-sample heap allocation.

### `NFR-MEDIA-007`: Carbon Pack Isolation & Adapter Thinness
- Canonical runtime-family facade lives at `src/lib/nogc_async_mut/media/mod.spl`.
- `nogc_sync_mut/media/mod.spl`, `gc_sync_mut/media/mod.spl`, and `gc_async_mut/media/mod.spl` must remain thin re-export adapters (`<= 40` lines) with zero duplicated codec logic.
