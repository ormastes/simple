# Agent Tasks & Parallel Execution Plan — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Merge Owner: Coordinator Agent | Final Reviewer: Highest-Capability Review + SPipe `/verify` Gate

## 1. Completed Baseline — Wave 1 (Merged in PR #14922)

Wave 1 established the core pure-Simple foundation across `simple_common` and runtime-family facades:
- **Core, Policy & Dispatch:** `src/lib/common/media/core.spl`, `config/media/format_policy.sdn`, `doc/04_architecture/media_compression_stack.md`
- **Pixel & DSP:** `src/lib/common/media/{pixel,dsp,__init__}.spl`
- **Structured/Numeric/Entropy/Parallel Compression:** `src/lib/common/compress/{fastlanes,bitshuffle,rans,ndzip,gdeflate}.spl`
- **Image, Audio & Video Codecs:** `src/lib/common/image/{qoi,bmp,pnm,image_decode}.spl`, `src/lib/common/audio/{aiff,flac}.spl`, `src/lib/common/video/{y4m,__init__}.spl`
- **Canonical Facade & Thin Adapters:** `src/lib/nogc_async_mut/media/mod.spl`, `src/lib/{nogc_sync_mut,gc_sync_mut,gc_async_mut}/media/mod.spl`
- **Wave 1 Specs:** `structured_entropy_codecs_spec.spl`, `qoi_bmp_pnm_spec.spl`, `aiff_flac_dsp_spec.spl`, `y4m_pixel_spec.spl`, `compression_media_stack_spec.spl`

## 2. Wave 2 Parallel Execution Lanes

Wave 2 runs four strictly file-disjoint lanes in parallel so no two lanes edit the same file:

| Lane | Scope & Deliverables | Owned File Scope (Disjoint) | Sidecar / Model Tier |
|---|---|---|---|
| **Lane A** | Compression codec depth & SIMD/parallel hardening (LZ4-HC / ZFP / structured codec & SIMD parity expansion) | Compression codec additions & unit specs under `src/lib/common/compress/**` and `test/01_unit/lib/common/compress/**` | Parallel subagent (normal/high review) |
| **Lane B** | Image & audio codec expansion (LOCO-I / JPEG-LS, APNG/Ogg framing, bounded decoder hardening, FLAC modularization) | Image/audio codec additions & unit specs under `src/lib/common/{image,audio}/**` and `test/01_unit/lib/common/{image,audio}/**` | Parallel subagent (normal/high review) |
| **Lane C** | Video pipeline, facade wiring & GPU/runtime dispatch verification | Video & facade wiring under `src/lib/common/video/**`, `src/lib/nogc_async_mut/media/**`, and `test/03_system/lib/media/**` | Parallel subagent (normal/high review) |
| **Lane D** | `PERF-001` benchmark/Pareto evaluator, unit spec, and complete SPipe prerequisite documentation suite | 9 exact files listed in Section 3 below | Parallel subagent (completed & verified) |

## 3. Lane D Exact File Ownership

1. `src/lib/common/media/bench.spl` — Pure-Simple `BenchSample`, `ParityVerdict`, ratio/MBps math, `evaluate_parity`, `compute_pareto_frontier`, `format_bench_report_sdn`
2. `test/01_unit/lib/common/media/bench_pareto_spec.spl` — Unit spec verifying all `PERF-001` invariants
3. `doc/01_research/local/media_compression_stack.md` — Local codebase inventory & Carbon packs DAG
4. `doc/01_research/domain/media_compression_stack.md` — Normative standards & research paper survey
5. `doc/02_requirements/feature/media_compression_stack.md` — `REQ-MEDIA-001`..`REQ-MEDIA-014`
6. `doc/02_requirements/nfr/media_compression_stack.md` — NFR targets vs measured verification status
7. `doc/03_plan/sys_test/media_compression_stack.md` — SPipe system test traceability plan
8. `doc/03_plan/agent_tasks/media_compression_stack.md` — This parallel lane & merge ownership plan
9. `doc/05_design/media_compression_stack.md` — Detailed module, wire-format, algorithm, and policy design

## 4. Merge Ownership & Final Review Protocol

- **Merge Owner:** Coordinator agent collects verified reports from Lanes A, B, C, and D, integrates exports into `src/lib/common/media/__init__.spl` / `src/lib/nogc_async_mut/media/mod.spl` where required, and runs cross-lane tests.
- **Pre-Merge Gates:**
  1. Every Wave 2 `.spl` file is `<= 700` lines and contains zero `extern fn rt_*`, zero C/FFI, zero `== nil`/`!= nil` on `Option`, and zero `pass_todo`/stubs.
  2. All Wave 1 + Wave 2 unit specs and `test/03_system/lib/media/compression_media_stack_spec.spl` pass cleanly on `bin/local/simple test`.
  3. `sh scripts/audit/direct-env-runtime-guard.shs --working` passes with zero violations and `find doc/06_spec -name '*_spec.spl' | wc -l` equals `0`.
- **Final Reviewer:** Highest-capability model reviews the combined PR diff (`gh pr diff <n>`) for zero P0/P1 defects, verifies SPipe documentation freshness and honesty (no fabricated benchmark numbers), and lands the PR into `main` via the standard `work/*` PR flow.
