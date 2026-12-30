# Carbon Plan & Execution Record: Rename `svllm` → `slang` and Unify into One LLM Server (`release/1.0.0`)

**Date:** 2026-12-27  
**Target branch:** `release/1.0.0` (`ormastes/simple`)  
**Standalone repo:** [`ormastes/slang`](https://github.com/ormastes/slang) (renamed from `ormastes/svllm`, unified in [`slang` #3](https://github.com/ormastes/slang/pull/3))  
**Ecosystem catalog:** [`ormastes/simply`](https://github.com/ormastes/simply) ([`simply` #46](https://github.com/ormastes/simply/pull/46))

---

## 1. Fact-Checked Inventory Before Unification

| Layer | Legacy `svllm` artifact | Canonical `slang` target | Action |
|---|---|---|---|
| Standalone GitHub repo | `ormastes/svllm` (17-line help stub `src/bin/svllm.spl`) | `ormastes/slang` (`src/bin/slang.spl` unified server) | Renamed via GitHub API; upgraded & merged in [`slang` #3](https://github.com/ormastes/slang/pull/3) |
| Ecosystem catalog | `ormastes/simply` (`data/projects.sdn`, `project_groups.sdn`, `project_observations.sdn`, `software_delivery_plan.sdn`, `docs/projects/svllm/`) | `slang` entries + `docs/projects/slang/` | Updated & merged in [`simply` #46](https://github.com/ormastes/simply/pull/46) |
| In-tree example mirror | `examples/07_ml/svllm/` + stub `examples/07_ml/slang/src/bin/slang.spl` | `examples/07_ml/slang/` mirroring `ormastes/slang` | Deleted `examples/07_ml/svllm/`; updated `examples/07_ml/slang/` |
| Server entrypoint | `src/app/slang_server/main.spl` (no `--help`, no `serve` subcommand) | Unified `src/app/slang_server/main.spl` + `examples/07_ml/slang/src/bin/slang.spl` | Added `slang_server_usage()`, `slang_normalize_args()` (strips optional leading `serve`), `--help`/`-h` |
| Packer CLI | `src/app/svllm_pack/` (broken imports to deleted `std.gc_async_mut.svllm.*`) | `src/app/slang_pack/` | Deleted `src/app/svllm_pack/` |
| Engine library | none (`src/lib/gc_async_mut/svllm/` already removed earlier) | `src/lib/{gc_async_mut,gc_sync_mut,nogc_async_mut}/slang/` | Kept canonical `slang` tree |
| Duplicate specs & fixtures | `test/01_unit/app/svllm_pack/`, `test/02_integration/app/svllm_pack_log_modes_spec.spl`, `test/01_unit/lib/gc_async_mut/svllm/`, `test/fixtures/svllm/` | `test/01_unit/app/slang_pack/`, `test/02_integration/app/slang_pack_log_modes_spec.spl`, `test/01_unit/lib/gc_async_mut/slang/`, `test/fixtures/slang/` | Deleted duplicates; cleaned labels in `slang_pack` specs |
| Check scripts | 4 duplicate `scripts/check/check-llm-runtime-svllm-*.shs` | `scripts/check/check-llm-runtime-slang-*.shs` | Deleted duplicates; pruned 4 baseline/opt-out files |
| Design docs | `doc/05_design/ml/svllm/`, `doc/05_design/os/nvfs/svllm_requirements.md` | `doc/05_design/ml/slang/`, `doc/05_design/os/nvfs/slang_requirements.md` | Deleted duplicates; updated live links in NVFS/research/guide/tracking docs |
| Generated specs | stale `doc/06_spec/*svllm*` files | `doc/06_spec/*slang*` | Deleted stale `svllm` manuals; updated `Source:` footers in `slang/{tensor_pack,weight_utils}_spec.md` |
| Feature DB row | `FR-LLM-RUNTIME-0002` in `doc/08_tracking/feature/feature_db.sdn` (7 missing `svllm` paths) | Verified `slang` paths | Updated row `FR-LLM-RUNTIME-0002` |
| CI baselines | `compiler_app_unit_map.txt`, `guard_wiring_optout.txt`, `non_vacuity_baseline.txt`, `shs_host_constructs_baseline.tsv`, `raw_sffi_unsafe_baseline.tsv`, `plain_param_mutation_baseline.txt`, `use_target_resolves_baseline.txt`, `doc_depth_baseline.txt` | Pruned | Removed exact `svllm` entries atomically |

## 2. Preserved Historical & Synthetic Boundaries

- Frozen `doc/08_tracking/bug/bug_db.sdn` and sealed `doc/08_tracking/bug/db/*.sdn` were not modified.
- Historical `doc/09_report/**` evidence files were left intact (including `doc/09_report/2026/06/llm_runtime_svllm_local_readiness_2026-06-29.md`).
- Synthetic `MODULE_MISSING` selftest fixture in `scripts/check/check-use-target-resolves.shs:1148-1155` was left intact.
- Error-code token `torch_or_svllm_placeholder_blocker` in `src/app/llm_runtime/probe.spl:139` was kept stable (single occurrence).

## 3. Live Local `slang` Server Verification (2026-12-27, Linux x86_64)

Synthetic HF `LlamaForCausalLM` fixture (`/tmp/slang_live_smoke/tiny-llama`: 21 F32 tensors, 8,298 bytes, 2 layers, dim 8, vocab 16, BPE `tokenizer.json`; cleaned up after verification):

- **Runtime binary:** `src/compiler_rust/target/release/simple` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE=interpret`).
  - Note: `bin/release/x86_64-unknown-linux-gnu/simple` on this host is Phase-3b (`compile --format=smf`, `native-build` only; no `run`/`test`).
- **`slang_pack` smoke:** packed `model.safetensors` → `data-000.bin` (86,016 bytes) + `manifest.sdn` (2,914 bytes, SHA-256 `4e12e28238c89ee7db1cf1735caf3710dfe2cfa08f2b5401a14b3d4f9c98fe6e`).
- **`--help` smoke:** both `src/app/slang_server/main.spl --help` and `examples/07_ml/slang/src/bin/slang.spl --help` printed unified usage and exited `0`.
- **Note on CUDA auto-probe (without `SLANG_GPU=cpu`):** server started in 2,540 ms, served `GET /health` (`200`), `GET /v1/models` (`200`), and `404 model_not_found`, while inference returned `503 model_not_runnable` with `CUDA: cuModuleLoadData failed rc=201` on this host.
- **CPU backend (`SLANG_GPU=cpu`, `serve --plaintext-development --models=/tmp/slang_live_smoke --model=tiny-llama --host=127.0.0.1 --port=18722`):**
  - Startup: `ready=True`, `startup_ms=1537` ms.
  - `GET /health` → `200` (31 ms): `{"status":"ok"}`
  - `GET /v1/models` → `200` (379 ms): `{"object":"list","data":[{"id":"tiny-llama","object":"model","created":0,"owned_by":"slang","slang_kind":"chat","input_modalities":["text"],"output_modalities":["text"]}]}`
  - `POST /v1/completions` (`prompt:"ab"`, `max_tokens:4`) → `200` (977 ms): `{"id":"cmpl-slang","object":"text_completion","created":0,"model":"tiny-llama","choices":[{"text":"bbbb","index":0,"logprobs":null,"finish_reason":"length"}],"usage":{"prompt_tokens":5,"completion_tokens":4,"total_tokens":9}}`
  - `POST /v1/chat/completions` (`messages:[{"role":"user","content":"ab"}]`, `max_tokens:4`) → `200` (988 ms): `{"id":"chatcmpl-slang","object":"chat.completion","created":0,"model":"tiny-llama","choices":[{"index":0,"message":{"role":"assistant","content":"bbbb"},"finish_reason":"length"}],"usage":{"prompt_tokens":5,"completion_tokens":4,"total_tokens":9}}`
  - `POST /v1/chat/completions` (`stream:true`) → `200` (1,086 ms): SSE `chat.completion.chunk` frames (role `"assistant"`, content `"bbbb"`, finish `"length"`, `data: [DONE]`).
  - `POST /v1/chat/completions` (`model:"does-not-exist"`) → `404` (480 ms): `{"error":{"message":"model 'does-not-exist' was not found under the configured slang model root","type":"invalid_request_error","param":null,"code":"model_not_found"}}`
