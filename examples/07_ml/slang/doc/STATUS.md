# slang — Phase Status

Renamed from `ormastes/svllm` and unified with `slang` into one LLM server (2026-12-27).

| Phase | Status | Notes |
|---|---|---|
| A1 Model-loader baseline | landed | `src/lib/gc_async_mut/slang/model_executor/model_loader/` in `ormastes/simple` |
| A2 Packer CLI (`safetensors` -> `tensor_pack`) | landed | unified in `src/app/slang_pack/` in `ormastes/simple` (`svllm_pack` merged/removed) |
| A3 Streaming loader + NVFS client | landed (local fs) | `streamer.spl`, `streaming_readiness.spl`, `transport.spl`, `nvfs_client/std_fs.spl`; native NVFS streaming tracked in `FR-LLM-RUNTIME-0002` |
| A4 KV cache & prefix caching | landed (snapshot + opt-in tree) | serial exact-prefix snapshot cache (default) + opt-in radix tree cache (modes 3/4); physical paged-KV seam requires `llama-slang-paged.h` |
| A5 Resident engine + runner dispatch | landed (serial owner) | `llm_engine.spl`, `runner_dispatch.spl`, `pure_lane.spl` (ggml GGUF + pure-Simple Llama safetensors); continuous batching pending |
| A6 OpenAI-compatible HTTP API | landed | unified entrypoint in `src/bin/slang.spl` and `src/app/slang_server/main.spl` (`/health`, `/v1/models`, `/v1/completions`, `/v1/chat/completions`, SSE streaming, multimodal routes) |
| A7 Sleep/wake residency | pending | |
| A8 LoRA adapter hot-load | pending | |

## Canonical Locations in `ormastes/simple`

- Library: `src/lib/{gc_async_mut,gc_sync_mut,nogc_async_mut}/slang/`
- Server: `src/app/slang_server/main.spl` (mirrored here as `src/bin/slang.spl`)
- Packer CLI: `src/app/slang_pack/`
- Master plan: `doc/05_design/ml/slang/slang_master_plan.md`
- Filesystem requirements: `doc/05_design/os/nvfs/slang_requirements.md`
- Operational guide: `doc/00_llm_process/feature_expert/slang_local_inference/skill.md`
