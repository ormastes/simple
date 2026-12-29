# Low-Memory 8 GiB `native-build` Worker RSS Reproduction (`compiler_cli_native_build_worker_spab_decode_rss_2026-12-17`, 2026-12-29)

- **Status:** `verification_pending` — **OOM reproduced** under the exact `blk_vpl4_spab_worker_rss` command (`MemoryMax=8G`, `MemorySwapMax=0`). No `pass` receipt added; blocker `blk_vpl4_spab_worker_rss` retained.
- **Environment:** `linux_aarch64` (`spark-f0ce`)
- **Source SHA:** `6308d4dd1fce0e5eaeae3f575f70250297cb4635` (carries `flat_pool_packed_v1.spl` decode fix)
- **Stage-2 Binary:** `/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256=78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`, LLVM backend)

## Exact Command

```sh
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  env SIMPLE_LIB=src \
  SIMPLE_BINARY=/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple \
  SIMPLE_PHASE_RSS=1 SIMPLE_FILE_WORKER_BATCH=64 SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1 \
  /home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple \
  native-build --entry src/app/cli/main.spl --entry-closure \
  --backend=llvm --low-memory --mode dynload \
  --runtime-bundle core-c-bootstrap --threads 2 --timeout 86400 \
  --cache-dir /tmp/rel100-lowmem-cli/cache -o /tmp/rel100-lowmem-cli/simple_cli
```

## Measured Results (`run1_oom_meta.env`, `journalctl --user`)

| Metric | Value | Threshold | Verdict |
|---|---|---|---|
| Window | `2026-12-29T08:15:24Z` .. `2026-12-29T09:09:42Z` (`54m18s`, CPU `54min 59.086s`) | exit `0` | FAIL |
| `BUILD_EXIT` | `-15` (systemd cgroup `oom-kill`) | `0` | FAIL |
| `SAMPLES` (1 Hz `/proc` tree walk) | `3202` | — | — |
| `PEAK_TREE_RSS_KIB` | `7400100` (`7.06 GiB`) | `<= 8 GiB` | near cgroup cap |
| `PEAK_PROC_RSS_KIB` | `6519376` (`6.22 GiB`) | `< 5767168 KiB` (`5.50 GiB`) | **FAIL** (`+752208 KiB` over cap) |
| Last logged phase | `aot:lower_to_mir:module:start idx=1592 compiler.frontend._FlatAstBridge.convert_nodes` | — | — |

Journal verbatim lines (`run-ra389e22ecce343faa473a52ff6b86fd8.scope`):

```text
Dec 29 18:09:41 spark-f0ce systemd[3174828]: run-ra389e22ecce343faa473a52ff6b86fd8.scope: A process of this unit has been killed by the OOM killer.
Dec 29 18:09:42 spark-f0ce systemd[3174828]: run-ra389e22ecce343faa473a52ff6b86fd8.scope: Failed with result 'oom-kill'.
Dec 29 18:09:42 spark-f0ce systemd[3174828]: run-ra389e22ecce343faa473a52ff6b86fd8.scope: Consumed 54min 59.086s CPU time.
```

## Notes

- Run 1 confirms the `.spab` decode fix alone does not keep a single Stage-2 `--low-memory --mode dynload` compiler-CLI worker under `5767168 KiB` or the process tree under `MemoryMax=8G`.
- Last completed module before the kill was `compiler.common.diagnostics.span_intern_v1` (`done=503/2019`), followed by `aot:lower_to_mir:module:start idx=1592 compiler.frontend._FlatAstBridge.convert_nodes`.
- Keep `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17` in `verification_pending` until a subsequent Stage-2 binary passes the `MemoryMax=8G` / `< 5767168 KiB` per-worker gate with exit `0`.
