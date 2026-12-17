# slang TTS: ISTFT and vocoder f32 decode are ~18x slower inside the live spec than under `run`

Status: open perf defect, recorded per CLAUDE.md (meaningful perf regression found
during verification). Cause not isolated. The 2026-12-11 pure-Simple reproduction
is blocked before decode execution; see below.

## Evidence (Windows, release seed `C:/dev/seeds/simple-release.exe`, CPU mtmd shim)

`test/03_system/lib/slang/feature/slang_tts_live_spec.spl`, per-stage timings from
`tts_runner.tts_last_timings()` (logs under `C:/dev/slang-logs/l5/`):

| run | frames (codes) | vocoder_ms | istft_wav_ms | per frame |
|---|---|---|---|---|
| run1 (2048-token cap) | 1000 | 172979 | 745501 | ~745 ms |
| run2 top-k | 159 | 38026 | 123086 | ~774 ms |
| run3 greedy | 153 | 29494 | 116978 | ~765 ms |

The same `istft.embd_to_audio` under `simple-release.exe run build/probe/istft_perf.spl`
(synthetic rows, same 1282-wide geometry):

| frames | ms | per frame |
|---|---|---|
| 20 | 503 | 25 ms |
| 100 | 3774 | 38 ms |
| 200 | 8393 | 42 ms |
| 400 | 17877 | 45 ms |
| 1000 | 50463 | 50 ms |

16-bit wav encode + base64 of 50880 samples under `run`: 4 ms + 1 ms, so the
`istft_wav_ms` span is the ISTFT. Ruled out: indexed writes into large arrays
(1000 writes into a 320k array: 0 ms), array reads (100k reads: 6-26 ms), and the
in-place 0.25 s zeroing (replaced by a one-pass build; run2 per-frame time
unchanged). A 1.2M-element live ballast slows the `run` probe by only 1.5x.

`vocoder_ms` includes `backend.f32_le_to_floats` over n_codes x 1282 floats
(~200k for run2), decoded per element in interpreted code (design doc
`slang_pluggable_modalities.md` gap G9).

## 2026-12-11 subsystem-5 reproduction attempt (blocked before decode)

Owner lane: `work/subsystem5-tts-istft-perf-20261211`, clean worktree
`C:/dev/simple-subsystem5-tts-20261211`. Requested source baseline:
`cf41d5b72472b1a2e698b95a3adaa146b6d1dc05`; actual starting HEAD:
`8501e702dd314cb95582b2209f31f9ff5ce82ee7`. Host and artifact target are
Windows x86_64; the available pure-Simple producers are from the GNU Phase-2
lane. The dedicated worktree has no `bin/release` and no admitted full
pure-Simple CLI. No Rust-seed fallback was used.

The historical `build/probe/istft_perf.spl` and `C:/dev/slang-logs/l5/` are no
longer present, so their exact row formula cannot be recovered. Untracked
replacement diagnostics `build/probe/istft_perf.spl` and
`build/probe/istft_perf_spec.spl` use identical rows in run/spec: 20 frames,
1282 values per frame, `n_fft=1280`, `hop=320`, and
`0.1*sin(0.01*x)+0.05*cos(0.02*x)` where `x=flat_index%997`. They time only
`embd_to_audio`, excluding row construction and checksum. Separate untracked
`build/probe/f32_perf.spl` and `f32_perf_spec.spl` cover 100 x 1282 f32 values,
but could not be reached either. These are replacement inputs, not a claimed
comparison with the historical seed measurements above.

Compiler identities actually used:

- `C:/dev/simple-release-r100-p3-20261208/build/bootstrap/stage2/simple.exe`,
  67,656,192 bytes, SHA-256
  `c24c635d642f673e6c9ec19f9999e9f5921b03a210a3526260b4b94460bf7957`,
  source `6e4a8c1b387aebfdd9e78d65e7d07716ecba6762`; earlier Phase-2 real-Hello
  qualification only, not full CLI/SSpec admission.
- `C:/dev/simple-bootstrap-evidence-20261207/sibling-p2-qualified-20261209/windows-x86_64-p2/simple.exe`,
  62,123,520 bytes, SHA-256
  `4aaa860e5d59895f1acd0427bb22c7f981d1e237aee6f35f085112788c3ffea9`,
  source `8c263e3bf45246f6cdd74bcd4d5a628aa6a9137a`; Phase-2 real-Hello
  qualification only (`provenance.sdn`: MIR 1689 PASS / 0 FAIL), not full
  CLI/SSpec admission.

Every local invocation was sequential under
`python scripts/resource/run-windows-job-memcap.py --max-mem-mib 4096` with a
bounded timeout. Terminal receipts (peak is Windows job commit, not a decode
allocation measurement):

| artifact / operation | result | timeout (s) | peak commit (MiB) |
|---|---|---:|---:|
| `4aaa860e…` combined run probe | cold SCV initialization only, exit 124 | 240 | 548.85 |
| `4aaa860e…` warmed combined run probe | post-HIR access violation 3221225477 before probe output | 600 | 3395.45 |
| `4aaa860e…` combined spec probe | startup only, exit 124 | 300 | 504.23 |
| `c24c635d…` five-module run probe | post-HIR access violation 3221225477 before probe output | 240 | 3125.89 |
| `c24c635d…` reduced spec, `--no-session-daemon` | startup only, exit 124 | 240 | 601.17 |

Thus neither the run/spec ratio nor an owning decode stage was measured on the
pure-Simple lane. No production source or regression test was changed, and no
performance or correctness improvement is claimed.

## Next step

Provide a current admitted pure-Simple full CLI that passes source-run Hello and
a one-file spec, not only native-Hello qualification. Re-run the two untracked
ISTFT probes sequentially under the same 4096 MiB cap and record their internal
`istft_ms` plus job commit. Then run the f32 pair and profile the actual owner
before editing. If the run/spec ratio reproduces, profile test-runner execution
mode in its owning lane; this bug's implementation scope remains ISTFT/f32/TTS.

## 2026-12-16 Stage-4 `rc.71` measurement, root-cause isolation, and partial fix

Compiler used: deployed pure-Simple Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe`
(`rc-1.0.0-rc.71`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`)
with `SIMPLE_LIB=src`.

### Findings under Stage-4 `rc.71` interpreter

1. **Run vs SSpec overhead (`run` vs `std.spec` `describe`/`it`/`expect`):**
   - Synthetic `10,000`-float decode probe (`1.0f32` LE bytes, before optimizing):
     - `simple.exe run` (`bench_f32_run`): `189,847 ms` wall (`~103s` startup/HIR + `~87s` exec).
     - `simple.exe run` wrapped in `describe`/`it`/`expect` (`bench_f32_spec`): `265,636 ms` wall (`~114s` startup/HIR + `~151s` exec).
   - Optimized `f32_le_bytes_to_f64` (`10,000` floats):
     - `run`: `180,432 ms` wall (`~42s` startup + `~138s` exec).
     - `SSpec`: `258,902 ms` wall (`~114s` startup + `~145s` exec, `~1.05x` execution ratio).
   - Conclusion: `std.spec` closure/expect wrapping does **not** reproduce the historical ~18x Rust-seed (`simple-release.exe`) slowdown under Stage-4 `rc.71`; the wall difference in small probes is dominated by `std.spec` HIR startup (`~73.7s`). Note `src/app/test_runner_new/test_runner_single.spl:1658` pins `SIMPLE_EXECUTION_MODE=interpret` unless `# @jit_spec_entry` is present.
2. **Stage-4 `rc.71` interpreter blockers discovered in the hot paths:**
   - `src/lib/gc_async_mut/slang/model_executor/runners/istft.spl` imported `math_sin`/`math_cos`/`math_exp` (`extern fn rt_math_*`), which return `nil` in `rc.71` interpreter mode, and used index stores (`audio[idx] = ...`, `env[idx] = ...`), which corrupt slots in `rc.71` (`interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`).
   - `src/lib/gc_async_mut/slang/model_executor/backend.spl` transitively imports `std.nogc_sync_mut.sffi.dynlib_snapshot_registry_v1`, whose top-level `mutex_new_gate(0)` panics with `E-SFFI-MUTEX-001: rt_mutex_new returned no handle` at module init in `rc.71` interpreter mode.
3. **Algorithmic bottlenecks in `istft.spl`, `binary_io.spl`, and `backend.spl`:**
   - `_inverse_dft` in `istft.spl` used recursive mixed-radix decimation-in-time (~511 recursive calls, ~511 `Spectrum` allocations, ~1,533 array allocations, and ~16,640 `subs[q]` unboxings per 1280-point frame). Baseline 1-frame `embd_to_audio` took `159,474 ms` (`~115s` exec after `~44s` startup) on `rc.71` before failing on `invalid operands for +`.
   - `f32_from_bits` / `f64_from_bits` in `src/lib/common/binary_io.spl` called `_pow2_f64`, which used a linear O(|n|) multiply/divide loop (up to 126 iterations per `f32` and 1074 per `f64`), and `backend.f32_le_to_floats` looped with per-element `f32_from_bits` calls and `f64 -> f32 -> f64` round-trip casts.

### Landed changes (kept `open` pending live-model / native verification)

- `src/lib/gc_async_mut/slang/model_executor/runners/istft.spl`: replaced recursive `_inverse_dft` with iterative Stockham mixed-radix `_inverse_dft_stockham` (0 recursion, 0 per-node `Spectrum` allocations, hoisted twiddles in `p==2` stages), single-pass Hermitian mirror build, precomputed `hann_scaled`/`hann_sq`, flat gather overlap-add (zero index stores), and pure-Simple `_pure_sin`/`_pure_cos`/`_pure_exp` fallback when `rt_math_*` returns `nil`. Measured on `rc.71`: 5 frames of 1280-wide ISTFT completed cleanly in `244,059 ms` (`~40s/frame` exec including synthetic input generation vs `~115s` failing baseline for 1 frame).
- `src/lib/common/binary_io.spl`: replaced linear `_pow2_f64` with O(log |n|) exponentiation by squaring and added `f32_le_bytes_to_f64` using a precomputed 256-entry power-of-2 table and direct byte bit-extraction.
- `src/lib/gc_async_mut/slang/model_executor/backend.spl`: delegated `f32_le_to_floats` to `std.common.binary_io.f32_le_bytes_to_f64`.
- `test/05_perf/slang_tts_istft_f32_decode_spec.spl`: added 5-example SSpec covering `hann_window`, naive-IDFT parity (`n = 1, 15, 16, 20`), multi-frame Stockham ISTFT bounds/energy, 1280-wide WavTokenizer geometry, and `f32_le_bytes_to_f64` edge-case parity with `f32_from_bits`. Verified under Stage-4 `rc.71`: `5/5 ok` (`EXIT:0`, `3m24s` post-restore), plus RED mutation check (`hi_re.push(ar + tr)` caused `it matches naive Hermitian IDFT ... FAILED`).
- Status stays `open`: live `test/03_system/lib/slang/feature/slang_tts_live_spec.spl` (requires `SLANG_LIVE=1`, OuteTTS/WavTokenizer/Qwen3-ASR models, `slang_ggml` mtmd shim, and runtime with `rt_mutex_new`) and native compiled timings have not yet been re-measured.


## Update 2026-12-18 (thor linux_aarch64 verification & prevention spec)

- **Status:** `verification_pending` (`source=8717501defd`, `seed=/home/yoon/dev/simple/bin/local/simple`, sha256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- **Existing + new specs on `SEED` (`--mode=interpreter`, `timeout 180`):**
  - `test/01_unit/lib/gc_async_mut/slang/model_executor/istft_spec.spl`: **6/6 PASS** (`38.614s`).
  - `test/05_perf/slang_tts_istft_f32_decode_spec.spl`: **5/5 PASS** (`10.180s`).
  - `test/01_unit/lib/gc_async_mut/slang/model_executor/slang_tts_istft_f32_prevention_spec.spl`: **3/3 PASS** (with SPipe manual `doc/06_spec/01_unit/lib/gc_async_mut/slang/model_executor/slang_tts_istft_f32_prevention_spec.md`).
  - `test/03_system/lib/slang/feature/slang_tts_live_spec.spl`: **SKIPPED** (`1` skipped, `RC=1`; requires `SLANG_LIVE=1`, `SLANG_MODEL_ROOT`, `OuteTTS-0.2-500M-GGUF`, `Qwen3-ASR-0.6B-GGUF`, and `mtmd` ggml shim).
- **`run` vs `std.spec` timing parity (2,000 `f32_le_bytes_to_f64` + 2-frame 1280-wide `embd_to_audio` on `SEED`):**
  - `SEED run` (JIT `main`): `total_exec_ms=2` (`0.632s` wall).
  - `SEED run` (top-level script, interpreter): `f32_ms=56`, `istft_ms=1052`, `total_exec_ms=1108` (`1.799s` wall).
  - `SEED run` (inside `std.spec`, interpreter): `f32_ms=56`, `istft_ms=1049`, `total_exec_ms=1105` (`2.081s` wall).
  - `SEED test --mode=interpreter`: `f32_ms=60`, `istft_ms=1051`, `total_exec_ms=1111` (`20.835s` wall).
  - Execution ratio `std.spec / run` in interpreter mode is **1.003x** (historical ~18x gap was on the retired Rust seed).
- **Remaining blocker:** live `slang_tts_live_spec.spl` and native compiled timing require `SLANG_LIVE=1`, models, and `mtmd` ggml shim.
