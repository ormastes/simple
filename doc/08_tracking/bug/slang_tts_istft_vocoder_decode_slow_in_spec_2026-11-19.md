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
