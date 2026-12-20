# Simple JIT and Bun performance on Windows

**Result.** Simple’s Windows 1.0.0-rc.72 CLI executed the arithmetic fixture in the interpreter for every JIT request. The recursive fixture ended with Windows access violation `0xC0000005` in both Simple modes. Bun returned the expected result on both fixtures. The tested artifact therefore provides no native JIT throughput measurement and no Simple JIT–to–Bun speed ratio.

## Setup

- Windows 11 build 26100, x86-64, Intel Family 6 Model 79. The same Windows executables ran in both the NTFS and Windows-accessible WSL tmpfs passes. The host was shared and startup samples varied substantially.
- Simple Phase 4 MinGW full CLI built from `cfee5deb62f144289837451fbbd45c94454af84e`. Asset SHA-256 `fa360e85c385cf73235801ac8fc5763ebc194a3a14e9e253e75b505b47c95da4`. [RC72 release](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.72)
- Bun 1.4.5 default runtime. Executable SHA-256 `e06ad0864463c68892ae71a2a64af7eae1585cac5dd9b80bc042f45605587cb1`. [Bun runtime documentation](https://bun.com/docs/runtime)
- The arithmetic fixture prints `sum=8386560` from `4095 * 2048`. The second defines `fib(n)` as `n` for `n < 2`, otherwise `fib(n - 1) + fib(n - 2)`, then prints `sum=6765` for `fib(20)`. Simple uses `i64`. Both results fit exactly in JavaScript numbers.
- Each row uses one initial launch followed by nine measured fresh processes in alternating order. A monotonic host timer includes process launch and captured output. p95 uses nearest rank. Execution stops after the first failed launch for that workload and mode. These are repeated launches with warm files, with no filesystem-cache flush or in-process JIT warm-up.

## Fresh process results

| Storage | Fixture | Engine observed | Samples | p50 (ms) | p95 (ms) | Result |
|---|---|---|---:|---:|---:|---|
| NTFS | arithmetic | Bun default engine | 9 | 1888.9 | 9912.0 | Expected checksum |
| NTFS | arithmetic | Simple interpreter | 9 | 4300.9 | 9025.8 | Expected checksum |
| NTFS | arithmetic | Simple JIT request → interpreter | 9 | 3278.1 | 9635.5 | Expected checksum |
| NTFS | fib20 | Bun default engine | 9 | 1913.6 | 10527.4 | Expected checksum |
| NTFS | fib20 | Simple interpreter | 0 | — | — | 0xC0000005, no checksum or receipt |
| NTFS | fib20 | Simple JIT request → interpreter | 0 | — | — | 0xC0000005, no checksum or receipt |
| WSL share | arithmetic | Bun default engine | 9 | 1747.1 | 8309.0 | Expected checksum |
| WSL share | arithmetic | Simple interpreter | 9 | 1780.4 | 4524.0 | Expected checksum |
| WSL share | arithmetic | Simple JIT request → interpreter | 9 | 1761.1 | 3044.7 | Expected checksum |
| WSL share | fib20 | Bun default engine | 9 | 2218.8 | 9074.3 | Expected checksum |
| WSL share | fib20 | Simple interpreter | 0 | — | — | 0xC0000005, no checksum or receipt |
| WSL share | fib20 | Simple JIT request → interpreter | 0 | — | — | 0xC0000005, no checksum or receipt |

The JIT request also reported fallback on explicit `--jit-threshold=1 run fixture.spl` and `--jit-threshold=1 fixture.spl` calls. A separate Rust bootstrap seed returned both checksums without an engine receipt. Its output establishes fixture validity for that seed. It supplies no release JIT timing.

## Pipeline breakdown

The first NTFS arithmetic launch under the JIT request reported the following elapsed windows relative to compiler phase logging. Surface freezing overlaps parsing. These windows exclude process launch and are not additive.

| Element | Observed time or evidence |
|---|---|
| Source loading | 0–2 ms |
| Parsing and surface freeze | Parse 2–18 ms. Freeze 10–18 ms. |
| HIR | 19–25 ms |
| Hotness detection, JIT cache lookup and tier-up | Unmeasured |
| MIR lowering, optimization and machine-code generation | Unmeasured for native JIT |
| Symbol resolution, relocation and executable-memory publication | Unmeasured |
| First compiled call, warmed throughput and deoptimization | Unmeasured |

The in-process source route on the inspected release branch calls the interpreter and reports that engine on success. The separate hybrid backend defines a hot HIR-to-MIR-to-native path. This makes engine selection the first distinction to test. Bun’s JavaScriptCore can gather runtime profiles and promote hot code through its interpreter, Baseline, DFG and FTL tiers. The measurements here cannot establish which JSC tier executed any individual call or how that tier would compare with a confirmed Simple native JIT. [Simple CLI](https://github.com/ormastes/simple/blob/edf1b2ed4e1317de9627932569bf0d5042f992f3/src/app/io/_CliCommands/run_commands.spl) · [Simple hybrid backend](https://github.com/ormastes/simple/blob/edf1b2ed4e1317de9627932569bf0d5042f992f3/src/compiler/70.backend/backend/jit_interpreter.spl) · [JavaScriptCore tiers](https://docs.webkit.org/Deep%20Dive/JSC/JavaScriptCore.html)

To split native JIT costs, use the same process for tier-up and steady-state measurements. Require an engine receipt confirming JIT with no fallback and exact output. Record monotonic spans for hotness and cache lookup, HIR-to-MIR, optimization and code generation, symbol resolution and publication, first compiled call and subsequent calls. Pair steady-state workloads and warm-up counts across runners. The existing comparison harness supplies workloads and a receipt format. [Comparison harness](https://github.com/ormastes/simple/blob/edf1b2ed4e1317de9627932569bf0d5042f992f3/scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs)

## Reproduction

Run `bun fixture.js` and `simple fixture.spl` in separate processes with isolated Simple storage and cache. Set `SIMPLE_EXECUTION_MODE=interpret` for the interpreter and `SIMPLE_EXECUTION_MODE=jit` plus `SIMPLE_JIT_STRICT=1` for the JIT request. Set `SIMPLE_EXECUTION_MODE_RECEIPT=1`, `SIMPLE_NO_BOOTSTRAP_DELEGATE=1`, and `SIMPLE_NO_STUB_FALLBACK=1` for both Simple rows. RC72 printed its receipt on standard output. Check both captured streams on other builds.

### Measured samples (ms)

| Storage | Fixture | Engine observed | Samples in launch order |
|---|---|---|---|
| NTFS | arithmetic | Bun default engine | 9912.0, 8559.8, 340.5, 1888.9, 411.6, 1900.3, 1686.6, 1581.0, 3121.1 |
| NTFS | arithmetic | Simple interpreter | 4466.6, 366.1, 4354.0, 1869.2, 9025.8, 4581.5, 1709.4, 4300.9, 407.7 |
| NTFS | arithmetic | Simple JIT request → interpreter | 1624.6, 1911.1, 3072.8, 3278.1, 4675.8, 5896.8, 378.3, 9635.5, 4366.0 |
| NTFS | fib20 | Bun default engine | 10527.4, 5751.5, 1890.9, 4389.3, 7181.7, 385.3, 63.7, 1913.6, 1709.1 |
| WSL share | arithmetic | Bun default engine | 8309.0, 569.8, 1862.3, 1747.1, 1790.8, 386.8, 1669.7, 1807.3, 289.5 |
| WSL share | arithmetic | Simple interpreter | 4524.0, 1891.8, 1780.4, 350.6, 1754.1, 3039.8, 440.2, 1924.2, 1779.1 |
| WSL share | arithmetic | Simple JIT request → interpreter | 1743.1, 1809.3, 1761.1, 1718.4, 337.3, 3044.7, 2982.4, 1900.0, 440.9 |
| WSL share | fib20 | Bun default engine | 2218.8, 1684.1, 3132.9, 1803.6, 9074.3, 456.6, 1907.3, 4805.7, 6146.1 |

