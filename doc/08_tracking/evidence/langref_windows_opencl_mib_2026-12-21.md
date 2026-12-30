# Windows physical OpenCL MiB-scale readback, 2026-12-21

Source `2cd2b6e42cb40838c09c3ac776aad3c6f26915f8`, tree
`2688db19bb92232a3424a475f44b3294b197fad4`, was tested once at
14:37 UTC. The stock gate selected a physical `CL_DEVICE_TYPE_GPU`
NVIDIA GeForce GT 705 using driver 391.35. The C executable targeted
`x86_64-pc-windows-msvc` using Clang 23.1.2
(`85ac560262434c9ccfc0c183ec22d4138ed647fb`), Visual C++ 14.44.35207
and Windows SDK 10.0.26100.0.

Each kernel returned 262,144 32-bit words, or 1 MiB per blocking
device-to-host read. The total readback was 1,048,576 words, or
4 MiB. The CPU check compared every actual word and every stock
expected word against a separate scalar formula. The figures below
are observed sums, with zero mismatches in every row.

| Operation | Scalar input or calculation | Checked words | Unsigned word sum |
| --- | --- | ---: | ---: |
| Fill | Constant 16,909,060 | 262,144 | 4,432,608,624,640 |
| Copy | `1000 + index` | 262,144 | 34,621,751,296 |
| Alpha | Opaque alpha. Each color channel uses `(128*s + 127*d) / 256` rounded down, from source `0xff204060 + index` and destination `0xff102030 + index`. | 262,144 | 1,121,935,609,955,328 |
| Scroll | An 8 × 32,768 input containing `2000 + index`, shifted down one row with a zero-filled first row. | 262,144 | 34,881,782,180 |

The stock gate exited 0. A monotonic stopwatch around the Bash
process recorded 6.569 s. That interval includes C compilation and
linking, OpenCL context and program setup, device uploads and
dispatch, blocking readbacks, checks and JSON output. Visual Studio
environment setup and the separate scalar check were outside the
interval. The measurement does not resolve transfer latency or
kernel time and provides no throughput or crossover comparison.

The Windows source path reported the font case as `not-run` and
recorded `opencl_generated_2d_readback_module_verified=false`.
This evidence covers the four native OpenCL C kernels on the
specified device. Shipped Simple, SPIR-V and other backends
need separate receipts.

## Replay

Initialize an x64 Visual Studio Developer Command Prompt with
`vcvars64.bat 10.0.26100.0`, put the pinned LLVM `bin` directory on
`PATH`, and start Git Bash in a Git checkout with the tested object.
Use a fresh evidence directory with a dedicated temporary directory.

```sh
set -eu
rev=2cd2b6e42cb40838c09c3ac776aad3c6f26915f8
mkdir -p /c/dev/wt/langref-probes
run=$(mktemp -d /c/dev/wt/langref-probes/opencl-mib-replay.XXXXXX)
mkdir "$run/source" "$run/temp"
git archive "$rev" -- \
    scripts/build/opencl_generated_2d_readback/toolchains/simple_2d_optimization.cl \
    scripts/check/check-opencl-generated-2d-readback.shs \
    scripts/deps/generated-2d-readback-lib.shs scripts/lib/host.shs \
    >"$run/source.tar"
tar -xf "$run/source.tar" -C "$run/source"
cd "$run/source"
export TMP="$(cygpath -am "$run/temp")" TEMP="$(cygpath -am "$run/temp")"
OPENCL_ELEMENT_COUNT=262144 OPENCL_FILL_VALUE=16909060 CC_TOOL=clang \
    bash scripts/check/check-opencl-generated-2d-readback.shs \
    --windows-source "$run/physical"
```

The retained `time-stock.ps1` wraps this stock command with the
monotonic stopwatch and redirects the raw output. The retained
`independent-parity.py` accepts the path to `physical` and compares
the JSON words from each of the two output files against the formulas
above. The first scalar checker completed the actual file, then
stopped on the distinct producer tag in the stock expected file.
The corrected checker verified the expected file separately. No GPU
workload was repeated. Clang emitted two CRT deprecation warnings
for `fopen` and exited successfully.

## Recorded identifiers

Evidence is retained under
`C:/dev/wt/langref-probes/opencl-gt705-mib-2cd2`, including the four
Git blob IDs, device and tool identities, the actual executable, the
CPU and GPU output JSON files, and the raw command logs.

| Artifact | SHA-256 |
| --- | --- |
| Exact source input archive | `04312378d287f45600ca75deb7673ec751438a69c1158674214845ab42824f99` |
| NVIDIA OpenCL ICD | `7fde679b8cfb59e91c3af0b45508939fc04cbeb129027a28fe451354b18e4de9` |
| Windows OpenCL loader | `9c0d8560191092a033bc4c662e6949881bbea8843d6abca1309d161561396448` |
| Windows Clang executable | `e7956e325bc32a1a96838a19a14c58a18916e710f202776c62f27c621ec79411` |
| OpenCL C kernel file | `bf7df6285eaae01be62b80bcc58c327ec389d9c27ff0ac040ee0a8f8c69439ee` |
| Native fixture executable | `047b8877dfad4ad2401e22e33b9ebcd31db15a20f0bff0120614669c9620ba47` |
| GPU readback JSON | `5fd688ba1d3beb78cee40cf8a650749ffc018e2c6a06e5eb0ec51a8dfc0a6cee` |
| Stock CPU expected JSON | `783fc19633d19380e3c344b0805916aa66ea1e9c99791509b5b9c66db561cefd` |
| SDN receipt | `94112b591d4a1d6a257806bef28d70faa48db5960a5371c3ecfcaf128b9ab48b` |
| Full raw receipt manifest | `cbacb2c7b636a9eb46d07eefb6fde1a6e5c84cbbc9b4bbbf66f3587ffa6a2f4a` |

## Paired CPU and physical OpenCL fill timing

The opt-in Windows mode ran once from
`825ddb5e5ebd821671eeaa372c94275873a5ef77` (tree
`7c9da2b18aa9049caa5a185062b9b2cd79ef4a68`). It used the same NVIDIA GeForce
GT 705 and driver 391.35, an Intel Xeon E5-2673 v4, and the x64 Clang and Visual
Studio environment above. Use a fresh absolute evidence directory.

```sh
CC_TOOL=clang sh scripts/check/check-opencl-generated-2d-readback.shs \
    --windows-fill-compare "$fresh_absolute_evidence_dir"
```

The C CPU fill and released OpenCL `simple_2d_fill_u32` used the same word
count and a different shared 32-bit value per pair. Each size had two warmup
pairs and twelve measured pairs, alternating CPU and GPU order. Both outputs
were checked word by word outside the timers. The native program and wrapper
exited zero after checking 29,147,136 measured words per backend.

| Buffer | CPU fill median (µs) | GPU submit-to-readback median (µs) | GPU kernel event median (µs) |
| --- | ---: | ---: | ---: |
| 16 KiB | 0.700 | 210.550 | 4.336 |
| 256 KiB | 9.950 | 245.350 | 23.216 |
| 1 MiB | 52.400 | 572.950 | 88.736 |
| 8 MiB | 479.300 | 3,048.850 | 698.896 |

The host clock was QPC at 10 MHz. GPU host timing starts at kernel submission
and ends after blocking readback. The completed OpenCL event provides the
separate device duration at a reported timer resolution of 1,000 ns. Buffers,
context and kernel setup are outside the sample timers. CPU fill was faster
than GPU submit-to-readback in all 48 measured pairs. This result covers the
C fill workload and this device. The Simple caller, other operations, and
other devices each require separate evidence.

`C:/dev/wt/langref-probes/astra-opencl-fill-6a0bc5e6` retains the replay, source
archive, device and compiler records, `physical/fill-comparison.csv`, and the
offline summary. The raw CSV SHA-256 is
`9f0297661cc266c1ed23ae3ece4cb164c081f0ad57fb05b71de5d15d0f46890f`,
the receipt is `215e0eec67d9c37af90c04f8d39c23dbf9e0fb7a1a48d9acc593b10279084fdd`,
and the artifact manifest is
`0112ca4990c3897456366831ce1fc46f62c43f55922d156cb8724f8bfe0172ca`.

## Windows OpenCL alpha-composite comparison

The opt-in alpha comparison ran at candidate
`f308c0d2fbf06a34fa79dde02549a34651c6cece` from release base
`441691619e8d03fffd4b5fdcc644e70437c5d3c2`. The Windows x64 harness used Clang
23.1.2, MSVC 14.44.35207, Windows SDK 10.0.26100.0 and the physical GeForce
GT 705 with OpenCL driver 391.35. The released `simple_2d_alpha_u32` OpenCL
source SHA-256 was
`bf7df6285eaae01be62b80bcc58c327ec389d9c27ff0ac040ee0a8f8c69439ee`.

```sh
CC_TOOL=clang sh scripts/check/check-opencl-generated-2d-readback.shs \
    --windows-alpha-compare "$fresh_absolute_evidence_dir"
```

Use Git Bash in the x64 developer environment. The retained `run-stock.cmd`
initializes the SDK and toolchain and runs the command from the exact checkout.
Each buffer size used two excluded warmup pairs and twelve measured pairs with
alternating CPU/device order and varied inputs. The measured alpha values
included 0, 1, 254 and 255. The packed device kernel and the timed CPU output
matched the scalar RGB channel result for every word, including all 29,147,136
measured words per backend. The native executable and the wrapper exited zero.

| Bytes per image | CPU median / p95 (µs) | OpenCL host median / p95 (µs) | OpenCL kernel median / p95 (µs) |
| --- | ---: | ---: | ---: |
| 16 KiB | 8.70 / 28.20 | 434.50 / 670.80 | 5.25 / 6.75 |
| 256 KiB | 153.40 / 182.40 | 654.95 / 826.70 | 69.20 / 70.69 |
| 1 MiB | 534.70 / 715.70 | 1,631.90 / 1,749.30 | 268.56 / 269.31 |
| 8 MiB | 4,610.50 / 5,228.70 | 9,616.80 / 10,785.30 | 2,127.76 / 2,130.37 |

Medians average samples six and seven after sorting twelve observations. The
p95 uses nearest rank. The host OpenCL interval starts before both blocking
input uploads and ends after the blocking output read. Device time comes from
the completed kernel event and excludes transfers. Context, program, buffer
and input preparation are outside the timers. The CPU implementation was
faster than the OpenCL host round trip in all 48 measured pairs.

The native harness peak working set was 71,135,232 bytes for both paths and
all sizes together. Device memory and compiler memory fall outside that
measurement. This experiment covers per-call transfer and readback with
already allocated buffers. Device-resident input workloads, authenticated
provider dispatch and the shipped Simple caller require separate evidence.

`C:/dev/wt/langref-probes/opencl-alpha-4416` retains the replay, source and
toolchain digests, raw results and summaries. The raw
`physical/alpha-comparison.csv` SHA-256 is
`3ebf05093d49c480478f66db1cc5b9fbfeb98161afdcb4dec92c52c422492fb4`.
The receipt SHA-256 is
`fc48c91bdcdf2bae7b3b3def27b6861db2b0be5b36c1e194e4ab74722ad0a001`.

## Windows physical font atlas parity

The C ABI probe at `cceb289f5721941c4776a9fd8b0a4e5b9c3c591b` reproduced a
one-level blue-channel error on the NVIDIA GeForce GT 705. At `clip-left`
pixel `(1,1)`, the independent scalar oracle and OpenCL returned
`0x8ac6537f`. The packed Direct3D11 shader returned `0x8ac65380`, and the
probe exited 1. The original raw log SHA-256 is
`edecd547e92e193b2fa98fa4689fb8cd0509a40853b7b6a9f12a822b81dc0697`.

At `b5c667a1feea107facf88e72709616e742a2b21e` the unflagged A8 Direct3D11
shader uses the same straight-ARGB coverage rule as the unchanged OpenCL
shader and scalar oracle. Both physical backends returned `0x8ac6537f` at
that coordinate and matched the oracle at all 60 pixels per backend across
left and bottom-right clipping. The fixture includes transparent and partial
coverage, opaque and transparent destinations, and untouched pixels. This
run covers the C provider ABI and native driver execution for unflagged A8
glyphs. The gray-preblend, LCD, and trailer paths retain their prior arithmetic.

Both revisions used the GeForce GT 705, DXGI PCI `10de:104c`, LUID
`00000000:000140c4`, Windows NVIDIA driver `23.21.13.9135` and OpenCL
driver `391.35`. The probe required a physical OpenCL GPU and hardware
Direct3D11 device throughout. The replay uses x64 Visual Studio Build Tools
`14.44.35207`, the Windows SDK `10.0.26100.0`, and `clang-cl` 23.1.2.
From an exact clean checkout, run the command below in Git Bash with those
x64 build tools initialized. For the original failure, use the original
revision and a separate fresh absolute evidence directory.

```sh
sh scripts/check/check-windows-font-gpu-parity.shs \
  b5c667a1feea107facf88e72709616e742a2b21e \
  C:/dev/wt/langref-probes/windows-font-parity-f707/replay
```

`C:/dev/wt/langref-probes/windows-font-parity-f707` retains both exact
replay files, source and toolchain hashes, loaded modules, executable and
provider DLL, and raw pixel logs. The fixed `fixed/probe.log` SHA-256 is
`b8cb5d9f5f26d7141b5447f5fce269054f775c41e97bc2ea252090ae3468f4d6`.
The `receipt.sdn` SHA-256 is
`9d9134550cadcc0a083de4b749b20208f55a8cd9eeb049ea9d2347889188698c`.

Simple emitter and runtime qualification remains pending. The checks below
require a full Simple CLI from an admitted Phase 3 or later producer for the
candidate, and the native MCP and LSP MCP smoke checks require matching
binaries. Run the smoke scripts on a supported shell host with their stock
tool dependencies.

```sh
"$runtime" check src/compiler
"$runtime" check src/lib
"$runtime" check src/app/mcp
"$runtime" check src/app/simple_lsp_mcp
SIMPLE_LIB=src "$runtime" test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter
sh scripts/check/check-core-runtime-smoke.shs "$runtime"
SIMPLE_BINARY="$runtime" MCP_SERVER="$mcp_server" LSP_MCP_SERVER="$lsp_mcp_server" \
  sh scripts/check/check-mcp-native-smoke.shs
```
