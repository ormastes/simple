# Build Go, Bun, 2x2x2 Packaging & Replay Matrix (`BP-W5-BUN-WEB`)

**Spec:** [build_go_bun_matrix_spec.spl](../../../../test/05_perf/build_go_bun/build_go_bun_matrix_spec.spl)
**Owners:** `scripts/check/profile-cross-language-full-matrix.shs`, `scripts/check/lib/cross_language_hello_build.py`
**Target Baseline:** `release/1.0.0`

## Purpose

This manual documents the Wave 5 (`BP-W5-BUN-WEB`) extensions to the canonical cross-language benchmark harness:

1. **2x2x2 Static/Shared Packaging Factorial Sweep (`factorial_matrix`):**
   Evaluates all 8 combinations (`F01`–`F08`) across three independent axes:
   - **Compiler packaging:** `static` vs `shared` (`--simple-static-compiler` / `--simple-shared-compiler` or detected default)
   - **Linker invocation:** `static` (`SIMPLE_LINKER=internal`, `SIMPLE_LINK_STRATEGY=latency`) vs `shared` (`SIMPLE_LINKER=lld`, `SIMPLE_LINK_STRATEGY=throughput`)
   - **Target runtime linkage:** `static` (`SIMPLE_RUNTIME_SHARED=0`, `SIMPLE_RUNTIME_C_PROFILE=core`) vs `shared` (`SIMPLE_RUNTIME_SHARED=1`, `SIMPLE_RUNTIME_C_PROFILE=core`)
   Every cell records both requested and effective mode plus explicit `unavailable` status when a packaging arm is absent.

2. **Isolated Compile-Only & Link-Only Replay Lanes (`compile_only_replay`, `link_only_replay`):**
   - **Simple compile-only:** times `native-build --emit-object` with an isolated project cache.
   - **Simple link-only:** consumes a `SIMPLE_LINK_REPLAY_MANIFEST_OUT` SDN manifest (`--link-replay-manifest PATH` or captured during the run), verifies input files and digests, redirects `-o` to a fresh output per trial, and replays the raw linker `argv` directly.
   - **Go `1.27.4` compile-only & link-only:** captures `go build -work -p=2 -buildvcs=false -toolexec ...` compile and link actions on a seeded private `GOCACHE`, replays each raw tool invocation independently, and reports `unavailable` (`toolchain-not-found`) when Go is absent.

3. **Bun `1.4.5` & Go `1.27.4` Comparators + Minimal Web App Fixture (`bun_web_matrix`):**
   - **Bun `1.4.5`:** measures `bun run`, `bun build` (JS bundle), `bun build --compile` (standalone native binary) + execution, and a minimal HTTP web app (`GET /health`, `GET /api/items`, `GET /`) measuring both build time and process-start-to-first-HTTP-200 latency.
   - **Go `1.27.4`:** measures equivalent web app build and start-to-first-HTTP-200 latency when `go` is installed, or records `unavailable` (`toolchain-not-found`) when absent without fabricating metrics.

4. **SDN-by-Default Output & Explicit JSON Export:**
   - Default format is SDN (`--format sdn`, `receipt.sdn`).
   - Structured JSON is produced only when `--format json` is explicitly passed (`unavailable` numeric fields map to `null`).

## Usage

```sh
# Default SDN receipt across all lanes
sh scripts/check/profile-cross-language-full-matrix.shs --quick

# Explicit JSON interoperability export
sh scripts/check/profile-cross-language-full-matrix.shs --lane bun-web --format json --runs 3 --warmups 1

# Run only the 2x2x2 factorial sweep or link/compile replay lane
sh scripts/check/profile-cross-language-full-matrix.shs --lane factorial --runs 3 --warmups 1
sh scripts/check/profile-cross-language-full-matrix.shs --lane replay --link-replay-manifest path/to/manifest.sdn

# Run the executable SPipe verification spec
bin/simple test test/05_perf/build_go_bun/build_go_bun_matrix_spec.spl --mode=interpreter
```
