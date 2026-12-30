# macOS CI tools build: "no clang found" although clang is installed

- **Status:** CLOSED (fixed). Verified green in `platform-wide-tools-rc.yml` run `52434007107` on `release/1.0.0` (`ace0789040d433b694c3a8368e98f8dfadbe390e`) with published RC `rc-1.0.0-rc.88` (`8964950abd3cde514a4822979cf994fb26f211b8`, containing both `933469727f2` and `9c95a80c140`).
- **Severity:** P1. No macOS tools or SDK asset can be published while this fails.

## Observed

- Run 51242036515 (source `2a0cecc1b06`, producer rc-1.0.0-rc.80), job
  `darwin-arm64 [3/spm]`: 351 modules and 316 objects built, then the link
  stopped after 52 minutes with `REFUSED: explicit C driver
  '/opt/homebrew/opt/llvm/bin/clang' is not on PATH`.
- The same job had installed Homebrew LLVM 23.1.7 at that path.
- Run 51046343545, the day before: one darwin shard failed the same way with no
  `SIMPLE_CC` set, and two darwin shards reached the 300 minute limit.

## What is known

- The lookup ran `command -v <driver>` in a shell and dropped both the exit
  code and the error text, so a shell that did not start read as "not on PATH".
- The refusal came within about a second, so it was not a timeout.
- Not reproduced on macOS 26.5 (24 GiB, M4): same source, producer and
  arguments gave exit 0 in 16 minutes, and the `spm` smoke test passed.
  An open-file limit of 40 did not reproduce it either.
- Why the launch fails on the `macos-15-arm64` runner is unknown.

## Change

`_c_driver_probe_v1` now looks the driver up in-process with
`backend_tool_on_path`, and prints the exit code and error text when
`<driver> --version` fails (`933469727f2`). The old lookup also refused any
driver path that contains a space; `c_driver_clang_only_spec.spl` pins that.

Follow-up commit `9c95a80c140` also replaced the remaining `command -v` shell
lookup in `_find_c_compiler_for_target_uncached` with `backend_tool_on_path`,
included `strerror(saved_errno) (errno=%d)` on `popen()` failure in
`src/runtime/runtime_native.c`, and raised `ulimit -n 4096 || true` in
`.github/workflows/platform-wide-tools-rc.yml`.

## Host Verification (Linux `aarch64`, 2026-12-23)

Verified on `origin/release/1.0.0` (`63f60691952ae91ff8f94c5af2d9806d9836a34c`)
with the bootstrap seed interpreter (`SIMPLE_LIB=src`):

- `test/01_unit/compiler/backend/c_driver_clang_only_spec.spl`: 13/13 PASS
- `test/01_unit/compiler/backend/llvm_tool_resolution_spec.spl`: 2/2 PASS

## Reproduced in CI (2026-12-24, run 51488861885, macos-15, rc-1.0.0-rc.80)

| job | `SIMPLE_CC` | result |
|---|---|---|
| hello program | set | links and is published |
| `spm` | set | refused after about 51 minutes, same text |
| `spm` | not set | refused after about 56 minutes, same text |

All jobs ran with `ulimit -n 4096`, so the raised limit alone does not help this compiler.
Sampled every 3 seconds in the `spm` jobs: at least 66% memory free, at most one zombie
and at most 549 processes. Open files were not sampled. The hello job is red in GitHub
only because of a broken pipe in the sampling script.

## CI Verification (2026-12-30, run 52434007107, `rc-1.0.0-rc.88`)

`rc-1.0.0-rc.88` (`8964950abd3cde514a4822979cf994fb26f211b8`) is a descendant of both `933469727f2e922343c83e9e30c2c6b694a7a85a` and `9c95a80c140e1c4e338bd2e44945bf84fa025783`. In `platform-wide-tools-rc.yml` run `52434007107` (`headSha=ace0789040d433b694c3a8368e98f8dfadbe390e`), **10 of 11 `darwin-arm64` jobs completed `success`** (`overall_status: ok`) linking via `darwin-clang` with zero `"no clang found"` errors:

- Job `162207462051` (`[4/spm,simple_lint]`): `spm` linked (2532 KB, `smoke PASS [cli]`), `simple_lint` linked (10406 KB).
- Job `162207462050` (`[1/simple_mcp_server,simple_lsp_mcp_server]`): both linked & `smoke PASS [mcp]`.
- Jobs `162207462053`, `162207462038`, `162207462060`, `162207461976`, `162207462049`, `162207462036`, `162207462039`, `162207462168`: all `completed/success`.
- Job `162207461987` (`[3/simple_build_runner,simple_interpreter]`) also linked `simple_build_runner` (3229 KB, `0 failed`) before hitting timeout (`exit 124`) building `simple_interpreter`.

Closed `fixed` under Tracking v2 §9. (A separate cross-arch `darwin-x86_64` link failure on the `macos-15-arm64` runner — missing `--target=x86_64-apple-darwin` in `darwin-clang` — was fixed in `scripts/release/cross-compile-platform-tools.shs`.)
