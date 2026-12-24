# macOS CI tools build: "no clang found" although clang is installed

- **Status:** VERIFICATION PENDING. The misleading message, cross-target shell lookup, `popen()` errno reporting, and CI `ulimit -n 4096` are landed; macOS CI tools link verification on the next published RC is pending.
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

## Left to do

CI builds the tools with a published compiler, so the change takes effect with
the next release candidate. If launches still fail there, the link will still
fail, but the log will name the cause. Close this when a macOS tools shard links
in CI.
