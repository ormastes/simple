# macOS CI tools build: "no clang found" although clang is installed

- **Status:** open. The misleading message is fixed; the launch failure is not.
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
`<driver> --version` fails. The old lookup also refused any driver path that
contains a space; `c_driver_clang_only_spec.spl` pins that.

## Left to do

CI builds the tools with a published compiler, so the change takes effect with
the next release candidate. If launches still fail there, the link will still
fail, but the log will name the cause. Close this when a macOS tools shard links
in CI.
