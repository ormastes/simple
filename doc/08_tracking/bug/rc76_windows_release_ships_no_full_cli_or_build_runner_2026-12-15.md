# rc.76 Windows release ships no usable full CLI, build runner or interpreter

- **Status:** OPEN
- **Found:** 2026-12-15, deploying `rc-1.0.0-rc.76` + `tools-1.0.0-rc.76.1` to a Windows x86_64 host
- **Severity:** P1 for the 1.0.0 release (no self-hosted Windows lane can run `test`/`build`)

## What was deployed

| Asset | sha256 verified | Result |
|---|---|---|
| `simple-bootstrap-1.0.0-rc.76-windows-x86_64.spk` | yes | `simple.exe` reports `simple-bootstrap 1.0.0-rc.1`, `PHASE` = phase 1; only `compile` and `native-build` |
| `simple-tools-1.0.0-rc.76.1-windows-x86_64-msvc.tar.gz` | yes | 11 tools `ok`; see `bin/STATUS` below |
| `simple-mcp-1.0.0-rc.76.1-windows-x86_64-msvc.tar.gz` | yes | ok |

`bin/STATUS` of the tools archive:

```
simple_test_runner=ok
cs=skipped_hosted_gpu_symbols
simple_build_runner=failed_mir_borrow
simple_interpreter=failed_preclosed_alias
```

## Smoke results (each under an 8 GB Job Object cap)

| Check | Exit | Result |
|---|---|---|
| rc.76 `simple.exe --version` | 0 | runs |
| rc.76 `compile --format=smf` hello world | 1 | SMF packaging expects ELF; the Windows object is COFF |
| rc.76 `native-build` hello world | timeout (300 s) | still loading the whole source tree |
| `simple_test_runner` + rc.76 compiler, `enum_match_dispatch_spec.spl` | 1 | `unknown command 'run'` |
| `simple_test_runner` + tracked `bin/simple.exe` (Rust seed) | 0 | 9/9 pass, but the seed is not self-hosted evidence |

## Consequences

- No published Windows artifact is a full-CLI pure-Simple `simple`. The test
  runner exists but needs a compiler with `run`, which rc.76 does not have.
- `scripts/release/deploy-gh-rc-local.shs` (added in `7706b4639cc`) deploys
  `simple`, `simple_build_runner` and `simple_test_runner`; against rc.76 the
  build runner is absent and `simple` is phase 1, so the deploy cannot yield a
  working local toolchain on Windows.
- The new `file -> obj` default runs through `simple_build_runner`, which the
  Windows tools release does not ship.

## To close

A Windows RC whose tools `STATUS` has `simple_build_runner=ok` and
`simple_interpreter=ok`, and whose `simple` passes `simple test
test/01_unit/language/enum_match_dispatch_spec.spl` under the test runner.
Fix the two tool build failures (`failed_mir_borrow`, `failed_preclosed_alias`)
or publish a full-CLI Windows compiler.
