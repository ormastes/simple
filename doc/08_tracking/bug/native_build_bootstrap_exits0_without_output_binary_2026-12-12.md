# native-build with SIMPLE_BOOTSTRAP=1 exits 0 without writing the output binary

**Filed:** 2026-12-12 (seed redeploy smoke test)
**Status:** open
**Area:** seed native-build driver

A hello-world `native-build -o <out>` run with `SIMPLE_BOOTSTRAP=1` exits with
status 0 but no file exists at `<out>`. Reproduces identically on the previous
seed (sha256 `c51f0410...`, rev `02c60c366cd`) and the redeployed seed (sha256
`54d7f96f...`, rev `2bf12145c3f`), so it predates the redeploy. The log shows a
JIT demotion, a fallback to the interpreter, and `Replace 'interface' with 'trait'`
errors (see `interface_param_name_flagged_as_common_mistake_2026-12-12`).

A build that produced no artifact must fail (non-zero exit with the reason), never
report success. Smoke logs: `/tmp/claude-1000/s/990268352579/scratchpad/sub4seed/`
(scratch, may be gone).
