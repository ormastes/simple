# Phase 4 T32 COFF diagnostic dispatch

The T32 tools workflow uses `tool=coff_probe` for the provisional COFF writer
diagnostic. It compiles the probe and executes genuine object fixtures without
capsule admission. This selection does not qualify any release product.

GitHub permits at most 25 `workflow_dispatch` inputs:
[workflow syntax reference](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#onworkflow_dispatchinputs).
Frozen source `20d41bd8e05edbb539b428263f2c4f690defba0b` declared 26. The correction
removes only the diagnostic `coff_probe_only` boolean and adds `coff_probe` to
the existing `tool` choice, reducing the declaration to 25 inputs. All producer
and private GDB identity pins remain separate inputs with their existing checks.

## Migrate a diagnostic request

Replace `coff_probe_only=true` with `tool=coff_probe`. Omit any old
`coff_probe_only=false` field. The removed input has no alias: sending it to the
new workflow is unsupported. Preserve the existing producer identity fields and
their exact values; these examples show only the selector portion of a request.

```sh
# Native MSVC and MSVC-to-MinGW diagnostic rows
gh workflow run t32-tools-build.yml --ref <reviewed-source-ref> -f tool=coff_probe \
  <existing-exact-producer-pin-arguments>

# MSVC-to-MinGW diagnostic row only
gh workflow run t32-tools-build.yml --ref <reviewed-source-ref> -f tool=coff_probe \
  -F cross_only=true <existing-exact-producer-pin-arguments>
```

The matrix tool identity remains `coff-writer-probe`; evidence, build commands,
fixture acceptance, and artifacts keep their existing paths. Do not combine this
selection with `native_msvc_only`, `native_gnu_only`, `gdb_provider_only`,
`missing_inventory_only`, `codec_probe_only`, `backfill_probe_only`,
`ledger_probe_only`, `cache_admission_probe_only`, or `capture_native_crash`.
Those combinations fail before compilation. `cross_only` remains supported.

Ordinary requests keep `tool=all` as the default and retain all existing named
tool selections. `t32_mcp_server` and `mcpgdb` still require
`missing_inventory_only`; their producer and GDB pin requirements remain intact.

## Scoped verification

`python -m unittest discover -s scripts/check -p test_phase4_dispatch_input_limit.py`
checks the input count, migration schema, ordinary and diagnostic row selection,
COFF step/job isolation, all nine mixed-selector refusals, concurrency, and
identity-pin consumers without executing a compiler or native binary.

Bug: `t32_tools_workflow_dispatch_input_overflow_2026_11_30`. Source correction
and these contract checks do not constitute hosted workflow or native acceptance.
