# FullCLI qualification for the package registry acceptance wave

**Status:** TEST_BLOCKED. Source and qualification recipe only; no new executable acceptance result.

This plan binds TODO items 1–5 and 8 of the package registry remaining acceptance record to their existing production test owners. It does not register new lifecycle states, replace the bootstrap authority, or duplicate the application specs.

## Current producer evidence

At source `512450c35d7de249b681f087af0eab6f804ad1b0`, the canonical Windows local FullCLI pointer `bin/release/current.env` and its triple-specific `simple.exe` are absent. The available standalone tester records a Stage 2 candidate dated November 16, not a source-matched admitted FullCLI.

Hosted Linux LLVM job [143475044360](https://github.com/ormastes/simple/actions/runs/46885338973/job/143475044360) failed its portability guard before compiler production: `FAIL: duplicate-check is not linked into the full CLI`. The exact source moved that command to `optional_tool_dispatch_v1` and the `tools_full` composition contains the in-process dispatcher. The Stage 4 build does not yet select that overlay. The existing strict full CLI essential-tool smoke still invokes the command as an actual native subcommand away from the repository. Keep that gate strict.

The normal Stage 4 build has six roots: CUDA overlay, compiler, app, library, OS and plugin policy. The focused native-build producer admits a maximum of six roots. An additional tools-full root requires a source-authority/composition contract implemented in the producing compiler or an approved combined overlay, with ordered source identity, cache invalidation and rebuilt producer verification. Dropping the OS root is not safe; the recorded preclosed-alias regression demonstrates this. The separate full-cli-source-scope static check still names the historical examples root; reconcile its expected list to the admitted composition only after that composition is implemented. No assertion rewrite alone qualifies the CLI.

The modern duplicate-check system spec now exercises the exact admitted binary via `duplicate-check`, instead of invoking the repository source with a seed fallback. Its three active cases prove duplicate detection, a clean scan and real option rejection. The missing optional-tool refusal must not be misidentified as an option-parse verdict.

## Preconditions and evidence identity

From the exact source checkout, resolve the promoted FullCLI with the existing authority:

```sh
cli=$(sh scripts/bootstrap/promote-stage4-local.shs --resolve cli) || exit 1
test -n "$cli" && test -f "$cli" || exit 1
git rev-parse HEAD
sha256sum "$cli"
export SIMPLE_BINARY="$cli" SIMPLE_BIN="$cli" SIMPLE_LIB=src
```

Record the promotion receipt, producer phase, source revision, executable digest and successful current-runtime smoke together. Preserve the approved runtime bundle identity where the producer requires it. A Stage 2 tester, unattested candidate, historical prerelease or source-script fallback cannot satisfy this FullCLI gate.

## Focused executable acceptance

Run the existing actual scenarios from the matching checkout under the admitted runner. Use separate output/evidence roots per backend and host.

```sh
"$cli" test test/01_unit/app/mcpgdb/gdb_mi_receipts_v1_spec.spl --mode=interpreter --assert-ran
"$cli" test test/01_unit/compiler/backend/linker/coff_link_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts --verbose
"$cli" test test/03_system/app/cli/duplicate_check_contract_spec.spl --mode=interpreter --assert-ran
```

The GDB fixture has four active scenarios. The COFF fixture's weak-fallback scenarios must prove actual REL32 fallback retention, ABSOLUTE suppression, GC/non-GC outcomes and PE import sections; capture the full executed case counts. The duplicate-check contract must detect duplicates, report zero on the clean fixture and reject invalid options with the command's actual usage text. A source-list count or generated manual alone does not establish execution.

Run the maintenance scan for each changed spec and its generated manual with the admitted CLI. Retain actual passed/failed/skipped totals and command exit status. Use the existing native AOT suite wrapper when the external runtime requires explicit ordered providers and receipt-bound runtime identity.

## Affected core and MCP context

```sh
"$cli" check src/compiler
"$cli" check src/lib
"$cli" check src/app/mcp
"$cli" check src/app/simple_lsp_mcp
"$cli" test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter --assert-ran
```

Run the existing required native MCP and LSP build/smoke workflow using exact producer, source and runtime receipts; retain its actual protocol results. Older installed MCP executables do not prove the new source. Record each independent failure rather than substituting a lower-level successful diagnostic.

The native GDB MI lifecycle is owned by `scripts/check/build-phase4-mcpgdb-bundle.py` and `scripts/check/phase4-tool-binary-acceptance.py` (`--kind mcp --profile mcpgdb`). Use the existing bundle builder, with its required pinned compiler SHA, source revision, admitted materialization receipt, target/ABI, independently approved GDB provider paths and hashes, and isolated output root. It already constructs the pinned complete native child environment and invokes the acceptance checker. Verify actual version/configuration results, exact ordered MI receipts, EOF, exit status and owned process cleanup. The unit transcript tests cannot satisfy the actual native lifecycle; a standalone test binary is not the admitted server image.

## Linux package qualification

After the full composition and bootstrap producer gates pass, use the existing protected opt-in workflow `rust-bootstrap-multiplatform.yml` with `native_lane=linux-llvm`, `qualify_package_fs=true`, `diagnose_windows_symlinks=false` and `defer_portability_verdict=false` on release/1.0.0. The workflow records source/workflow SHA, run and attempt, artifact digest, CLI digest and both bounded SSpec verdicts. Do not rerun the unchanged failed source.

Items 1–5 and 8 remain blocked until their own actual receipts pass. No additional hosted run or native execution is claimed by this plan.
