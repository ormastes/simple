# Native validated UTF-8 empty text materialization

**Observed:** exact A5 source `a8a1c0d0fc469ed52522bf74d4daf7a7d2f2c878` built successfully with the admitted Stage 2 compiler, but its first process stopped at 34: `CREATE_SEAL_ERROR=utf8: runtime failed to materialize validated text`. The prior fixture at `56359b49933` had panicked on unwrapping that error. No projection was reopened.

The retained diagnostic executable in `/home/yoon/dev/simple-completion-a5-identity-reopen-native-diagnostic` was observed under GDB in a separate private synthetic fixture directory. At the final `rt_bytes_to_text` call from `validated_utf8_bytes_to_text_located_v1`, the tagged input resolved to a generic array of length **0** (flags 0). Earlier calls with nonempty lengths succeeded, including normalization calls. The empty conversion produced the owner-level materialization error. Logs: `gdb.log`, `gdb-array.log`, `start.log`, exit records and executable identity.

A zero-length UTF-8 buffer is valid and represents present empty text, including the initial SCV patch's empty base revision. The shared validated conversion owner returns `Ok("")` directly for the empty buffer; nonempty strict byte validation and nullable native-materialization failure remain unchanged. The general native nullable empty representation deserves separate ABI investigation; this does not redefine an absent nonempty result as an empty string. The regression tests both direct owners, valid nonempty and malformed bytes, followed by the A5 sealed patch fixture. Fresh execution was outstanding at this initial diagnosis; the later receipt follows below.

## Repaired native and baseline-control receipt

Exact repaired source `ee2ba63f23a9df036319de4273bb08b9d3875287`; admitted Stage 2 compiler SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`; executable SHA-256 `b4559f43a06cb0dbc73603bbf45dd0e031184775c30d877552e03a2a470ea6b5`. Native Linux entry-closure build and two separate processes exit **0/0/0**. The first process verifies empty/ASCII/malformed UTF-8, seals the provisional creation, writes the exact row and identity projections; the second reopens them, checks idempotent allocation and next sequence, nested alias resolution, unchanged original envelope digest, and rejects wrong-epoch raw envelope and resolver operations at their respective boundaries. Retained output: `PASS provisional creation and exact identity projection`; `PASS reopen, idempotent alias, next sequence, nested reference resolution and wrong epoch refusal`. Logs: `/home/yoon/dev/simple-completion-a5-identity-reopen-native-empty-fix`.

The required broad core checks were also attempted on this source and the pre-fix control `a8a1c0d0fc469ed52522bf74d4daf7a7d2f2c878` with the same admitted compiler. Both sets exited 1 for every target; selected root-diagnostic multisets (`[ERROR]   `, `HIR lowering error`, `Module surface extraction error`, and final error summary lines) matched after replacing only the frozen snapshot's 64-hex ID. No difference in diagnostic counts or text remained.

| Target | Pre-fix and repaired exit | Reported errors (both) | Selected diagnostic lines (both) |
|---|---:|---:|---:|
| `check src/compiler` | 1 | 9 | 15 |
| `check src/lib` | 1 | 64 | 113 |
| `check src/app/mcp` | 1 | 709 | 1428 |
| `check src/app/simple_lsp_mcp` | 1 | 247 | 499 |

The MCP stdio integration invocation exited 2 with `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`; no integration assertion ran. Control and repaired logs: `/home/yoon/dev/simple-completion-a5-utf8-core-baseline` and `/home/yoon/dev/simple-completion-a5-utf8-core-gates`. This proves the selected broad failures are unchanged by the body-only fix, **not** that the core checks pass. The local projection test is not authenticated BugDB settlement or an installed SDK, and the full release gate remains unqualified.
