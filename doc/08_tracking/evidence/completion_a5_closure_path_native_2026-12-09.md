# A5 bug closure evidence path gate: scoped native receipt

CU-015 shared CLI/MCP lexical gate checks each reproducer and prevention spelling before comparing their distinctness and supplied existence flags. The change rejects rooted/drive, alternate-separator, dot aliases and selected control spellings. It does not resolve files, grant authority or qualify the full BugDB snapshot closure workflow. The existing higher-level closure gate remains responsible for exact current evidence.

Actual standalone native diagnostic:

- Source `4a4437dc1aefde40db6a6c515dee45b8bd290612`; entry `test/fixtures/bug/closure_path_native/main.spl`. Production owner `src/lib/nogc_sync_mut/database/bug_close_gate.spl` and tests are byte-identical in rebased tree `4c0e789338f`.
- Producer: admitted attempt-six Stage 2 SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`, not an installed SDK qualification.
- Command: `native-build --source src/lib --entry test/fixtures/bug/closure_path_native/main.spl --entry-closure --runtime-bundle core-c-bootstrap --threads 2`, then execute the artifact. Build and run exit 0.
- Binary SHA-256 `45c0b6ec76d07368aa52fecfb55c33ff02bce8b71a1c840ba3d0e31401d77591`; build log `b126dd2aa156f3000757a933019bb2d7ac7df7efcec6931cb45fc832829032c2`; run log `dfb5726d30d68ca655b4ce767ed2afd5a366de4f2b2d47d6422f0a00acfc9856`.
- Executed assertions: nine rejected lexical forms in both evidence positions, valid distinct nested path with embedded space, identical path rejection, and absent evidence rejection (21 checks). Output `PASS closure path gate: rooted/alias/control rejection, distinct evidence, existence check`.

The canonical SSpec `test/01_unit/app/bug_resolve/bug_close_gate_spec.spl` contains matching lexical regressions. Its installed runner execution, actual snapshot/linked test evidence, offline identity settlement and web/CLI parity remain open. No filesystem paths were opened by this diagnostic.
