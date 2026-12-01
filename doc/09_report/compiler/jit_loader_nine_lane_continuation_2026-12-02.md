# Nine-lane JIT/loader continuation

Date: 2026-12-02, Asia/Seoul. Target branch: `release/1.0.0`.
Integration baseline: `12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad`.
Status: **IMPLEMENTATION_DRAFT / TEST_BLOCKED**, not production verification PASS.

The user requested nine parallel lanes. Their isolated, explicitly owned changes were integrated without touching unrelated dirty files in `C:/dev/simple`. The original combined plan remains the full requirement; no native speed win, complete CPU/OS port, real Optimized-tier execution or universal runtime-link/publication result follows from this draft.

| Lane | Concrete result | Remaining gate |
|---|---|---|
| Strict execution | Native-required/conflicting source routes refuse before staging; existing upstream nullable getter preserved; canonical removal adapter and portable child fixtures authored | Source-aligned CLI/ABI execution; canonical help regeneration |
| Inventory membership | One consistent Git query for large family-scoped requests, exact filtering/order, bounded capture, exclusive fixture with Git-local environment refusal | Current-runtime pure/integration execution and cost measurement |
| RC73 diagnosis | Existing decoder registrations distinguished from emitted raw-array indexing; native falsification fixture authored | Exact producer/MIR provenance and actual native reproduction |
| Profile admission | Observations do not set analysis-proof flags; baseline compilation uses original source; unknown analysis denies optimization | Compiler-issued evidence contract, actual provider and updated specs |
| Observer fold | Bounded identity-aware V2 state, raw-clock provenance and Spy projection; legacy compatibility explicitly disclosed | Exact-runtime execution and same-session limits; whole capture-file RSS remains unbounded |
| Loader lifetime | Exact retained owners/keys; unsafe retirement/refree refused; group publication and specific ABI-error behavior addressed | Native lifetime tests, concurrent staging/publication, compatibility mapper and byte budgets |
| Runtime linking | Neutral image projection and private relocation transaction reuse existing encoders; bounded field encoding avoids whole-image copying per relocation | Eight authored scenarios, platform/native/publication qualification and measured complexity benefit |
| Cache reuse | Current MIR already repairs the suspected dictionary-remove route; unnecessary production workaround withdrawn; provider survivor/parity specs authored | Interpreter/native execution; compiler-free first provider and persistent admission remain open |
| CPU/OS matrix | Explicit Unknown ledger; object-to-image identity chain diagnostics; full-row layout admission unavailable | Trusted receipts, authoritative layout adapter and real target runners |

## Runtime and retained outcomes

The retained official RC71 pure-Simple CLI is
`build/jit-loader-evidence/rc71-runtime/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe`,
SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`.
It is an older embedded compiler/interpreter, not the integration source build.
The calibrated inline-source route does not qualify its canonical parent test runner, native execution or these current compiler changes.

New retained diagnostic rows under `build/jit-loader-evidence/parallel-validation/`:

| Row | Actual result |
|---|---|
| `empty-array-diagnostic-1` | Minimal nested-empty return/length reached zero; actual empty planner failed before return, exit 1 |
| `planner-trace-diagnostic-1` | Direct argument cost returned 8; traced loop reached first cost 8 then generic snippet failure, exit 1 |
| `execution-qualification-1` | Reached describe after HIR; no assertion receipt; failed snippet and resource supervisor, observed RSS 2,478,964,736 bytes |
| `canonical-help-write-1` | Closure reached 2,082 modules; supervisor stopped after observed RSS 2,228,469,760 bytes; no written marker/generated identity update |
| `observer-fold-v2-1` | Reached describe after HIR; generic snippet failure and supervisor/natural-exit race; no assertion receipt |

The shared supervisor uses a 180-second/2-GiB guard and preserves raw stdout/stderr and an SDN outcome. A guard can race an already exiting process; `SUPERVISOR_STOP` is not proof that the runtime was still live or that memory caused an earlier snippet failure. These rows are incomplete/failed diagnostics, never passing scenario counts.

Earlier retained results are unchanged, not rerun: strict resolver six scenarios/32 expectations passed; the old environment-owner test failed present-empty handling; the earlier inventory suite completed only its capture-overflow scenario/five expectations before failing. They do not qualify revised fixtures or production routes.

The planner failure has a strong existing-source explanation: RC71 desugars scalar `fixed = fixed + cost` into `fixed.merge(cost)` without the required interpreter owner. Commit `f6d615c52db` and `doc/08_tracking/bug/hir_interp_desugared_merge_unresolved_2026-12-01.md` already address that mechanism upstream. The generic snippet wrapper did not expose the underlying runtime error, so frame corruption or a newly proven current-source regression is not asserted. No grammar workaround or unchanged rerun was used.

A newly inspected retained CI artifact, `15526899176` from run `46699809720`, names an MSVC test runner at source `8131af2a2f263d01a504e2e1f545bb3357f73558`. Its archive contains diagnostics/partial objects and two file-lock probes, no usable test-runner executable. The failed workflow is not runner qualification. No build workflow was dispatched.

## Verification and admission limits

Working-tree direct environment/process owner guard passed. The tracked `doc/06_spec` executable-spec count is zero. Whitespace/source review checks are narrow static evidence only. Revised executable specs and generated manuals, affected core/MCP checks, canonical CLI identity and native/performance gates remain pending a usable identified runtime. Missing or pending manuals are not accepted as generated PASS evidence.

The previous six native-build attempts remain the cap; no new native build or bootstrap attempt ran in this continuation. Two additional monitored attempts were requested asynchronously, and no answer had arrived when this report was written. Preserved caches and failed-run artifacts were not deleted. Static review does not extend the build budget, authenticate receipts or authorize a release tag/publication.

Final scoped Astra source review found no remaining P0/P1 findings in corrected lanes 1, 2, 4, 5, 6, 7 and 9. This is draft-only source review, not runtime/release PASS or formal SPipe admission. Lanes 3 and 8 preserve diagnosis/qualification artifacts without a new production fix. A draft PR is appropriate; merging remains blocked by the verification gates above.
