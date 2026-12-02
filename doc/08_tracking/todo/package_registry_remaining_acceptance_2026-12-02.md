# Package registry remaining acceptance and implementation

Date: 2026-12-02. Target: release/1.0.0. Initial exact source: `879f159a34a`.

User bounded this parallel wave to implementation, modern step-based SSpec acceptance, and feasible verification. Verification requiring the absent admitted compiler or exceeding one hour remains in this database with explicit acceptance conditions. The 26 work items include earlier proven closures so the count remains comparable. Source changes, structural checks, generated manuals, native diagnostics and full SSpec receipts are distinct evidence.

Existing canonical design: [registry and package distribution](../../05_design/infra/simple_registry_package_distribution.md). Existing [acceptance ledger](../../03_plan/agent_tasks/simple_registry_package_distribution.md).

## Work items

### 1. (mi-fullcli) Obtain source-matched admitted FullCLI for GDB MI acceptance

- Lane: mi_completion.
- Status: blocked.
- Acceptance/evidence: Resolve admitted current platform CLI; record source, phase, digest and successful self-hosted runtime smoke.
- Dependency: Canonical FullCLI pointer and executable unavailable.

### 2. (mi-spec) Execute strict GDB MI command receipt acceptance scenarios

- Lane: mi_completion.
- Status: blocked.
- Acceptance/evidence: Run test/01_unit/app/mcpgdb/gdb_mi_receipts_v1_spec.spl with --assert-ran; report all four cases; run sspec-maintain scan.
- Dependency: Admitted FullCLI unavailable.

### 3. (mi-context) Execute GDB MI affected core and MCP LSP context checks

- Lane: mi_completion.
- Status: blocked.
- Acceptance/evidence: Run compiler, lib, MCP, LSP check, MCP stdio integration, and required native smoke; retain exit codes and exact artifact identities.
- Dependency: Admitted FullCLI unavailable.

### 4. (mi-native) Qualify actual native GDB MI lifecycle

- Lane: mi_completion.
- Status: blocked.
- Acceptance/evidence: Run rebuilt MCPGDB lifecycle with real version/configuration/exit receipts, EOF, process exit and owned cleanup. PR #13520 merged; runtime remains pending.
- Dependency: Pinned producer and qualified provider required.

### 5. (coff-spec) Execute COFF weak fallback acceptance cases on admitted FullCLI

- Lane: coff_completion.
- Status: blocked.
- Acceptance/evidence: Run test/01_unit/compiler/backend/linker/coff_link_spec.spl --assert-ran; prove REL32 fallback, ABSOLUTE pruning, GC/non-GC output and PE sections.
- Dependency: Canonical FullCLI unavailable.

### 6. (coff-review) Land and review COFF weak fallback production correction

- Lane: coff_completion.
- Status: closed.
- Acceptance/evidence: PR #13539 merged at 33a52940c378, head 9b92b7c7d23b; files matched initial release pin and structural gate passed. Execution tracked separately.

### 7. (linux-legacy) Retire legacy conflicting workflows while retaining Linux path normalization

- Lane: linux_completion.
- Status: closed.
- Acceptance/evidence: Release source 91829fc9b71 has retired both legacy files and preserved scoped Linux path normalization in linux-selfhosted-runtime-smoke.yml.

### 8. (linux-compiler) Produce qualified Linux LLVM FullCLI for package filesystem tests

- Lane: linux_completion.
- Status: blocked.
- Acceptance/evidence: Run rust-bootstrap-multiplatform with linux-llvm and qualify_package_fs=true from exact release SHA; record portability, producer and runtime evidence.
- Dependency: Hosted producer has not supplied qualified FullCLI.

### 9. (linux-update) Execute Git update recovery filesystem SSpec on Linux

- Lane: linux_completion.
- Status: blocked.
- Acceptance/evidence: Run test/01_unit/app/pkg/git_update_transaction_spec.spl --mode=interpreter --assert-ran; verify physical recovery before and after commit.
- Dependency: Admitted Linux FullCLI unavailable.

### 10. (linux-publication) Execute local registry publication filesystem SSpec on Linux

- Lane: linux_completion.
- Status: blocked.
- Acceptance/evidence: Run test/01_unit/app/pkg/registry_local_publication_spec.spl --mode=interpreter --assert-ran; verify monotonic CAS, old snapshot retention and stale approval refusal.
- Dependency: Admitted Linux FullCLI unavailable.

### 11. (manual-standard) Execute seven package manager manual scenarios

- Lane: manual_completion.
- Status: blocked.
- Acceptance/evidence: Run test/03_system/app/pkg/feature/package_manager_manual_spec.spl --assert-ran with qualified CLI; report seven actual scenarios; scan matching generated manual.
- Dependency: Canonical FullCLI unavailable; prior runner timed out.

### 12. (manual-offline) Execute signed offline package manager manual scenario

- Lane: manual_completion.
- Status: blocked.
- Acceptance/evidence: Run test/03_system/app/pkg/feature/package_manager_signed_offline_manual_spec.spl --assert-ran with its signed fixture; report scenario evidence and mirror scan.
- Dependency: Source-matched Windows AOT FullCLI and fixture needed.

### 13. (hosted-origin) Configure approved trusted HTTPS registry origin

- Lane: hosted_completion.
- Status: blocked.
- Acceptance/evidence: Bind explicit origin and role keys to approved registry identity; verify response MIME, framing, trust and exact routes without guessed provider defaults.
- Dependency: No authorized live catalog origin or provider writer configured.

### 14. (hosted-writer) Connect verified immutable snapshot dependencies to publisher activation

- Lane: hosted_completion.
- Status: blocked.
- Acceptance/evidence: Use existing signed plan and writer lock/CAS. Verify immutable bytes at explicit trusted endpoint before pointer transition; recheck approval expiry and current head.

### 15. (hosted-pointer) Verify exact hosted snapshot pointer after activation

- Lane: hosted_completion.
- Status: blocked.
- Acceptance/evidence: Verify expected snapshot body and detached signature, reject stale/digest-mismatched pointer, preserve client rollback state; test exact production parser.

### 16. (hosted-admission) Qualify publisher registration release admission and moderation

- Lane: hosted_completion.
- Status: open.
- Acceptance/evidence: Complete authenticated admission status and signed policy chain; test identity ownership, replay, digest denies and known bans for locked/cached installs.

### 17. (hosted-live) Qualify actual live publication and installation on approved HTTPS origin

- Lane: hosted_completion.
- Status: blocked.
- Acceptance/evidence: Verify exact admitted bytes and metadata over live TLS; run bounded register/publish/status/install and moderation acceptance before enabling public install.
- Dependency: Origin and authorized writer required.

### 18. (windows-evidence) Record typed Windows preflight positive archive qualification evidence

- Lane: release_completion.
- Status: closed.
- Acceptance/evidence: Retained native replay build_exit 0 runtime_exit 0; typed budget cases and persisted valid ZIP / same-length archive change / extracted change checks passed. Binary SHA-256 bb8ac0c4cf43b7499156928b4c1a77a0b6c9bd7cb4b83dd43e073049cf25808e. This is a direct diagnostic, not full SSpec or promotion.

### 19. (release-acquisition) Implement authenticated artifact acquisition bound to approved provider identity

- Lane: release_completion.
- Status: open.
- Acceptance/evidence: Reuse trusted approved repository/workflow/run/attempt/artifact and expected digest/size; reject mismatched provider metadata; stream exact bytes into private staging.

### 20. (release-extraction) Implement bounded safe extraction for the acquired archive envelope

- Lane: release_completion.
- Status: open.
- Acceptance/evidence: Use retained verified archive and exact flat expected members, reject duplicates/special entries/size violations, verify output identities without partial activation.

### 21. (release-promotion) Qualify exact-byte candidate-to-release promotion

- Lane: release_completion.
- Status: open.
- Acceptance/evidence: Exercise actual immutable admitted Windows and required platform receipts, staged remote identity and byte preservation; no release tag or publish during fixture qualification.

### 22. (resolver) Complete transitive registry constraint and graph-lock correctness

- Lane: resolver_perf_completion.
- Status: open.
- Acceptance/evidence: Run actual graph/constraint/target/lock fixtures including conflict, cycles, prerelease, frozen replay and deterministic resolution; never admit un-lockable descriptor.

### 23. (durable-store) Complete crash-consistent durable package store and concurrent writers

- Lane: store_completion.
- Status: open.
- Acceptance/evidence: Test journal recovery and cooperating writers; durable generations survive cache GC; unchanged install, cancellation and concurrency preserve exact committed state.

### 24. (streaming) Complete exact binary streaming and archive compatibility

- Lane: stream_completion.
- Status: open.
- Acceptance/evidence: Verify length/digest and positional I/O, short reads and EOF; independent archive interoperability, bounded streaming, headers, supported path/codec profiles and safe failure.

### 25. (platforms) Qualify supported host target ABI and payload relocation contracts

- Lane: platform_completion.
- Status: open.
- Acceptance/evidence: Execute selected platform and runtime closure cases on admitted Windows/Linux/macOS support matrix; distinguish host, ABI, CPU and actual evidence.

### 26. (performance) Complete package performance work bound and measured workload matrix

- Lane: benchmark_completion.
- Status: open.
- Acceptance/evidence: Verify no-op and warm prepared-store work bounds, instrument stage counts, repeat comparable signed fixtures for conflict/fanout/memory/concurrency/large payload; record raw measurements without extrapolation.

## Parallel wave implementation evidence

- GDB MI: four existing scenarios now contain seven explicit steps; generated manual has zero stubs. Source #13520 is merged. FullCLI scenario and full native lifecycle remain acceptance gates.
- COFF: #13539 merged with both weak fallback paths. Seven additional steps expose two existing REL32/ABSOLUTE cases without changing assertions. Native linker execution remains deferred.
- Linux: both restored legacy workflows were already retired at the initial release pin. Six existing filesystem scenarios now contain 15 steps, with two generated manuals and zero stubs. The Linux producer and the two original focused test commands are still required.
- Package manuals: all eight existing scenarios and 23 steps matched their manuals. The test plan records the exact native invocation with `--native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts`. For the signed scenario provide the fresh pinned fixture through `SIMPLE_PKG_SIGNED_FIXTURE_ROOT`.
- Hosted catalog: the new read-only post-activation verifier checks exact served bytes, the expected detached signature and a second pointer read under a shared monotonic deadline. Seven active SSpec scenarios and a generated manual cover its contract. The protected hosted writer connects both readback phases; the operator must provision its approved endpoint and serving-root mapping. Native and live HTTPS execution remain deferred.
- Windows release: the earlier native persisted archive diagnostic passed. The new provider metadata helper validates bounded typed run and artifact records against approved coordinates. Three active SSpec scenarios and a generated manual include matching and refusing fixture records. The provider's authentication, attempt-to-artifact provenance, bounded extraction and actual promotion remain distinct implementation requirements.
- Resolver: canonicalize exact repeated active dependency edges after validating the raw signed declarations, in both solving and frozen replay. Distinct constraints, source edges and signed sidecar identity remain intact. Four new step scenarios cover lock encodability, replay and ambiguity cases; the generated mirror has 22 active scenarios. Execute `test/01_unit/app/pkg/registry_graph_resolver_spec.spl --mode=interpreter --assert-ran`; additionally qualify signed frozen replay end to end.
- Durable store: workspace mutation paths refuse an unresolved Git update journal under the existing writer lock. The modern physical fixtures cover unchanged manifest, lock, payload and journal bytes, relative legacy paths and retry. Run `test/01_unit/app/pkg/add_transaction_spec.spl --assert-ran` on admitted Windows/Linux; run the Git transaction spec on Linux. Automatic recovery orchestration and concurrent GC still require work.
- Streaming: the shared retained positional reader now completes positive partial reads without advancing the cursor and refuses truncation; fixed-chunk package consumers reuse it. Run `test/02_integration/app/retained_file_owner_it_spec.spl` and affected package pack/readback/install/publish specs with `--assert-ran`, including short-native-read fault injection. Full streaming interoperability remains separate.
- Platforms: three step scenarios cover seven synthetic platform variants, exact artifact identity, ABI/libc refusal and actual provider information. Execute `test/01_unit/app/pkg/platform_archive_selection_spec.spl --mode=interpreter --assert-ran` on qualified native targets. Binary installation, dynamic-loader, DLL, relocation and platform support acceptance are still required.
- Performance: the strengthened benchmark observes committed file identities, sizes, modification times and hashes around each warm replay and verifies the pointer and receipt. Compiler-independent self-check and a retained six-file native installation observation passed. Re-run the seven-trial harness on a qualified current binary; no new native timing or unmeasured stage counters are claimed.
- Hosted writer integration now uses a private approval receipt bound to the exact HTTPS origin, provider profile and timeout; the protected Linux writer verifies immutable bytes before its final authorization/CAS and checks the served pointer afterward. Items 14–15 defer executable verification to an admitted Linux CLI and independently approved serving origin mapping. The local-only approval route remains separate and cannot authorize hosted publication.
- Explicit `simple pkg recover [--json]` uses the existing workspace writer lock and exact journal witness, with no new storage authority. Its physical SSpec covers no-pending and malformed journal refusal, conflicting lock bytes, and both recovery outcomes. The combined Git recovery and hosted publication SSpec manuals were regenerated from the merged sources with zero stubs.
- Independent integration review found a Windows native-backslash lock path could resolve the wrong journal parent. The guard now normalizes separators only on Windows; physical acceptance cases preserve literal POSIX backslashes and distinguish the target workspace from CWD. The regenerated add transaction manual has eight cases and zero stubs. Its runtime remains deferred.
- The current shared ZIP readers both require whole-archive input and cannot safely qualify a retained 16 GiB transport envelope. The release design specifies the required strict 64-bit retained-range inventory, ZIP64 capability limits, member bounds, local/central agreement and exact allowlist tests. Safe extraction implementation remains open.

The generated SSpec manuals were reviewed where the retained native generator was available. Each changed SSpec and mirror requires its applicable maintenance scan with the admitted CLI, and executable results must include actual passed, failed and skipped counts. No whole-platform release qualification or public registry deployment is claimed.
