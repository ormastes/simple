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
- Acceptance/evidence: Run test/03_system/app/pkg/feature/fixtures/package_manager_signed_offline_manual_spec.spl --assert-ran with its signed fixture; report scenario evidence and mirror scan.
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

## Second parallel implementation wave

Initial current release pin: `3ad4f133cd7`. The 23 remaining rows retain their lifecycle states until their complete acceptance criteria are evidenced. New work focuses on production invariants and executable modern SSpec scenarios; source changes are eligible for reviewed landing with the user's deferred-verification policy.

- Items 1–5 and 8: the canonical admitted FullCLI is still unavailable. Hosted Linux run 46885338973 at source `512450c35d7` refused the absent full-CLI duplicate-check subcommand. The existing six-root focused capsule limit prevents adding the seventh full-tools source overlay from the scripts alone. Preserve the guard and qualify the full-tools composition/producer first. The duplicate-check SSpec now calls the actual admitted FullCLI subcommand; generated COFF and CLI manuals have 45 and three active cases with zero stubs. The [qualification plan](../../03_plan/sys_test/package_qualification_fullcli.md) records the exact commands and runtime lineage for these items. Do not substitute a seed, source-script fallback or unadmitted tool.
- Items 9–12: local publication now has an additional real expired/not-yet-valid private approval scenario. Both exact approval receipts remain unchanged and neither immutable objects, activation receipt nor snapshot may appear. Execute four Git recovery cases and five local publication cases through the existing Linux LLVM opt-in workflow; retain actual counts and per-spec 480-second verdicts. The regular/signed package manuals still require seven and one actual scenarios respectively.
- Items 13–17: the protected hosted writer and its independent origin-bound approval remain the caller. Moderation now uses one shared typed denial-list validator in policy decoding, export and release admission. Two new acceptance cases exercise exact validated records and refusal of malformed or duplicate denials. Run `test/01_unit/app/pkg/registry_snapshot_export_spec.spl` and `registry_release_admission_spec.spl` with `--assert-ran`. The new opt-in `test/03_system/app/pkg/feature/fixtures/package_manager_live_https_manual_spec.spl` executes the actual normal HTTPS CLI twice against an independently approved non-loopback binding, compares exact installed bytes and signed digests, and retains the unchanged active pointer; its [fixture and native command](../../03_plan/sys_test/package_live_https_acceptance_2026-12-02.md) require approved origin, an independent `SIMPLE_PKG_LIVE_EXPECTED_SHA256` pin and Windows AOT. The explicit fixture path excludes it from broad discovery. No live request was made. Durable authenticated publisher ownership, actual provider mapping and remote publication remain unresolved.
- Item 19: the archived provider preflight now builds exact fixed-authority run/attempt/artifact GET coordinates and verifies retained ZIP length and SHA-256 under the approved pins. The actual authenticated transport, attempt-specific provenance, redirect and private-spool ownership remain open. The exact shared transport currently offers bearer POST and public GET only; a scoped authenticated bounded JSON GET with provider credential authority is a required next owner. Execute `test/01_unit/app/release/archived_candidate_preflight_spec.spl --mode=interpreter --assert-ran`; the independent stored ZIP fixture's exact digest and contents were verified with an external oracle.
- Item 20: the existing ZIP reader now exposes strict retained-handle flat ZIP32 inventory for contiguous STORE entries, using an exact reviewed ASCII name list, bounded metadata, regular file attributes and checked local/central ranges. A second read-only API verifies all payload CRCs using bounded 64 KiB exact reads and the shared IEEE CRC-32 owner, preserving cursor and rejecting same-length changed data. Unsupported ZIP64, DEFLATE, descriptors, comments and extra records refuse explicitly. Four physical scenarios and their generated manual are authored; independent Python ZIP validation passed for DOS/Unix, empty and multi-chunk fixtures including corruption refusal. Run `test/01_unit/lib/nogc_sync_mut/archive/retained_zip_inventory_spec.spl --mode=interpreter --assert-ran` on admitted Windows/Linux. Actual hosted ZIP profiles, authenticated whole-archive identity, private exclusive extraction and acquisition coupling remain open; read-only inventory and CRC do not permit activation.
- Item 21: the Windows packaged-artifact preflight produces typed ordered promotion evidence, and independent staging verification repeats the persisted-admission and physical byte checks. The new physical fixture covers exact staged bytes, stale or missing admission, incomplete evidence and same-length substitution. Run `test/02_integration/app/release/windows_local_artifacts_it_spec.spl --mode=interpreter --assert-ran`; actual protected retention/promotion and the acquisition/extraction chain are still required.
- Item 22: the canonical lock owner enforces a single target host/profile/package epoch, active host edges and explicit compiler phase requirements. Two new cases cover valid roundtrip and refusal paths. Run the graph-resolver SSpec and signed frozen replay integration on an admitted FullCLI. Complete SemVer solver preference/constraint and deterministic-response qualification remain open.
- Item 23: both leaf and graph no-op exits recheck the exact active pointer digest; graph classification binds its observations to the same witness. POSIX paths retain literal backslashes. Three physical cases cover missing, malformed or changed pointers, leaf-to-graph replacement, and a distinct literal parent. Run `test/01_unit/app/pkg/archive_active_state_spec.spl --assert-ran` and real signed concurrent replay; shared-store lease/GC qualification remains open.
- Item 24: buffered and incremental writers share the canonical regular-member layout validator. The independent review found that applying new layout rules to v1 readers would reject previously packable archives; both readers now preserve their established v1 acceptance behavior. Actual low-level gzip/USTAR fixtures cover historical noncanonical payload order, descriptor mode and ordinary metadata payload through the original reader paths, alongside new-writer refusal cases. Run the archive stream and writer specs plus publish/offline integration with `--assert-ran`; full PAX, broader codec and pooled/resumable transport remain open.
- Item 25: host evidence now admits exact C/Rust provider architecture and platform vocabulary. Four SSpec scenarios include 20 valid synthetic wire combinations and nine malformed/contradictory refusals. The independent source comparison matched both providers. The new opt-in `test/03_system/app/pkg/feature/fixtures/package_native_closure_spec.spl` checks independent input digests, exact five installed Windows compiler, metadata and notice members, installed compiler version and actual Git-tracked Hello. Its independent closure fixture self-check passed; the [native acceptance plan](../../03_plan/sys_test/package_native_closure.md) specifies the exact command and expected fixture. The explicit fixture path excludes it from broad discovery. Both cases remain unexecuted pending admitted FullCLI; the native platform support, other product and relocation matrix still requires qualification.
- Item 26: the benchmark independently inventories and hashes every measured committed cold generation, retains warm invariants, and enforces an explicit monotonic workload deadline. Compiler-independent self-check and independent validation of nine previously retained installations passed. Re-run the seven-trial fixture on an admitted current binary; internal stage counters, RSS/network/decode counters and the broader matrix remain unimplemented.

The earlier #13711 structural failure included the stale shared TODO seal and an optional-value nil ratchet in hosted readback. This wave repairs both via the canonical resealing owner and explicit option matching. Previously inherited three host-script offenders were already repaired upstream; the two subsequently detected WM evidence script offenders now use the shared host abstraction. The full script gate and its independent host ABI fixture checks passed in that lane. No runtime or publication result is inferred from these static gates.

## Third parallel implementation wave

Release base `d368380e638`. The 26 existing acceptance rows retain 3 closed, 14 blocked and 9 open. This wave implements independent source slices, not completed acceptance gates.

- Items 1?5, 8?12: hosted Linux LLVM run 46924926925 (job 143617078744) failed because duplicate-check is not linked into FullCLI. No canonical admitted FullCLI is available; six-root composition remains unresolved. Keep all executable qualification deferred.
- Item 16: admission and export reject different publisher identities across versions of one package. Explicit authorized ownership transfer, durable registration and real CLI qualification remain.
- Item 19: fixed candidate-scoped metadata HTTPS targets and bounded JSON response acceptance; no live requests or credentials. Scoped authenticated transport and provider provenance remain.
- Item 20: retained STORE ZIP32 verification binds exact archive SHA-256/size and member CRC/SHA-256 in bounded reads; no extraction writes. Exclusive staging, cleanup and broader ZIP profiles remain.
- Item 21: selected promotion files can be opened and digest verified on retained handles with admission recheck. Actual batch publisher integration remains.
- Item 22: exact compatible prior-lock preferences are implemented in solver/planner. Existing CLI lock replay is immutable; a separate preference input/output contract is needed before exposing soft preferences there.
- Item 23: exact hashed durable generation slot ownership is checked at activation and no-op. Store lease/GC and concurrent recovery remain.
- Item 24: opt-in bounded RFC1952 optional header profile, strict canonical default unchanged. Full PAX, additional codecs and pooled/resumable transport remain.
- Item 25: opt-in Linux GNU native package closure spec and independent byte/ELF/Hello oracle added alongside Windows. Both actual platform executions require admitted binaries.
- Item 26: opt-in monotonic planning/apply timing and benchmark distributions; failures do not fabricate measurements. Actual native timing and stage counters remain.

Modern SSpec scenarios and mirrored manuals accompany the implementation slices. Independent Python fixture oracles and lane static guards passed; execute the changed SSpecs, maintenance scans and affected core/MCP/package checks when a source-matched admitted FullCLI exists. No hosted publication, release promotion, live request or native measurement is claimed.

## Fourth parallel implementation wave

Release integration base `09ea1b18139`. Implementation slices and verification readiness are tracked separately: blocked acceptance is not closed, and unfinished broad implementation gates remain open.

- Items 2 and 4: bounded MI delivery, actual receipt chronology and lifecycle deadline; five unit and three integration modern SSpec cases. Four independent oracle tests passed. Execute the pinned native GDB receipt bundle and affected compiler/MCP context after FullCLI admission.
- Item 5: 46 COFF scenarios include emitted CALL target decoding for weak/strong symbol selection with or without GC and no operand modification from padding; native execution deferred.
- Items 9 and 10: exact canonical Git recovery roots and distinct retained local publication directory identities. Execute five recovery and six publication cases with admitted Linux FullCLI.
- Items 11 and 12: standard manual persisted retry bytes and no-replace verification; signed offline manual moved to explicit fixtures path with independently pinned expected metadata and installed byte evidence. Run seven standard and one signed offline scenarios and maintenance scan.
- Items 13?15 and 17: complete hosted serving route preflight before immutable writes/readback; independent operator-approved origin and actual native pre/post activation and live proof remain mandatory.
- Item 16: authenticated preflight-derived catalog successor plan with exact idempotent replay and unsigned snapshot integration. Durable writer and authenticated registration remain.
- Item 19: independently pinned producer summary binds exact attempt and artifact to retained bytes; authenticated acquisition/provider evidence still required.
- Item 20: bounded retained staged-member readback matches independently bound member receipt; exclusive extraction and rollback still required.
- Item 21: exact complete ten-file retained promotion batch; real protected publisher integration remains.
- Item 22: explicit prior preference lock and new immutable output lock; frozen replay semantics preserved. Native signed preference and graph replay remain.
- Item 23: active graph roots reported only after physical member hashes and pointer recheck. No deletion authority; lease/GC implementation remains.
- Item 24: bounded read-only local PAX path/size metadata parser; strict USTAR unchanged. Framing/member association and transport remain.

The modern unit/integration scenarios and mirrored manuals are authored; static and independent fixture checks are not native qualification. No public registry mutation, release tag or production publication is claimed.

- Items 1, 3 and 8: the implicit exact FullCLI entry now includes mandatory tools_full provider selection; slim and explicit-source behavior unchanged. Phase C checks the real linked duplicate-check help before command-owner receipt, with four passing independent shell fixtures. Four modern source-selection cases and generated manuals cover implicit and explicit seven-root Stage4 ordinary native builds while preserving the focused six-root guard. Stage4 link receipt is bound to exact journal and executable; direct wrapper fixture passed. Actual Linux matrix, producer and affected context verification remain deferred.
- Item 25: opt-in Apple Silicon native Mach-O, codesign and exact active closure/Hello SSpec alongside Windows/Linux. Header oracle and wrong-host refusal passed independently; actual macOS acceptance unrun and blocked on Darwin retained file metadata provider support for streaming-stored archives.
- Item 26: opt-in retained Windows process handle CPU, peak working-set and I/O metrics for controlled benchmark, cold/warm distributions. Independent measurement self-check and benchmark self-check passed; actual native workload and package-internal counters remain.

## Fifth parallel implementation wave

Release integration base `d0d08166722`. Existing 26 acceptance states remain unchanged while the implementation slices below advance. A canonical source-matched FullCLI activation pointer is still absent.

- Item 16: expose exact canonical catalog CAS persistence bytes and isolate every catalog row to the selected registry. Protected source-ledger conditional commit sharing namespace and policy authority is missing; do not substitute a separate snapshot or client-state lock.
- Item 19: configured nonsecret credential slot binds exact candidate, dial authority and fixed HTTPS metadata routes; bounded framed response pairing feeds the existing strict metadata parser. Independently approved credential resolution, authenticated transport and private spool remain. No live requests or real credentials.
- Item 21: separate release session target and Windows artifact target, reject duplicate/missing target claims, and route protected local preflight through the retained ten-file batch. Actual protected draft publication and admitted platform execution remain.
- Item 22: impossible >128-node branch is a local conflict; solver can select another compatible release while preserving hard work bounds. Modern fixture covers both fallback and exact-limit refusal; native replay and broader solver qualification remain.
- Item 23: verified active and immediately preceding rollback leaf/graph roots, bound to exact pointer and physical member bytes. No reclamation authority; preparation leases and GC remain.
- Item 24: opt-in local PAX framing, exact following regular-member override and resolved path uniqueness, strict canonical USTAR unchanged. Independent tar oracle passed; UTF-8 and broader PAX, codecs and transport remain.

Modern SSpec tests and generated mirrors accompany these slices. Native execution awaits an admitted runtime. No release publication, deployment, or activation of untrusted bytes is claimed.

- Item 20: read-only approved flat staging member batch verification against exact digest receipts with no-follow handles and fail-closed bounds. Actual exclusive writes, complete staging inventory and rollback remain.
- Item 25: native Darwin AOT rooted readonly retained file open and SDK-backed descriptor metadata recheck, with physical opt-in SSpec. Actual Darwin native verification and direct path write/spool provider remain; macOS streaming closure still blocked.
- Item 26: optional successful apply-stage completion and staged member counts; benchmark independently verifies cold work and zero warm staging work. Python self-check passed; admitted native execution and finer physical counters remain.

## Sixth parallel implementation wave (Goal-B Batch B1-5, 2026-12-07)

Executed on Linux ARM64 (`aarch64-unknown-linux-gnu`) using seed T0/SSpec (`bin/local/simple` with `SIMPLE_LIB=src`) and Stage-3 `native-build` (`bin/simple`).

- Item 16 (`#778`, `hosted-admission`): Fixed `registration_spec.spl` empty `env_get("TEMP")` handling and exported `github_registration_identity_v1` for ownership/admin/public-repo/namespace unit tests (7/7 PASS). Implemented `commit_release_admission_catalog_cas_v1` in `src/app/pkg/registry_release_admission.spl` using exclusive `file_lock`, base catalog SHA-256/byte verification, `file_atomic_write_bytes_durable`, readback recheck, and zero-write idempotent replay; fixed the foreign-registry fixture in `registry_release_admission_spec.spl` (17/17 PASS). `registry_snapshot_export_spec.spl` (9/9 PASS) and `register_cli_spec.spl` (5/5 PASS) passed. Live GitHub OAuth registration and signed policy chain on an approved hosted TLS origin remain blocked on external credentials and `#775`/`#779`.
- Item 19 (`#781`, `release-acquisition`): Fixed Simple string-literal `}}` brace interpolation in `archived_candidate_preflight_spec.spl` and implemented `spool_archived_candidate_artifact_v1` in `src/app/release/archived_candidate_preflight.spl` (framed metadata + summary validation before `RetainedFile` private spool write, sync, rooted readback SHA-256 verification, and cleanup on mismatch). Verified `archived_candidate_preflight_spec.spl` (11/11 PASS) and `registry_github_artifact_spec.spl` (3/3 PASS). Live credential-owning authenticated GitHub Actions GET remains blocked on runner credentials.
- Item 20 (`#782`, `release-extraction`): Implemented `extract_retained_flat_zip_to_private_stage` in `src/lib/nogc_sync_mut/archive/zip_reader.spl` (pre-write archive SHA-256/inventory/CRC binding, 64 KiB chunked streaming to exclusive `RetainedFile` targets under `secure_temp_dir`, readback + `dir_list` complete inventory check, and full stage rollback on any failure). Verified `retained_zip_inventory_spec.spl` (10/10 PASS). DEFLATE/ZIP64 candidate envelopes and live acquisition coupling remain open.
- Item 21 (`#783`, `release-promotion`): Verified `windows_package_artifacts_spec.spl` (7/7 PASS), `windows_local_artifacts_spec.spl` (6/6 PASS), and `windows_local_artifacts_it_spec.spl` (6/6 PASS) on seed T0/SSpec. Remote GitHub Release draft publication and native Windows CI runner evidence remain blocked on external Windows host and release credentials.
- Item 22 (`#784`, `resolver`): Fixed `registry_graph_resolver.spl` `match`/`continue` interpreter nil assignment bug; verified `registry_graph_resolver_spec.spl` (33/33 PASS), `lock_replay_spec.spl` (16/16 PASS), `requires_range_spec.spl` (16/16 PASS), and `offline_frozen_diamond_drill_spec.spl` (5/5 PASS with `SIMPLE_BINARY`). Broader SemVer update solver preferences and admitted FullCLI native replay remain open.
- Item 23 (`#785`, `durable-store`): Fixed `install.spl` `_prepare_added_view_attempt` relative-parent canonicalization before `path_entry_present` (`add_transaction_spec.spl` 7/7 PASS) and exported `scalar_bytes_equal`/`simd_bytes_equal`/`simd_find_byte` in `simd_scan.spl` (`git_update_transaction_spec.spl` 5/5 PASS). Implemented `acquire_package_preparation_lease_v1`, `release_package_preparation_lease_v1`, and crash-consistent `gc_unreferenced_package_generations_v1` in `src/app/pkg/archive_active_state.spl` preserving active, rollback, and actively leased generations (`archive_active_state_spec.spl` 5/5 PASS, `registry_generation_slot_spec.spl` 3/3 PASS). Multi-process concurrent GC soak and Windows/FullCLI qualification remain open.
- Item 24 (`#786`, `streaming`): Implemented opt-in UTF-8 PAX metadata path decoding (`pax_local_metadata_utf8_v1`) in `src/lib/common/archive/pax_local.spl` while keeping strict ASCII default; verified `archive_local_pax_spec.spl` (4/4 PASS), `archive_local_pax_framing_spec.spl` (5/5 PASS), `archive_optional_gzip_header_spec.spl` (3/3 PASS), `archive_stream_spec.spl` (9/9 PASS), `archive_stream_writer_spec.spl` (2/2 PASS), `retained_file_owner_it_spec.spl` (5/5 PASS), and `registry_offline_stream_spec.spl` (3/3 PASS). Broader PAX keys, additional codecs, and pooled/resumable transport remain open.
- Item 25 (`#787`, `platforms`): Aligned `platform_archive_selection_spec.spl` with the `a7a0001876b` musl/simpleos/riscv32 native target matrix (3/4 PASS on older Rust seed lacking `rt_package_host_evidence`); qualified `collect_package_archive_host` natively on ARM64 Linux via Stage-3 `native-build` (`aarch64-unknown-linux-gnu|glibc|2.39`); verified `posix_package_view_spec.spl` (7/7 PASS). Native Windows/macOS host execution and macOS streaming-stored write/spool provider remain blocked on other-OS hosts.

## Seventh parallel implementation wave (P1 Package Acceptance, 2026-12-08)

Executed in `/home/yoon/dev/simple-wt-goal-bugs-7` (`release/1.0.0` base `df1b2d6b038`) on Linux ARM64 using `bin/local/simple` with `SIMPLE_LIB=src` under `--mode=interpreter` (bounded 50s single-spec runs).

- Item 20 (`#782`, `release-extraction`): Removed inverted `app.io` import from `src/lib/nogc_sync_mut/archive/zip_reader.spl`; implemented bounded DEFLATE+STORE flat ZIP32 inventory, verification, digest binding, and exclusive private-stage extraction (`inspect_retained_flat_zip_deflate`, `verify_retained_flat_zip_payloads_deflate`, `bind_retained_flat_zip_members_deflate`, `extract_retained_flat_zip_deflate_to_private_stage`) preserving strict STORE-only behavior in existing entrypoints. Added spooled-to-stage coupling `extract_spooled_archived_candidate_v1` in `src/app/release/archived_candidate_preflight.spl`. Verified `test/01_unit/lib/nogc_sync_mut/archive/retained_zip_deflate_extract_spec.spl` (2/2 PASS) and `test/01_unit/app/release/archived_candidate_preflight_spec.spl` (11/11 PASS); pre-existing `retained_zip_inventory_spec.spl` hit the 50s timeout cap during `_large_fixture()`'s 65,539-byte interpreter loops after 4/4 examples in the first describe block. ZIP64 (>4 GiB) candidate envelopes and live authenticated GitHub Actions download/runner qualification remain open.
- Item 22 (`#784`, `resolver`): Implemented `RegistryUpdatePreferenceScope` (`Exact`, `Patch`, `Minor`, `Latest`), `filter_registry_preferences_for_update`, and `solve_registry_package_graph_with_scope` in `src/app/pkg/registry_graph_resolver.spl`; wired `--update-package=@scope/name` and `--update-scope=exact|patch|minor|latest` through `src/app/pkg/registry_graph_plan.spl` and `src/app/pkg/registry_install_cli.spl` (forbidding `--frozen` and requiring `--registry-preference-lock`). Verified `test/01_unit/app/pkg/registry_graph_resolver_spec.spl` (36/36 PASS). Admitted FullCLI native frozen/update replay qualification remains open.
- Item 23 (`#785`, `durable-store`): Implemented `renew_package_preparation_lease_v1` and shared `gc_generations_with_retained_locked_v1` in `src/app/pkg/archive_active_state.spl`, and `gc_unreferenced_registry_graph_generations_v1` in `src/app/pkg/registry_graph_activation.spl` (preserving verified active and rollback graph generation roots plus active/corrupt leases under `.activation.lock`). Verified `test/01_unit/app/pkg/archive_active_state_spec.spl` (6/6 PASS) and `test/01_unit/app/pkg/registry_generation_slot_spec.spl` (3/3 PASS). Multi-process concurrent GC soak and Windows/FullCLI native qualification remain open.
- Item 24 (`#786`, `streaming`): Implemented `PaxExtendedMetadataV1` and `pax_local_metadata_extended_v1` (bounded `mtime`, `uid`, `gid`, `uname`, `gname` plus `path`/`size`) in `src/lib/common/archive/pax_local.spl` preserving strict v1 refusal; added `create_with_local_pax_utf8` to `UstarStreamReader` (`src/lib/common/archive/ustar_stream.spl`) and `PackageArchiveStream` (`src/app/pkg/archive_stream.spl`). Verified `test/01_unit/app/pkg/archive_local_pax_spec.spl` (5/5 PASS), `test/01_unit/app/pkg/archive_local_pax_framing_spec.spl` (6/6 PASS), `test/01_unit/app/pkg/archive_stream_writer_spec.spl` (3/3 PASS including `create_fixed` fixed-Huffman interoperability), and `test/01_unit/app/pkg/archive_stream_spec.spl` (9/9 PASS). Global PAX headers (`g`), additional codecs, and pooled/resumable HTTPS transport qualification remain open.

## Eighth parallel implementation wave (`std.nogc_sync_mut.package` & `app.package.registry`, 2026-12-09)

Executed in `/home/yoon/dev/simple-wt-goal-bugs` (`release/1.0.0` base `ad8a6ed4c564`) using `/home/yoon/dev/simple/bin/local/simple` with `SIMPLE_LIB=src` under `--mode=interpreter` (bounded 60s single-spec runs). Existing acceptance row states remain open pending FullCLI/external-host qualification.

- Item 20 (`#782`, `release-extraction`): Implemented bounded pre-validated archive extraction in `src/lib/nogc_sync_mut/package/safe_extract.spl` (`ExtractionLimits`, `validate_archive_entry_path`, `validate_archive_entries`, `extract_entries_to_private_stage`, `extract_ustar_bytes_to_private_stage`, `extract_targz_bytes_to_private_stage`, `extract_targz_file_to_private_stage`, `verify_stage_matches_expected_members`), refusing traversal, absolute/drive paths, backslashes, symlinks/hardlinks/special entries, duplicates/case collisions, file-dir prefix collisions, and budget violations before writing to `secure_temp_dir` with readback SHA-256 verification and stage rollback on failure. Wired `src/lib/nogc_sync_mut/package/install.spl`, `verify.spl`, and `upgrade.spl` to use `safe_extract` and `FileLock` instead of commented-out `tar` commands and predictable `/tmp` paths. Verified `test/01_unit/lib/nogc_sync_mut/package/safe_extract_spec.spl` (4/4 PASS) and `test/01_unit/lib/nogc_sync_mut/package/package_cli_wiring_spec.spl` (2/2 PASS). ZIP64 (>4 GiB) envelopes and FullCLI native execution remain open.
- Item 22 (`#784`, `resolver`): Hardened SemVer 2.0.0 parsing, prerelease identifier ordering, `0.x`/`0.0.x` caret bounds, and prerelease matching boundaries in `src/lib/nogc_sync_mut/package/semver.spl`; added strict 64-hex SHA-256 validation, pinned `@version` edge checks, and 3-color DFS cycle detection (`validate_lockfile_detailed`) in `src/lib/nogc_sync_mut/package/lockfile.spl`; updated `latest_version` in `src/app/package/registry/index.spl` to use SemVer ordering; implemented deterministic transitive graph resolver and frozen lock replay in `src/lib/nogc_sync_mut/package/resolver.spl` (`resolve_dependency_graph`, `resolve_frozen_lockfile`) with diamond backtracking, cycle detection, bounded step budget, and refusal of un-lockable descriptors. Verified `test/01_unit/lib/nogc_sync_mut/package/resolver_graph_spec.spl` (4/4 PASS). Admitted FullCLI native replay remains open.
- Item 23 (`#785`, `durable-store`): Implemented crash-consistent durable package generation store in `src/lib/nogc_sync_mut/package/store.spl` (`init_store`, `commit_generation`, `recover_journal`, `acquire_lease`, `release_lease`, `gc_unreferenced_generations`, `rollback_generation`, `read_active_pointer`) using `FileLock` sidecar locking, two-phase journaled commits, unchanged no-op readback verification, pre/post-swap crash recovery, and fail-closed lease-aware GC. Replaced stubs in `src/app/package/registry/auth.spl` (`save_token_to`, `save_token`, `resolve_credentials_from`) with atomic `0o600` credential persistence and in `src/app/package/registry/index.spl` (`clear_cache`) with no-follow cache cleanup. Verified `test/01_unit/lib/nogc_sync_mut/package/durable_store_spec.spl` (4/4 PASS). Multi-process concurrent GC soak and Windows/FullCLI qualification remain open.
- Item 24 (`#786`, `streaming`): Implemented exact bounded binary USTAR/gzip streaming and retained descriptor streaming in `src/lib/nogc_sync_mut/package/stream_archive.spl` (`encode_ustar_streaming`, `decode_ustar_streaming`, `decode_ustar_with_local_pax_streaming`, `encode_targz_streaming`, `decode_targz_streaming`, `read_file_exact_streaming`), wired `calculate_checksum` in `src/lib/nogc_sync_mut/package/build.spl` to `file_hash_sha256` (removing `"checksum_placeholder"`), and added constant-time SHA-256 verification helpers (`sha256_hex_digest`, `verify_sha256_digest`) in `src/app/package/registry/signing.spl`. Verified `test/01_unit/lib/nogc_sync_mut/package/stream_archive_spec.spl` (3/3 PASS) and `test/01_unit/lib/nogc_sync_mut/package/mobile/mobile_packager_spec.spl` (13/13 PASS). Broader codecs and live pooled HTTPS transport remain open.
## Apple M4 Darwin Streaming Write/Spool & Host Qualification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- **Implemented:**
  - Added `@elif(os="macos")` branches in `src/lib/nogc_sync_mut/io/retained_file.spl` for `retained_file_open` (native AOT only via `not rt_is_interpreter_runtime() and not rt_is_jit_runtime()`, flags `16777476` read-only / `16780037` `O_WRONLY|O_CREAT|O_EXCL|O_NONBLOCK|O_NOFOLLOW|O_CLOEXEC`, mode `384u32`) and `retained_directory_is_real_no_follow` (`17826052`).
  - Updated header comment in `src/app/pkg/archive_spool.spl` and added native regression fixture `test/fixtures/retained_file_macos_spool/main.spl`.
- **Checks:**
  - Native Mach-O (`native-build --target aarch64-apple-darwin --backend llvm --entry-closure --threads 1` in `24,831ms`, `39.00s` real, peak RSS `1,047,494,656` bytes) + execution: `MACOS_SPOOL_PASS|host=aarch64-apple-darwin|checks=8` (`0.04s` real, peak RSS `11,436,032` bytes). Covers `collect_package_archive_host`, `retained_file_open` create/write/sync/read/pread/identity/nofollow/exclusive-create, `retained_directory_is_real_no_follow`, and `PackageArchiveSpoolV1`.
  - Interpreter `test/01_unit/app/pkg/platform_archive_selection_spec.spl`: 3/4 PASS; 4th test failed in prebuilt interpreter because `src/compiler/70.backend/backend/interpreter_run_abi.spl:1116` gates `rt_package_host_evidence` to `module_name == "lib.nogc_sync_mut.sffi.platform"` after the 2026-12-06 move to `src/lib/sffi/platform.spl` (`lib.sffi.platform`).
  - Interpreter `test/01_unit/app/pkg/posix_package_view_spec.spl`: fails in prebuilt interpreter (`unbound extern function: rt_file_canonicalize (no runtime binding) at :72:8`).
  - `test/03_system/app/pkg/feature/fixtures/package_native_macos_retained_read_spec.spl` via `simple_test_runner --mode=native` fails standalone-SMF compilation (`missing module surface` / `source declaration origin mismatches the symbol owner`); equivalent native behavior is qualified via `--entry-closure` in `test/fixtures/retained_file_macos_spool/main.spl`.
