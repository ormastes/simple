# Phase 4 tool binaries and acceptance

Scope selected by the user: release/1.0.0, self-hosted Phase 4 tooling,
TRACE32 CLI/MCP/LSP MCP and other tool servers, Windows MSVC and MinGW,
GitHub builds, real executable acceptance, and failure repair in parallel.

## Inventory and evidence gates

The strict native tool lane covers cmm_lsp, t32_cli, t32_mcp, t32_lsp_mcp,
simple_mcp_server and simple_lsp_mcp_server on Linux and Windows MinGW.
The existing Windows bootstrap lane remains the MSVC compiler lane.
Do not infer Phase 4 acceptance from its Stage 2 compiler upload.

Require a Phase 3 or later self-hosted producer with real Hello compilation
and execution before compiling any tool. Retain producer identity, exact
checkout SHA, compile logs, output digests and per-binary SDN evidence.
An older RC is a candidate producer, never proof of current-source acceptance.
Missing producers and tool failures are blocking, with no seed substitution.

The binary protocol gate keeps stdin open, checks initialize capabilities,
checks nonempty MCP tools and schemas, checks method-not-found behavior,
and checks server survival. LSP checks framed initialize/shutdown/exit.
CLI checks successful help with TRACE32 usage. These are baseline acceptance;
they do not establish live debugger operations, all tools/call operations,
or full compiler/library test-suite acceptance.

## Initial observed failures

- Whole Test Lanes run 46253165006: all four lanes stop before tests because
  no Phase 3+ x86 Linux producer was found. Tests did not fail assertions.
- Build Binaries builds Stage 2, not this tool inventory.
- Windows Build stops after Stage 2 and disables MCP.
- The former T32 lane used Rust seed, tolerated MinGW compilation failure,
  and ran no Windows binary acceptance.
- Phase Ladder essentials include only CLI/test/build runners; tool binary
  coverage must be verified independently of compiler handoff.
- RC68 provides a published MSVC P3 producer; recent ladder RCs inspected by
  the MSVC investigation contain RISC-V artifacts rather than x86 producers.
- Local RC68 EXE and SPK checksums match published values; version exits zero.
  Current-checkout Hello native-build exits 3 at memory preflight: 19,076 MiB
  available versus a 24,576 MiB reserve. No reserve bypass was applied.
  Installed LLVM 23.1.5 differs from the published 23.1.1 configuration;
  MSVC SDK was not found in standard host locations. Private logs and an SDN
  qualification record remain under build/phase4-msvc (ignored build outputs).

## Checker verification

Seven real-subprocess harness regressions pass. They cover MCP held-open
roundtrip, LSP framing/shutdown, rejection of unframed LSP responses, empty
tools failure, invalid negative response failure, server crash failure, and
rejection of source wrappers with FAIL evidence.
Both direct-env runtime guards pass. doc/06_spec contains zero executable
spec files. This verifies the checker change, not Phase 4 product admission.

## Ownership and stop criteria

Root owns binary acceptance harness, its subprocess regressions and integration.
mingw_triage owns the T32 workflow. msvc_triage owns private RC68 qualification
outputs under build/phase4-msvc. Shared root dirty files remain excluded.
Stop each repair cause after six changed attempts; preserve terminal failures.
Complete only after requested binary inventory, full acceptance and fixes have
current authoritative evidence, and finished changes land by reviewed PR.

## GitHub attempt 46254367933 and first repair

PR #12696 landed the strict six-tool machinery. The first Linux job
141319529656 passed all six checker regressions, then failed the preserved
CMM plugin validation before compiler selection: the source plugin moved to
tools/claude-plugin/marketplace/plugins/cmm-lsp, but both the workflow and
package_release_plugins.shs still used the removed examples path.

Repair cycle 2 updates both source copies, validates the actual generated
tarball (version 0.1.2, command [cmm-lsp], README present, no source paths in
the generated LSP command), and moves plugin validation into its own parallel
job. Binary builds continue independently; the overall workflow still fails
when either job fails. An attempt SDN file is created before build setup so
early failures retain evidence instead of causing an empty upload failure.

Checkout now fetches only the selected revision: phase-ladder-resume uses the
GitHub compare API for producer ancestry and does not need every work branch's
history. The initial Windows checkout spent multiple minutes fetching these
unneeded refs. No compiler, producer qualification, or acceptance gate is relaxed.

MSVC follow-up remains distinct: the RC68 reserve refuses the local Hello
attempt on this busy 64 GiB host. The initial interpretation of hosted-runner
viability was corrected: the CLI reserve is min(24 GiB, total RAM / 2), so a
fresh 16 GiB runner normally reserves 8 GiB. A separate later codegen guard
uses total RAM / 4. The Windows total-RAM probe uses bounded PowerShell CIM.
No broken probe was demonstrated. A lower-reserve diagnostic was requested
separately but has not been executed; the normal hosted lane needs no override.

The first Windows job 141319529444 also passed the six checker tests, then
installed the checksum-verified LLVM-MinGW toolchain successfully. Its next
step failed because the materializer receipt used build/phase4-tools without
declaring that dedicated output root. The workflow now supplies the existing
--allow-receipt-root option for that exact private build directory; materializer
source and pathname protections remain unchanged.

## Acceptance implementation beyond startup

The checker now selects a source-backed acceptance profile per executable:

| Binary | Offline implementation exercised |
| --- | --- |
| cmm_lsp | didOpen + documentSymbol resolve `entry:` as a function symbol |
| t32_lsp_mcp | cmm_parse yields syntax nodes with no errors; missing source is a -32602 tool error |
| t32_mcp | command lookup returns ENDDO; DIALOG.OK validator returns a BLOCK finding |
| t32_cli | cmm-commands lookup returns ENDDO |
| simple_mcp_server | source_open raw mode reads the exact temporary workspace fixture with snapshot/provider identity |
| simple_lsp_mcp_server | lsp_type_at resolves a temporary function's i64 return type |

These add real implementation calls to the existing initialize/list/protocol
negative tests. Checker subprocess regressions include rejection of empty
syntax trees, tool errors, truncated source content, incorrect return types,
and missing document symbols. Checker PASS is still distinct from product PASS.

Remaining full objective coverage includes canonical Phase 4 full/bootstrap CLI,
interpreter, test runner and build runner, plus serial MCP, MCPGDB and the
distinct src/app/t32_mcp_server executable. The six-tool lane alone cannot
prove all of these. Existing native protocol gates also exercise both JSONL and
Content-Length framing and remain required for MCP/LSP qualification.

Hardware verification requires real TRACE32/RCL + relay, serial loopback/device,
or a GDB target. test/02_integration/t32_hw/00_preflight_spec.spl binds
T32_HW_HOST/T32_HW_PORT. Parameter-only ssh_serial_connect is not serial IO
evidence. Known six CMM MCP calls run in-process; unknown-tool fallback in the
T32 LSP MCP owner still uses /tmp and /usr/bin/timeout and is an unresolved
Windows portability concern, not an accepted exclusion.

## Normal MSVC lane and comparison pagination repair

The same six-tool workflow now includes a native Windows MSVC row, alongside
Linux and MinGW. It reuses the Windows build's LLVM 23.1.1 archive identity,
checks its SHA-256 before extraction, attests compiler/archive/linker versions
and executable hashes, sets up the Visual Studio SDK, and preserves MSVC ABI
and linker authority. The GNU environment helper remains GNU-only.

All Windows rows retain normal total/free physical/free virtual memory inputs
before canonical producer selection. No resource reserve or phase floor is
lowered. The MSVC resolver loads windows-msvc.sdn, can discover RC68's Phase 3
package, and must compile and execute Hello before any dependent tool build.
Tool builds explicitly select the canonical core-c-bootstrap runtime bundle.

The producer reuse investigation independently confirmed a compare-API defect:
commit page 2 succeeds but omits files, and the old paginated .files[] query
fails on null. Changed files are now read only from page 1, with a mandatory
array-shape check. Ancestry and the >=300 changed-file rejection remain strict.
The previously observed 300-file historical handoff remains ineligible.

Verification for this repair: the producer-reuse suite passed all 16 scenarios,
including 299-file multi-page-commit reuse, 300-file rejection, missing/malformed
file evidence and API failures. Workflow YAML, nine Bash blocks and three
PowerShell blocks parse. A separate high-effort MSVC workflow review reported
zero P0/P1 findings. Real MSVC Hello and tool acceptance are still pending CI.

## MSVC-hosted producer to MinGW output

Run 46256400315 subsequently passed native MSVC C authority and canonical
producer qualification: Hello compiled and executed under normal memory policy.
Its six-tool build/acceptance step remains independent of the compiler climbs.
Linux and native MinGW selection retained terminal failures for unavailable
Phase 3+ producers; neither substituted a seed.

Source review confirms the existing hosted C target plan supports an MSVC-hosted
Phase 3 compiler emitting x86_64-pc-windows-gnu. A separate cross lane therefore
reuses the qualified MSVC host, then installs the pinned LLVM-MinGW target tools.
It requires another real Hello compile and exact LF/CRLF output execution for
the GNU target before building or testing the six GNU tool executables.

The target transition preserves the pinned host LLVM DLL and explicitly selects
GNU clang, linker flavor, ABI and target. It drops only inherited SDK search
variables. Explicit formal Stage 4 or legacy runtime-archive policy is rejected
before mutation rather than silently removed. Memory policy is preserved.

The environment fixture is not compiler or binary proof: it tests stale MSVC
settings, paths with spaces, target-owner failure, missing tool inputs, and
unchanged admission/resource policy. Actual GNU Hello/tool results must come
from the new native Windows CI attempt. Digests must be valid before a PASS
qualification receipt is written. Producer platform and output target are
recorded separately; this lane does not create a GNU-hosted Phase 3 compiler.

Manual cross_only selects just that lane, avoiding duplicate native builds;
normal pushes retain all existing native lanes plus cross qualification. The
unchanged plugin gate is skipped only for that explicit target-only invocation.
The full CLI/core runners remain pending their canonical owner and required
backfill archive; ordinary core-C objects are not evidence of that archive.

## Windows rung 1 real link failure and repairs

Run 46254142966, Windows job 141318843556, compiled 1680/1680 source files
(0 failed, 1771.4 seconds), then failed linking eight symbols. Its receipt is
seed-native, source 42859fcb47f77101fc916a3eca779a4f84aa98c3, admission none.
The seven rt_port_* names came from accidentally inventorying freestanding
kernel source via --source src. The seed and essential-tool invocations now
use the same hosted compiler/app/lib/plugins and composition roots already
used by build-next-phase-ci.shs/P4b. Demand-resolved OS CLI/type/host-loader
imports remain supported; no port provider or linker rule changes.

The eighth symbol, data_read_le_v1, was a separate source regression:
3b704e2dc168 removed the private reader while leaving 15 decoder calls. Restore
the original typed-u64 little-endian reader only, preserving the optimized
encoder. Added unit scenarios check independent wire bytes, high-bit/U64MAX
fields and all truncated lengths; these SSpec scenarios remain unexecuted
until the full self-hosted test runtime is available.

The source-inventory harness passed 5 seed + 15 essential argv cases, including
exact receipts and runtime choices. This is orchestration evidence only. A new
native link regression uses real public decoding with independent bytes and
negative inputs, with exact success stdout. codec_probe_only selects this
regression after the existing MSVC-producer and GNU-target Hello gates; it does
not claim the six-tool suite or full SSpec gate passed. Native execution is
pending its fresh GitHub attempt. Existing live jobs are left intact.

Run 46260375566 completed successfully on source f05771221e9: both producer
and GNU Hello gates passed, then the public decoder native regression compiled
and ran with exact stdout `PASS observer-data-reader`. Its executable SHA-256
is 0b0976cdce775cdffb75ca8d653f0b1ad6a724cf23a1e901a344cd1d613c749a,
matching the retained PASS receipt. Full SSpec and compiler/core/MCP gates
remain pending; this focused proof is not a full release verification.

The native MSVC six-tool job completed with zero accepted tools: cmm_lsp built
but failed protocol acceptance; five others failed compilation (HIR/MIR errors
or access violations). Raw local reproduction proved CMM treated argv0 as its
input file and exited; release commit 679f8a3b9e8 already corrects that source,
so it needs a rebuild, not a permissive protocol checker. T32 MCP has genuine
missing imports; MIR/type-loss and access-violation causes remain unproven.
Detailed source/producer-bound logs and cause matrix are retained in build.

A separate source-only SFFI ledger attempt failed its existing contract
inventory baseline (source_variants 412/399, migration 4043/3546). No FFI
declaration/provider was changed by this repair; the audit is not PASS and
remains a separate release-verification concern. Mandatory claim reaping also
changed unrelated tracking metadata; those files are excluded from the patch.

## Focused T32 MCP import and compilation-route repair

The retained MSVC HIR errors resolve to missing owner imports: main must import
t32_make_tool_result/error from protocol; session_state_tools must import
t32_add_history from session_tools; window open/capture belong to window_tools,
not session_tools. Existing implementations/exports are reused unchanged.

RC68 defaults SIMPLE_FILE_WORKERS to 1, but its pool usability gate normally
rejects an explicit --threads 1 unless the special single-unit admission is
selected. The old raw tool invocation therefore did not select the normal
per-file coordinator. Request file workers explicitly with a bounded maximum
of two for tool builds; actual selection/concurrency still obeys all normal
memory/environment/ledger checks. No shard fallback or checker gate is disabled.
Hello and the already-passing decoder probe retain their existing settings.

A manual tool selector permits one changed tool to be rebuilt and exercised
without repeating unrelated rows. Normal runs retain the complete inventory;
an empty selected inventory cannot pass. The next native T32 MCP build and
offline implementation acceptance are required before claiming this repair
verified. The generic worker crashes remain unresolved. T32 LSP's five old
undefined env receivers are already fixed by a19993b13091 with env_get_opt;
current-source binary acceptance remains necessary.

Focused dispatches 46264012274 (T32 MCP) and 46264356746 (CMM LSP) were
cancelled by the old workflow/ref concurrency group when the next tool was
dispatched. They provide no build verdict. Include tool selection and both
diagnostic lane flags in that group so different selections run independently
while duplicate selections still supersede stale runs. Run 46264359337 (T32
LSP MCP) was queued at observation; the older all-tools run 46258674576 and
bounded compiler rung 46263409535 remained live.

## First actual MinGW tool verdicts

Run 46258674576 completed with two accepted native binaries at source
30ed3fe086ec using the qualified MSVC Phase 3 producer. CMM LSP passed four
protocol/document-symbol checks; T32 LSP MCP passed six protocol/parser checks.
Retained SHA256 values are respectively
2497cd6868685bef63582ee9b7b74669859f2e9875b65b58472e5c0191af766e and
abaa338cc7a77d811818493a793faf39ca5c9c97bb9cb254d72da66fb334feef.
The exact downloaded bytes match. These verify the already-merged CMM argv
and T32 LSP environment-facade repairs on real GNU-target PE executables.

T32 MCP failed the already-diagnosed missing imports; its current-source
repair attempt remains live. The generic MCP/LSP builds hit the same RC68
frontend access violation as native MSVC, with zero claimed/sealed modules.
The per-file route attempt remains necessary; no unbounded fallback is used.

T32 CLI compiled, then --help failed. Local diagnostic execution of the
retained native artifact (SHA256 8a8308773b13c74a2bcbbdee11b55c3eb6f770af335c331b79ca1005d6bef5c5)
proved exit 1 and T4001 identifying argv0 as the unknown command. The workflow
used legacy mod.spl instead of the existing standalone main.spl entry, which
already normalizes argv through get_cli_args. Correct that entry and preserve
command failure exit codes; require native help, offline lookup and negative
command evidence after rebuilding. No full-inventory PASS is claimed.

Focused per-file attempts actually selected the requested route, then failed
before their first MIR verdict. CLI, Serial MCP and SJ independently report
the same publication boundary; this is not evidence that their authored
source repairs failed. The long relative cache/marker path is a source-backed
hypothesis, not a proven Win32 error. A single controlled T32 MCP attempt now
passes an absolute native Windows cache path and retains that exact path in
the selection receipt. Hashes, ownership/tree markers, no-replace publication,
resource limits and failure gates are unchanged. Real owner probes on both
Windows ABIs are a separate diagnostic, and the compiler's relative-path
handoff contract still needs a proper source repair if this is confirmed.

Controlled attempt 46270533609 retained the exact absolute argument
D:/a/simple/simple/build/phase4-tools/cache/t32_mcp, but its worker exited
with Windows status 0xC0000005 before any MIR verdict. It does not establish
successful claim publication or disprove a long-path problem: this distinct
frontend crash prevented observing that boundary. PR 12755 remains pending;
do not represent the cache-path experiment as a verified publication fix.

### Absolute-cache tool builds (7a299f45be48, 2026-11-30)
- T32 CLI run 46275013365 and serial MCP run 46275018935: host MSVC and real GNU Hello qualification passed; native tool build failed with worker status 0xC0000005 after load_sources. Both recorded zero HIR/MIR claims and published no accepted tool binary.
- Selected ledgers were absolute D:/a/simple/simple/build/phase4-tools/cache/<tool>/default/hir/mir-queue-* paths. These attempts no longer expose the earlier relative ledger publication error; they stop earlier at a producer crash, so they do not establish successful tool compilation.
- Retained worker stderr also reports empty explicit-source content under SCV snapshots. This is an investigation lead, not an established cause. Evidence: build/phase4-absolute-final/{cli,serial}/ retained artifacts.
- SJ 46275023630 and test runner 46274932728 remain pending at this observation. No unchanged retries queued.

### SJ absolute-cache native verdict (run 46275023630)
Source7a299f45be48: native worker ledger publication progressed to97claims/194receipts, overlap_proven=true, one worker completed. Twelve MIR modules failed; link/publication remained blocked. First retained error is missing class provider metadata for lib.nogc_sync_mut.io.windows_process_owner.WindowsProcessLeaseV1 at windows_redirected_process.spl:76:8. This is a new semantic/provider-closure failure, not the earlier relative-path publication error or zero-verdict AV. Peak worker commit4,364,840kB. Binary acceptance remains UNRUN; no SJ binary accepted. Artifact root build/phase4-absolute-final/sj.

### COFF repair cycle2 (run46277374503, dbf6583734a9)
GNU-only repair verification stopped before writer execution: RC68 producer access violation0xC0000005 at parse24/98 (file_text_session.spl), zero MIR claims. Peak commit1,163,308kB. No positive/negative writer verdict exists for the repairs; full archive remains unadmitted. No unchanged RC68 retry queued. Evidence build/phase4-coff-native-cycle2; draftPR12762 tracks provisional source.

SJ clarification: retained diagnostics contain two distinct fatals (WindowsProcessLeaseV1 class metadata and WindowsProcessRequestV1 exact struct layout), both in windows_redirected_process. All12 picked modules are sealed FAILED from that child exit; they are not12 independently diagnosed defects. The other85 MIR claims passed. Source types/exports exist; provider hydration/identity is under investigation without flattening types. Newer releases rc.69 and rc.70 were inspected: both currently contain only Linux RISC-V bootstrap assets, so neither supplies a replacement Windows producer.

### Test runner absolute-cache terminal result (run46274932728)
Source7a299f45be48: final build exit124 under the existing45-minute bound. Retained log includes an early workerAV, then the same two windows_redirected_process class/layout fatals asSJ; another unit reached190lowered and16HIRclaims with0MIRclaims. Peak observed workercommit7,443,636kB. No binary/acceptance/BDDcalibration passed. Missingfulltemporaryspilllogs include141842/301546/228593bytes. Reuse one changedSJdiagnostic for sharedcause ratherthan repeating runner.

Cache helper run46278843524 MSVCjob141396181003: sourcef616784597e4, qualifiedRC68producerSHA35ca37211f48..., helper compilation failed139/0xC0000005 at parse87/97 common/build_manager/contracts.spl. Nativehelper checker NOT_ATTEMPTED(runexit125). Original rawledger diagnostic correctly NOT_ATTEMPTED with reference46271353028. GNUjob141396180736 stillpending at observation. No rebuiltcoordinator or helperexecution PASS.
Diagnostic-retention workflowcommit bbb7b5ddc7e is localonly: remote rejected pushGH009 LFSintegritycheck despite exactoneworkflowdelta from acceptedf616, no newLFSobjects ormissingOID supplied. No SJdiagnostic dispatched/no integritybypass.

GNU cache helper native PASS: run46278843524 job141396180736, sourcef616784597e4. Binarye802d3c301d201250ffe961dde959cc80b9424bafc7f6dc591bec96d9951a5f2 downloaded/hashverified. Current-source helper normalized actualrelativeCLIoperand in parent; plain+fork claims fromdistinctchildcwd bothreturned1/ok, apply/restoretrue, immutableclaim/owner/tree records verified. Forktree298absolute/279relativechars. Acceptance94ms. Specifichelpercriterion PASS forGNU; coordinator_binary_rebuilt=false and implicit_defaults_qualified=false remainexplicit. MSVCrowfailedbeforehelperexecution, so fulltwoABIclaim notmade. Retained build/phase4-cache-admission/gnu.

Diagnosticpush recovered on newcombinedcandidate7e856bb123f7f17ce5eace2c4164bb4938218bac: normalpush succeeded and remotehead independently verified. No integritybypass/outagecauseclaim. OneSJdiagnostic dispatched46282022349 atthat exacthead, tool=sj/cross_only=true/capture_native_crash=true; rawcodec/backfill/ledger/cache-admission modesfalse. Reviewed6filecapture patch(cherry9e6) plusdurabletemp/spillretention(bbb) only; frozeninterpreterPR12767 NOTincorporated. Job actualheadverified,in_progress. Fullspills and boundedtextcrashcontext pending; registryactualcaptureUNRUN atdispatch.

### Ladder46277136227 terminal audit: P1, NOTP2
The job isgreen but sourceba013003bcf6 rejected predecessor46269026948 because build-next-phase-ci.shs changed since84283ed. It then used Rustseed forbootstrap-only P1 construction. Actualhandoff PHASE=1, 95,352,832bytes, SHA67fb74b9e091cf2fd56e72ea500da67c86cbb10c654c169d0ad984cb428211aa (downloaded/hashverified); this compiler built nativeHello and ran exact phase-ladder-1-ok, nativeexit0/completereceipt. attempt.sdn explicitlyrole seed-native/admissionnone remainsdiagnostic, notPhase3qualification. Essentialsnotbuiltbelow3. Thus rootrecipefix iscompiledinto newP1source, but actualP1→P2sourceinventory route STILLUNRUN. Resume isbranch-local andcurrentadditional sourceadvancedafterba, so nextactionmustpinba/ref+matchinghandoff ratherthanrebuildingP1orsilentlyrelaxingcompatibility.

Newmatching-source ladderdispatch46283216648: sourceba013003bcf6, originaladditionalbranch, Windowsonly/jobs24/max_rung1/freshfalse/publishfalse. Backupref work/phase4-additional-tools-checkpoint-7e856bb123f-20261130 retains7e856bb123f7. Briefsame-owned-branch exactlease7e→ba allowedbranch-localcanonicalresume, actualnewrunheadba verified; finallyexactleaseba→7e restoredandremoteverified. No worktree/index reset,tags,gate relaxation orrepeateddispatch. Actualreuseof462771/P1→P2stillpending; requirelogs PHASE2+nativeHello beforeclaimingadvance.
