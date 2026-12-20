# GNU Phase2 link retains unavailable host aliases

Tracking key: BUG-GNU-PHASE2-HOST-ALIAS-LINK-20261027.
Status: CLOSED (2026-12-19 — verified on rebuilt Windows Stage-2 GNU binary and unit specs)
Canonical BugDB record is closed on release/1.0.0 as of 2026-12-19.

## Current evidence — 2026-10-28

The GNU archive projection retained an obsolete ar symbol index after ceding
COFF definitions. That index still advertised `___chkstk_ms` and selected
unnecessary LLVM compiler members. `llvm-ar sD` preserved the stale index;
`llvm-ar rDs` with no replacement members rebuilt it. Relinking the retained
Hello objects with only that index changed succeeded and printed exactly
`windows native hello` (link 0, run 0). The production GNU projection now
rebuilds its index and binds the selected archiver hash in its v2 cache key.

The rebuilt Phase2 image SHA256 is
`712810dda1f63137d0399c597b64bfabe0f49a2d83b721f3db87ece5cd8bc7f3`.
It independently compiled the tracked Hello fixture and executed its output
successfully. Evidence is in the bootstrap lane's
`build/phase2-coff-workaround/gnu-index-hello-cycle2/`. This is provisional
Hello qualification; canonical admission remains false.

The descendant test runner passed materialization verification and reached
MIR: 290 modules succeeded and two failed with E-RTI-007. The source already
declares generic `rt_mutex_lock<T> -> T` and metrics
`-> Option<(i64, i64)>`; their returns reached RTI as Any. No declaration
weakening, replacement library family, runner PASS, full CLI PASS or landed
PR is claimed. Full evidence is retained under the integration lane's
`build/phase2-descendants-20261028/runner-same-volume/`.

The history below records superseded failed candidates. Canonical BugDB
registration is still pending; this report does not substitute for it.

### Follow-up typed-return repair

The explicit `Option<T>` parser branch accepted only primitive, named and
callable payloads. Tuple tags start at 3000, below the named-type base 10000,
so `Option<(i64, i64)>` lost its tuple payload. The parser now retains tuple
tags through the existing Option registry. Separately, the flat extern
converter passed an empty type-parameter list to `parser_function_new`,
discarding `<T>`; it now uses the same conversion helper as normal functions.
Focused parser regression assertions were added but remain UNRUN.

The revised GNU Phase2 compiler rebuilt five modules, reused 1603 and linked
with zero failures (57.1 seconds compile, 9.7 seconds link). SHA256:
`c0e2853893ff2cdc4dc93176985bad8e407a74098335e202a138a3bb70b457d7`.
This exact image compiled Hello and ran it with exact expected output;
both exits were zero. Evidence: bootstrap lane
`build/phase2-coff-workaround/gnu-return-types-{reviewed,hello}/`.

The runner retry is still FAIL. It reached strict monomorphization and
reported E-MONO-032 for return-only `rt_mutex_lock<T>` at mutex.spl:163 and
the closure/nil arguments of `rt_thread_spawn_isolated` at thread.spl:156.
E-MONO-033 refuses the two unspecialized calls. No inference guard was
weakened and no library family was substituted. Evidence: integration lane
`build/phase2-descendants-20261028/runner-typed-returns/`.

The bounded repair campaign stops here with all build processes terminal.
PR #5153 remains draft and unmerged; no runner, full CLI or new SPL spec
execution is claimed. Upstream release revision 597b86aef35 has the same
BugDB blob as baseline 69dfacbee15d, so its canonical write blocker persists.

## Reproduction

Source 69dfacbee15d3136f10f0b8108e3f3eac7ebc9fd; GNU-only bootstrap attempt4
at D:/dev/simple-phase2-test-runner-20261027. Seed/runtime/preflight succeeded,
but Stage2 native-build exited 1 in ld.lld with unavailable runtime imports
from libspl_objects.a(mod_1498.o), lib.nogc_sync_mut.sffi.host wrappers.
Examples: rt_arm_elf64_direct_entry, rt_baked_fs_byte, rt_byte_char,
rt_bytes_concat and debugger hooks. The error limit hid further diagnostics.
No Phase2 executable, runner executable or executed test assertions resulted.

Logs: build/phase2-runner-gnu-bootstrap/logs/x86_64-pc-windows-gnu/
stage2-native-build.log and D:/dev/simple/build/
phase2-runner-gnu-bootstrap-attempt4.log. Preserve all native object caches.
Seed authority key: f26fe1854126a3214fe2e7fbfa814b7c29947d4f7447e426a37ea047b7037b3a.

## Boundary evidence

Pure-Simple host.spl contains typed thin wrappers over rt_* functions. Missing
platform APIs are retained in the same generated COFF module as used wrappers.
Seed LLVM backend_core.rs:1949 enables per-body sections only for ELF-like
targets, and native_project/linker.rs:2390 adds --gc-sections only under a
Linux/FreeBSD host cfg. This is evidence for a COFF liveness hypothesis, not
proof that every missing symbol is unreachable. Do not add dummy functions,
ignore unresolved symbols, disable no-stub guards or claim successful linkage.

## Workaround investigation and removal condition

User explicitly requests a tagged workaround and canonical bug registration.
Investigate a scoped alternative backend/object-retention route using strict
linking and real Hello execution before any full rebuild. Preserve the original
LLVM/GNU failure. Cranelift emits per-function sections, but its COFF behavior
must be proven, not assumed. A backend workaround stays provisional until it
builds the actual Phase2 compiler, runs its Hello output and builds/exercises
the real runner. Remove the tag only after the intended LLVM/GNU path passes
the exact dead-reference and required-reference regressions plus real products.

## BugDB integrity

The inspected D:/dev/simple/tools/bug-cli/bin/bug is a literal exit-zero stub.
It must not be used as a writer or counted as registration evidence. Locate
and invoke the canonical real writer, then read back this row. If the writer
is unavailable, retain explicit pending intake and report zero DB writes.

## Scoped diagnostic result and tagged source workaround

Original LLVM and Cranelift tiny COFF probes both failed strict linking of an
unreachable rt_phase2_coff_probe_missing call. A retained Cranelift relink with
--gc-sections also failed; backend switching alone is not a workaround.
LLVM object inspection shows one .text body section. Cranelift has per-function
sections but no COMDAT flags. Probe receipts remain under
build/phase2-coff-workaround; no probe executable ran successfully.

Tagged seed changes now emit per-function Windows COFF COMDATs with unique
function-name keys and NoDuplicates selection (preserving existing COMDATs and
explicit section placement), and add --gc-sections for the GNU Windows link.
No runtime function bodies, unresolved-symbol overrides or stub bypasses were
added. This Rust-seed boundary is below the pure-Simple typed wrappers; its
limited bootstrap purpose is explicit. The new Windows regression inspects
COMDAT flags, links/runs a live=7 control and requires failure when the missing
call is live. This regression and the changed producer are UNRUN at this point.

User-directed workaround build uses build-phase2-runner-coff-workaround.sh,
with new output build/phase2-runner-gnu-coff-workaround, retaining the original
failed seed/runtime/object lineage. Scope remains GNU Clang/LLD only.

Read-only current DB diagnostics found the same 20 potential field-count
mismatches in both main and this worktree, despite changed file hashes and
different table totals. Parent reviewed the diagnostic source; this is not
CRC validation or qualified logical loading. Exact summary and pending intake
are under build/phase2-coff-workaround. Canonical writes/readback remain zero.

## Updated evidence: 2026-10-27

The tagged COMDAT/GC candidate was rebuilt but still failed the same strict
GNU Phase2 link. Its regression remains UNRUN; the workaround is not accepted.
The new producer SHA256 is
be4d64a5f6bbc1ea656239dde36b87c286509c1a32cbee6825267ee0b83f3c16.
Both its COMDAT probe and a MinGW Clang C control fail strict dead-reference
linking with section GC. Do not repeat this candidate unchanged.

The original archive has zero undefined references matching __sffi__host__
from other modules (llvm-nm exit zero), while the GNU linker forces the whole
archive. Selective retention remains an investigation: initializer and other
export obligations must be checked before omitting any member. Preserve the
original archive and keep required unresolved references fatal. Real Hello
execution is required before compiler qualification.

Two cached diagnostic replays reused 1605 objects and compiled two, then failed
to locate clang before final linking. These are replay environment failures.
No Phase2 compiler or test runner is admitted. Canonical BugDB writes and
readback remain zero. Current field-count diagnostics found 20 potential
mismatches; this is not a qualified logical-load or data-repair result.

## Strict copied-archive experiment

The canonical cached replay completed with 1605 reused and two fresh modules,
then reproduced the original strict GNU link failure. Exact command and
transcript are retained in build/phase2-coff-workaround/
cached-link-diagnostic-transcribed-final. The original compiler output was
not overwritten.

A local-only diagnostic audited all 157 host-member exports, archive/shim
undefined references and COFF sections, then deleted mod_1498.o from a COPY
of the cached archive. Original archive was hash-checked unchanged. In the
selected GNU environment this removed the host missing-import errors but
strict linking still failed on wasm_rt_load, wasm_rt_parse_all and wasm_rt_free
from mod_1552.o (lib.scv.wasm_executor). Logs/argv/audit remain under
build/phase2-coff-workaround/strict-host-omission-gnu-env.
The preceding direct-PowerShell launch failed in watchdog helper setup before
linking and is retained separately; it is not compiler/linker evidence.

Selective host omission is insufficient. No unresolved-symbol override was
added, no fake implementation was supplied, and no compiler executed. The
remaining investigation is GNU archive root selection versus required Wasm
runtime composition. Do not iteratively delete additional modules without
proving their entry, initializer and export obligations. No working Phase2
compiler or runner, verification PASS, canonical BugDB registration or PR
merge is claimed.

## GNU archive roots and non-vacuous entry gate

A strict cached relink using -u,spl_main plus the 278 initializer names from
_init_all.c exited zero. Parent and small-worker review identified a COFF
weak-alias trap: all 279 requested root symbols in that executable were
absolute A symbols, not code definitions. The exact compiler hash was
2d1bb37fd6afaccf5ac02180e4f9a0ca3497b8905011d20e60d632dccbdcd16a.
Its bounded Hello invocation exited zero with zero captured bytes and created
NO hello.exe. Qualification FAILED. Never use that vacuous executable as a
tool, compiler producer, evidence writer or successful Phase2 artifact.
Receipts: build/phase2-coff-workaround/roots-hello and
build/phase2-coff-workaround/strict-gnu-archive-roots.

The worker independently mapped the real entry and initializers to 243 unique
existing object members (242 initializer owners plus mod_10.o for spl_main),
with no missing objects or duplicate root definitions. A subsequent strict
relink supplied those original objects directly before the weak shims and
left the original source archive lazy. It retained all other inputs and runtime
roots. This reached the linker and FAILED on the same three wasm_rt_* imports
from mod_1552.o; evidence is under strict-gnu-archive-roots-direct-native-response.
Direct-member launch attempts first hit Windows command length in the wrapper;
a native Python launcher with Clang response file reached the actual linker.
Those earlier launch errors are not compiler/linker results.

## Wasm provider boundary

src/lib/scv/wasm_executor.spl claims runtime DynLib loading, but declares and
calls static wasm_rt_load/free/parse_all externs. A runtime availability check
cannot satisfy native link requirements. src/runtime/scv_wasm_shim.c labels
itself a DESIGN ARTIFACT, not an admitted production provider; compiling it
merely to satisfy imports would not establish correct Wasm execution.
The intended fix must use a real qualified provider/composition or a correctly
typed dynamic boundary preserving unavailable errors, handle lifetime, void
free ABI, bounded output and copying before handle destruction. Do not replace
these symbols with success/empty stubs or cast a void call as integer ABI.

No compiler has passed Hello; no test runner execution or release qualification
is claimed. The archive-root experiments are diagnostic and UNACCEPTED as a
production workaround. Canonical BugDB registration remains pending.

## BugDB audit correction

Small-worker review of current database/core.spl found SdnTable.parse silently
continues on field-count mismatch; it does not fail closed. The previous raw
audit's 20 counts therefore denote possible dropped rows, not a proven loader
rejection. Its section splitting differs from the canonical literal LF/LF
split, and CRC validation/logical loading remain unperformed. Do not label
those records definitively malformed from this audit alone. A canonical
load/add/save may silently lose rows, so it is unsafe to register this bug
until preservation is qualified. Zero canonical writes/readback still holds.

## Typed Wasm boundary investigation

Small-worker read-only audit found no existing admitted dynamic dispatcher for
all three Wasm shim ABIs. Integer-only DynLib.call_checked cannot implement
free(i64)->void. Existing cstring_to_text copies provider bytes into Simple
storage but does not supply the missing typed call. A proper boundary needs
managed NUL-terminated path/source storage, exact typed load/parse/free calls,
copy-before-free, and retained DynLib mapping throughout the transaction.
Do not replace the provider with success/empty stubs or claim installation of
wasmtime alone resolves this source-level ABI/composition problem.

Independent shared-scheduler work progressed: interpreter async receipt wiring
and six collection regression cases were authored in the separate scheduler
worktree. No new executable tests ran; no qualified Phase2 exists. Full native
runner, full CLI, parallel green/red/empty, verification and merged release PR
remain required. Existing repair attempts must count toward the repository's
six-cycle feature cap; no unchanged diagnostic should be repeated.

## 2026-10-28 renewed repair campaign (three cycles)

User renewed up to three cycles and requested landing. The first canonical GNU
build compiled all 1608 modules and linked Phase2 (64450560 bytes) with zero
module failures in 770.8s compile + 8.4s link. Compiler SHA256:
fa125f8532b6fce88ed50990ae9da98d3cdcb88019c989340290a401fc6f6abe.
It is NOT admitted: canonical sanity refused 22644 MiB free below its default
24576 MiB reserve and quarantined it as simple.exe.rejected. Original output,
logs and authority remain intact under build/phase2-runner-gnu-typed-provider.

Second cycle copied that exact rejected image privately (byte-compared), set
an explicit 8 GiB memory reserve with a 6 GiB enforced cap and one worker, and
attempted Hello outside the source inventory. It refused the untracked entry;
no unfrozen fallback was enabled. It also found a malformed workaround tag.

Third cycle corrected production tag grammar and used the tracked
windows_native_hello.spl fixture. Source freezing and object compilation
succeeded (4.2s), but linking failed on ___chkstk_ms and LLVM C API references.
The full worker stderr is preserved at
C:/Users/ormas/AppData/Local/Temp/native-build-stderr-50020-1.log; copy this into
lane evidence before cleaning temp. The compiler-rt archive does define
___chkstk_ms; pure GNU link selection/order requires investigation. The pure
link command supplies compiler-rt/unwind but no LLVM import library despite
using the aggregate archive containing Rust compiler LLVM functions.

No Hello executable ran. No runner, full CLI, release verification or merged
PR is claimed. All three renewed cycles are consumed; do not launch another
compiler/link repair probe without renewed scope. All processes are terminal.

Reviewed implementation replaces static optional Wasm imports with a leased,
exact-ABI dynamic transaction; native bridge calls real load/parse/void-free,
copies bounded output before releasing a handle, and leaves absence an error.
A GNU focused harness passed; an expanded single instrumented harness also
passed allocator-failure cases with bridge-only 100% line/81.25% branch coverage.
This is not evidence of a real installed Wasm parser or whole-runtime admission.
The failed COMDAT-only experiment was removed from production source and saved
under build/phase2-coff-workaround/rejected-metadata-source.

Parent review additionally limited lazy source-archive extraction to actual
GNU Windows targets (the surrounding cfg is host-only). Other Windows-host
cross-targets retain their original archive policy. Generated GNU entry/init
references are strong; no empty/zero fallback or unresolved override is used.

BugDB source-matched read-only audit confirms CRC32 but predicts loader failure
on headerless section6; 20 balanced-quote rows also have excess fields. They
are not valid multiline quoted records. Intended values require disposition;
no payload was guessed/discarded and canonical writes/readback remain zero.

## Final bounded follow-up, 2026-10-28

The GNU producer a757895813b3f6e31c31dead703ee4cd3e5434df75a138bfc7ad3ffed6a885fc
passes real Hello execution, version/unsupported-command checks, and frontend
smoke in both modes. Generic extern linkage and Windows command-length fixes
allow the full runner native compilation and link to finish. A later optional
SMF cache step hits the 16 GiB watchdog, leaving the outer build failed (88).
See `phase2_runner_optional_smf_memory_2026_10_28.md`. No canonical admission,
fullCLI verification, canonical BugDB write, or release readiness is claimed.

## Status 2026-11-08: fix-implemented-verification-pending

Root cause: the GNU runtime-owner projection ceded COFF definitions but kept the
old ar symbol index, which still advertised removed symbols and pulled members
with missing bodies. Fix 79261e409e9 (on release/1.0.0) rebuilds the index with
`llvm-ar rDs` from the selected Clang install and binds index mode + archiver
hash into the cache identity. Regression/prevention spec
`test/01_unit/compiler/backend/gnu_runtime_owner_index_rebuild_spec.spl`: 4/4 on
current source, 0/4 against the pre-fix source. Remaining verification: native
GNU Phase2 link + Hello run with a redeployed producer. The E-MONO-032 runner
failure described above is a separate defect, not this bug.

## Follow-up 2026-11-25: source `@workaround` markers retired into permanent architecture

Both source `@workaround bug=BUG-GNU-PHASE2-HOST-ALIAS-LINK-20261027` markers
were retired into permanent architecture rather than temporary workarounds:

1. `src/compiler_rust/compiler/src/pipeline/native_project/linker.rs`
   (`main_stub_c_source` / `compile_main_stub`): refactored from an inline
   `#if defined(_WIN32)` preprocessor splice in the ELF stub into an explicit
   `else if target.os == TargetOS::Windows` branch (matching
   `generate_init_caller` and lazy `libspl_objects.a` extraction) that declares
   `spl_main`, `__simple_call_module_inits`, and `rt_set_args` strongly and
   calls them directly so PE/COFF weak externals cannot bind `.weak.*.default`
   to absolute zero (`0x0`). Covered by new `linker_tests` in `linker.rs`.
2. `src/lib/nogc_sync_mut/sffi/scv_wasm_provider.spl`: dynamic resolution of
   the optional external `scv_wasm` provider via `DynLib` and the exact-ABI
   C bridge `spl_scv_wasm_parse_blob_copy` (`doc/04_architecture/scv_wasm_dynamic_boundary.md`)
   is the permanent boundary (static `wasm_rt_*` externs cannot link without
   an external `wasmtime`/`tree-sitter` provider). Hardened with O(1)
   `byte_len()`, embedded-NUL path rejection, `owned_output != 0` ownership
   transfer, and `test/01_unit/lib/nogc_sync_mut/sffi/scv_wasm_provider_spec.spl`.

Full GNU Phase2 native link + Hello qualification on a redeployed producer
remains pending as tracked above.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `gnu_runtime_owner_index_rebuild_spec.spl` passes 3/4 under `rc.71` (line 24 stale vs refactored `identity_parts.join(";")` in `llvm_native_link_runtime_owner.spl:354`). Remains `verification_pending` awaiting live GNU Phase 2 link + Hello.

## 2026-12-19 Windows x86_64 Fix & Verification (rel100-win-only-w4)

- Commit `56f314a8fe8e` (`windows_x86_64`, `TIP_SEED_SIMPLE` `e144ee68`, sha256 `ffa048e102343c43dbb2777f5b6a31983d169a84e443722d08d837b814c20402`):
  - Fixed `src/compiler/70.backend/backend/llvm_native_link_runtime_owner.spl:366` (`val identity` -> `var identity` in `llvm_runtime_owner_c_gnu_archive_v1` so line 390 `identity = identity + ";" + archiver_digest` compiles and executes without semantic error).
  - Synced `test/01_unit/compiler/backend/gnu_runtime_owner_index_rebuild_spec.spl:24` to check `"\"runtime-owner-gnu-c-v2\", \"abi-v1\", \"index=rDs\""` and `identity_parts.join(";")`.
- Live specs (`--mode=interpreter` on `TIP_SEED_SIMPLE`):
  - `test/02_integration/compiler/backend/gnu_runtime_owner_index_spec.spl`: 1/1 PASS (was 0/1 semantic failure before line 366 fix).
  - `test/01_unit/compiler/backend/gnu_runtime_owner_index_rebuild_spec.spl`: 4/4 PASS.
  - `test/01_unit/compiler/backend/runtime_owner_spec.spl`: 12/12 PASS.
  - `test/01_unit/lib/nogc_sync_mut/sffi/scv_wasm_provider_spec.spl`: 3/3 PASS.
- Live Windows GNU native checks:
  - `C:\dev\wt\win-only-20261219\bin-out\hello_test.exe` (`rc-1.0.0-rc.71` GNU target) ran cleanly (`hello`, exit 0).
  - `TIP_SEED_SIMPLE native-build --target x86_64-pc-windows-gnu` on `hello.spl` linked via `x86_64-w64-mingw32-clang.exe` (`714 KB`) and ran (`hello cross`, exit 0).
- Remains `verification_pending` under `blk_w4_gnu_phase2_redeployed_link` awaiting rebuilt pure-Simple Windows GNU compiler binary carrying `56f314a8fe8e`.

## 2026-12-19 W3B/W3AB Closure Verification

- Rebuilt `simple-stage2-gnu.exe` (SHA-256 `0389ffdc3cf73847b0ebc3f6a213879292ecdb2ab6581a368f244c7d6dcfc8c2`, at `e9c3d04cb8376d5e689bb91a4cc43e8877a7450e`) compiled `combined_w3b_native_probe.spl` via `native-build --source src/lib --backend llvm --threads 1` and executed cleanly (`PROBE_BUILD_RC=0`, `PROBE_NATIVE_RC=0`, `windows native hello`).
- `test/01_unit/compiler/backend/gnu_runtime_owner_index_rebuild_spec.spl` (`4/4 PASS`) & `test/01_unit/compiler/backend/runtime_owner_spec.spl` (`12/12 PASS`) on `TIP_SEED_SIMPLE` (`8732be83efb6ed021080e696c1a68a8d9c01d1b8`, SHA-256 `ffa048e102343c43dbb2777f5b6a31983d169a84e443722d08d837b814c20402`).
