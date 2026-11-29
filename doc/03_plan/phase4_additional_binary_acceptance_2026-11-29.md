# Additional Phase 4 binary acceptance

Status: implementation in progress; no additional artifact is accepted yet.
This extends the six-tool effort without redefining full Phase 4 completion.

## Producer and build owner

Reuse the workflow's qualified Phase >=3 producer, exact toolchain receipts,
host and GNU-target Hello gates, normal resource policy, and per-tool caches.
The canonical P4b owner already builds test/build/MCP/LSP essentials with
core-c-bootstrap outside strict Stage 4 mode. Eligibility does not prove a
successful build or execution. Preserve failed attempts and exact hashes.

The additional inventory is:

| Artifact | Source entry | Initial binary gate |
|---|---|---|
| simple_test_runner | src/app/test_runner_new/main.spl | Real green/red/zero calibration fixtures with a distinct qualified compiler |
| simple_build_runner | src/app/buildrunner/main.spl | Environment digest and positive/negative canonical manifest validation |
| serial_mcp | src/app/serial_mcp/main.spl | Held-open protocol inventory and actual invalid-argument response |
| sj | src/app/sj/main.spl | Real dependency identity and read-only Git operations in an isolated repository |

Each tool has its own finite matrix job and uniquely named retained artifact;
the 45-minute compile limit cannot consume the budget of later inventory
entries. Different jobs use separate runners/caches. A full inventory has ten
tool rows per selected platform; focused dispatch has one. The codec-only
diagnostic has one row per selected platform. Source path filters cover all
four added applications.

The workflow passes explicit artifact and compiler paths to the checker.
Source-mode wrappers and checker subprocess fixtures are not product evidence.
Record the executed operations and their coverage limits in SDN receipts.

## Remaining acceptance beyond initial gates

- Test runner: assert body markers, execution counts and expected exit codes,
  including rejection of no executed assertions. A runner must not select
  itself as its compiler. Phase >=3 native-build qualification alone does not
  establish interpreter capability: require actual independent `run FILE`
  execution before calibration and report failure as a missing prerequisite.
- Build runner: execute a real settled manifest through the canonical Hello
  owner and verify its output, target, manager/worker, compiler/runtime,
  manifest-writer and memory receipts. Offline manifest validation does not
  establish actual worker execution. The existing Linux cgroup integration
  fixture is not Windows evidence.
- Serial MCP: both wire transports and real device or loopback I/O remain
  necessary. Parameter validation does not establish serial I/O.
- SJ: preserve installed Git/JJ identities; source-mode logging specs do not
  establish the packaged executable's process behavior.
- All binaries: inspect actual imports/dependency closure and run the intended
  artifact, rather than an installed tool with the same name.

## Full CLI boundary

The canonical full CLI owner sets SIMPLE_BOOTSTRAP_STAGE4=1 for both debug and
release builds. Changing its link mode does not remove strict capsule
admission. The first Windows gap is stage4_compiler_backfill_archive_file in
stage4_symbol_closure.spl, which rejects Windows before archive construction;
the object-format policy also admits only ELF/Mach-O.

Existing LLVM COFF diagnostics show that symbol renaming leaves definitions
external, objcopy localization is unsupported, and LLD rejects relocatable
linking via -r. No equivalent admitted shortcut was found. A real COFF
relocatable writer needs raw auxiliary-record preservation, section/symbol
index remapping, relocation rewriting, cross-object reference resolution,
true private STATIC definitions, COMDAT/weak/bigobj handling, exact public
manifest admission and unchanged constructor/TLS rejection. The existing PE
image linker is not that writer.

Do not claim the codec probe, standalone tools, an ordinary main compilation,
or a linker flag change proves full CLI admission. Once a full CLI exists,
run the canonical stage4 self-verification, essential-tools smoke, and
test-runner body-execution checks against that exact artifact.

The exact retained RC68 producer (SHA256
35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f)
confirms this boundary. Its source-bound provenance declares phase 3,
cli_role bootstrap_only, and bootstrap_main.spl at source 56ad7d154571. Actual
`--help` exposes compile/native-build only. That exact source's unmarked run
command is unsupported; marked run is restricted to internal worker entries.
It is eligible to build the runner, but cannot be its interpreter-calibration
compiler. Do not interpret that acceptance prerequisite failure as a runner
regression or bypass it with a seed or worker marker.

## Ownership and checks

Root owns workflow integration and final review/merge. The mingw_triage lane
owns the additional checker and its focused regressions; msvc_triage reviews
runtime/COFF boundaries. No release tags or publication are authorized here.

Workflow YAML and all 13 Bash blocks passed syntax validation after the matrix
scheduling changes; independent wiring review found no remaining substantive
issues. The updated additional-checker suite passed 20 regressions, including
the real compiler run preflight's unsupported-command/wrong-output handling
and prerequisite classification. These subprocess fixtures test the checker;
they are not native product acceptance evidence.
No additional native artifact is accepted. Full compiler/lib/MCP verification,
the source-ledger baseline concern,
full CLI admission, and all requested binary acceptance remain incomplete.

## Native attempts and backfill evidence

Frozen source a2c858357cd has focused native attempts for Serial MCP
(46265951105), BuildRunner (46265953847), and test runner (46265956690).
These are pending, including the expected need for a compatible interpreter
compiler before the test runner's actual calibration can start.

The raw backfill diagnostic is a separate manual mode of the existing tools
workflow, with all tool/plugin jobs disabled. It builds only the dedicated
compiler-backfill staticlib through canonical Windows GNU -> Rust gnullvm
mapping, the pinned Rust/LLVM-MinGW authority and CRT flags. It retains raw
archive bytes and inspection output with source/tool/archive hashes. Five
byte-parser regressions passed; actual Windows execution is still pending.
Raw archive startup-section presence is not a retained-closure verdict. The
eventual capsule must resolve its real retained providers and pass unchanged
public/private-symbol and startup-section admission. No capsule PASS is
inferred from building or inventorying the archive.

The shared T32 CLI source/checker repair is also carried here: use the existing
standalone entry, propagate dispatch failures, and require native help,
offline lookup, and unique invalid-command rejection. Its 21 checker
regressions passed; a rebuilt artifact is still required.

## SJ execution repair

Source-backed review found that explicit raw Git returned its translated plan
text rather than running Git. Execute only immediate --version/version,
status and rev-parse through the existing bounded process facade, preserving
original argv, policy/lease checks, exact text output and child exit status.
Global prefixes, mutations and other raw Git verbs remain unsupported for
execution; translation-only APIs and JJ behavior are preserved. Git-owned
options after the raw boundary must not be consumed as SJ logging options.

Five actual-owner integration scenarios and two argv regressions were added.
Review caught and corrected a fixture that used a disallowed global prefix.
Whitespace checks and independent source/API review passed. The Simple specs
are unrun because no compatible qualified interpreter is available; the
explicit native SJ checker must still pass after compilation. This initial
read-only subset does not establish full SJ/JJ acceptance.

## Actual dependency and failure evidence

Run 46266184587 successfully built the canonical raw backfill at b21b29821d8.
The downloaded 17,975,576-byte archive matches SHA256
aecf40957f57d15b74c4185c146661ff6595d77233fb112cab065c5362d7fc61.
It contains 352 classic COFF objects, one short import and no bigobj objects;
eight raw TLS section kinds are present. This is actual build/inventory
evidence, not capsule admission or a retained-closure verdict.

The bounded compiler rung 46263409535 failed native linking before a new
compiler or Hello qualification existed. The data reader is no longer an
undefined symbol; seven privileged port functions remain. Actual objects and
initializer roots trace those references through the freestanding dynamic
library -> VMM -> HAL -> port owner. No candidate PHASE or admission was
published. A hosted import-selection repair is being verified separately.

The file-worker route was actually selected in focused T32 LSP and MCP jobs,
but it produced zero MIR verdicts. T32 LSP's first error is claim-publication
failure, not 139 independent source errors. Its relative queue and fork
marker lengths support an overlong-relative-path hypothesis; Windows rename
already uses the wide API. The new native diagnostic calls the unchanged
production claim owner in four relative/absolute plain/fork cases and two
parent-gated processes competing for one immutable claim. All results and
markers are retained; any publication failure remains nonzero. Nine checker
regressions passed. Actual native execution is pending.

The failed focused CMM producer selection cannot be assigned to authentication,
network or provenance from the old receipts because release/version stderr
was discarded. The resolver now retains bounded redacted operation/exit
records without changing selection, floor, provenance, Hello or fallback
rules. Its existing shell fixture passed all 15 checks. The previously
accepted CMM binary is not being rebuilt merely to repeat that green gate.

The hosted dynlib repair is committed as 84283edff6d. It uses the existing
early @when branch selection with the same baremetal-or-SimpleOS predicate,
preserving the original kernel import and hosted fallback implementations.
The non-arch @cfg discovery limitation is explicitly recorded. One canonical
selector boundary test passed 18 production-source OS/architecture cases;
full parser/SSpec execution remains pending. Bounded unpublished Windows rung
46269026948 is now checking the actual native link and Hello qualification.

The ledger probe runs separately on native MSVC and MSVC-hosted MinGW rows.
This tests the failing producer's host ABI and the GNU runtime independently;
the cross-target environment transition is applied only to the latter. Both
rows retain actual claim and marker observations with distinct artifacts.
No result is inferred across CRTs, and no diagnostic flag admits a compiler
or a Stage 4 capsule.

The first GNU ledger diagnostic stopped in checker regressions before
toolchain setup or native compilation: temporary fixtures were on C: while
the checkout was on D:, making relative-path length calculation invalid.
The five filesystem fixtures now use WORKSPACE/build and assert that parent
and drive; all ownership/key/loser rejection assertions remain. The changed
nine-test suite passed once. That failed job supplies no native claim evidence.
The corrected candidate must execute the actual probe before any path
hypothesis or publication repair is claimed as confirmed.

Corrected run 46271353028 compiled and executed the production-owner native
probe on both Windows ABIs. Both relative plain claims passed; both relative
fork claims returned publication error -3 on a 283-character relative marker
path (302 absolute). Both absolute cases passed. Each actual two-process CAS
had one winner and one held-by-other loser, matching durable records and
cleaned loser indices. Overall diagnostic FAIL correctly preserves the raw
relative-fork limitation. This confirms the path hypothesis in the unchanged
claim owner; it is not embedded-RC68 execution or compiler admission.

Tool recipes now bind and retain absolute native cache paths while the
coordinator source fix is implemented. T32 MCP's controlled absolute attempt
hit a distinct frontend AV before MIR publication, so it did not test this
publication boundary. CLI, Serial MCP and SJ previously reached that boundary
and can now exercise the recipe change. The test runner also needs its
separate interpreter-capable compiler after compilation. No worker/resource,
hash, ownership, no-replace or admission gate is relaxed.
