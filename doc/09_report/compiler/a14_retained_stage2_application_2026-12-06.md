# A14 blocked FP64 matrix multiply — exact retained Stage2 application diagnostic

Date: 2026-12-06. Linux x86-64 (WSL). **Diagnostic only, not admitted product
performance.** This is a normal native-build application task, not isolated
kernel timing or a full element-by-element execution oracle.

## Provenance and actual runtime closure

Smoke run `47627857821`, attempt 1, source commit
`676eb35feeaf2c7c35576942681accd2d67ea7b5` (source snapshot SHA-256
`95a260a2c64da5da27e0b787a2ac25acd6456908c2d50efe59ce19404a5da56e`).
The overall smoke timed out in its CLI qualification; this retained Stage2
candidate remains rejected. Exact compiler SHA-256
`ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`;
matching diagnostic capsule identity
`8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`.
Both receipts and every retained archive digest matched.

The exact existing matched A14 kernel source
`src/app/compiler_perf/matched_matmul_f64.spl` SHA-256
`33a4f946f75c631efa51211c1d916b953339193680cae6acdc83a438171de26c`
and official Simple CLI fixture SHA-256
`0616121384e212f702a6d3f1ae865f618691736763eec4431c8bcf656044893c`
were compiled without changing the fixture. C and Rust peers are their pinned
same-commit official fixture sources, SHA-256
`b046e97f5222fab24603452f3ddb12cfe6236c7bf5d1850f5f2340ab5315a5a0` and
`b8f3fbf32c026e4b4aa3ab8d525d656a2d8b9b2f8d621ac41450f5db3b235c1b`,
respectively. The generation formulas, block size 16, FP64 accumulation order,
and digest semantics are unchanged; no fast-math/reassociation was requested.

The retained compiler first emitted object
`a16c02feaa99f065eb1ac11636b1b74dc8b89b7a6cb22a8d001029c115625423`.
A manual capsule-archive link against that object did not succeed: it
selected Rust runtime symbols from native_all but pulled in unresolved
LLVM/C++ dependencies and timed out after 90 seconds. No executable or
performance value is admitted from that attempt.

The successful separate **normal** native-build used LLVM, prod/standard,
one-binary, entry-closure, one thread, explicit matching `core-c-bootstrap`
runtime path; the normal source-driven owner selected supplemental canonical
C objects from Git archive paths `src/runtime`,
`src/compiler/70.backend/backend_plugin/abi` and `tools/counterpart/sdk/c`
at the exact same source commit. The archive SHA-256 was
`c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`
and the retained canonical C object cache tar SHA-256
`bea22b85403460861ca1ccb1e1587986e827b37476349b40b4d7ba778cf20c00`.
The diagnostic build returned 0 in 70.2108 seconds (direct native-build invocation including its own source/cache
work, observed by the controller; Git archive staging was outside that
invocation, and application timing was separate).

Observed inotify opens of both verified private capsule archives establish
that the normal build opened them; **neither archive was an argument to the
actual final mold link**. Captured actual mold argv has 89 arguments and
56 private object inputs, including the entry shim. Inspecting the captured
input symbol definitions identifies the actual linked C provider, not the
failed manual link's Rust archive:

| Captured input | SHA-256 | Relevant ownership |
|---|---|---|
| Kernel object | `ea25e53c1a0ecaeb11bc70091560d8f5ddb3c781068a327c87068c7949f4132b` | A14 multiply + digest; multiply 1667 bytes |
| `runtime_native.o` | `7f3171588364e6d3d734a13339cb0a70e11eb02c7c15dc6223d7d444b4ee706e` | array length, packed f64 allocation, typed at/push/set/free |
| `runtime_core_intrinsics.o` | `e82001091185b9a58344e9795c2bdab6f58158cda7366a8f78367ed76cfc64d7` | bounds check |
| `runtime_legacy_core.o` | `9e4bdc2bac8cd9f7f8d41dee6adb8b65005c130a5b9bc6c7801eaa2580d5cae0` | additional canonical runtime input |
| `simple_entry.o` | `1430029f379c40d3ac03d9121f277aa29749b250baacbccd4a7551ffd41fab0a` | actual generated entry |

The final ELF retains `.symtab` and `.strtab`; its symbols are localized,
not absent (plain `llvm-nm`, without the global-only filter). Local text
symbols include the multiply at 0x6970 (1667 bytes), digest at 0x7000,
array length at 0x85d0, typed f64 get at 0x9570, and bounds check at
0xb410. The captured input definitions establish their owner; an input
definition such as unused `rt_array_free` need not survive section GC.
This is not Rust/archive binding. No historical runtime substitution.

## Application correctness

Each lane emitted exactly `matmul_f64=<digest>\n` and exit 0, with empty
stderr, for these independent integer-scaled matrix digest oracles:

| n | Digest |
|---:|---:|
| 0 | 0 |
| 1 | 40072 |
| 2 | 798659542 |
| 16 | 365470390 |
| 17 | 914254697 |
| 32 | 52531990 |
| 128 | 460280814 |

Missing argument, `01`, `-1`, `513`, and two arguments all returned exit 2
with empty stdout/stderr. All 36 control calls passed across the three
languages. The independent oracle computed each expected cell in integer
units of 1/64, then the exact digest, but the CLI exposes only the digest;
this is not independent per-cell observation of the Simple output array.

An evidence-writer exclusive-create error stopped the first control
controller after its first successful n=0 observation. The completed run
reused the exact retained Simple executable (no rebuild) and rebuilt only
the two reference executables, both byte-identical to their original
identities. The first successful observation was retained, not repeated
as a new independent one.

## Measured application task

Direct fresh processes, warm artifact state, pinned CPU49, monotonic
controller, nine interleaved observations per size/language (81 timed
calls). Included process creation/termination, argument parsing, matrix
construction/multiplication, digest and exact stdout capture. Not time to
main, not a warmed persistent process, not isolated matrix throughput.

| n | Simple median ms | C median ms | Rust median ms | Simple/C | Simple/Rust |
|---:|---:|---:|---:|---:|---:|
| 17 | 2.3415 | 2.0656 | 2.4641 | 1.134 | 0.950 |
| 32 | 2.6081 | 2.1212 | 2.5286 | 1.230 | 1.031 |
| 128 | 25.2656 | 2.9595 | 5.0408 | 8.537 | 5.012 |

At n=128 the observed min/max ranges in ms are Simple 24.2182–26.0108,
C 2.7455–3.9525, Rust 3.9480–5.6243. Small sizes include substantial
process overhead. This sample cannot establish reliable tails. The emitted
kernel still contains conditional bounds/typed getter fallback calls and
repeated length/representation guards; static disassembly does not show
which fast path was actually taken or prove a specific causal time cost.

| Artifact | File bytes | SHA-256 | DT_NEEDED |
|---|---:|---|---|
| Simple | 75,944 | `f56a15bae76ebe3fc133796cc8e8f96dd63385c1ffd6247ba1cd4c3ea8a002a2` | libc, ld-linux, libm |
| C | 16,248 | `d2a324ee52e924a216be34c69ba52738e8ec183cedc805bf3804c3e6572b4011` | libc |
| Rust | 4,495,424 | `1065513ceebe88834087c6a06681a73fd415e91ccc161f870a1d227cc95b8720` | libgcc_s, libc, ld-linux |

File sizes are not complete deployment closures or running RAM. No
lifecycle memory metric was collected in this task.

Evidence root: `C:/dev/wt-perf/a14-matching-capsule-20261206/`.
`execution/` retains the first emitted object; `execution-resume/link.log`
records the failed manual link. `normal-application/` contains
`verified.json`, `source-runtime.json`, `a14-normal-build.process.json`,
`archive-opens.json`, `runtime-cache.json`, `capture-4510/{args.json,inputs.json,*.o}`,
`final-input-symbol-owners.txt`, `final-elf-symbols.txt`, `normal-kernel.disasm`,
`a14.elf`, `c.elf`, `rust.elf`, `resume-artifacts.json`,
`resume-environment.json` and all 117 exact observations in
`application-calls.ndjson`. The controller sources are `normal.py` and
`normal-resume.py`. Full current release admission, cross-target and
isolated kernel qualification remain open.

## Dynamic guarded-path attribution (separate diagnostic)

The captured 56 actual private objects and mold arguments were replayed
without a new Simple build. The replay produced the **byte-identical**
75,944-byte original ELF SHA-256
`f56a15bae76ebe3fc133796cc8e8f96dd63385c1ffd6247ba1cd4c3ea8a002a2`.
A separate diagnostic link added a forwarding C wrapper object and
mold `--wrap` for eight existing runtime functions. It retained the same
captured canonical runtime objects; it did not replace the runtime or
instrument the clean application result. The distinct diagnostic ELF
SHA-256 is
`af1d040583474f891b7cab4e71bf7fdd08a7ff1775be9329adae4cb1096021cd`.

Each wrapper forwards its exact actual ABI arguments and return value to
the real linked function. The return PC is attributed to the existing
1667-byte multiply function or 211-byte digest function. All linked wrapper
call instruction return offsets matched the original object relocation offsets
(+4 from the relocation field start); every counted multiply/digest call
was attributed to one of those actual sites. Two external generic get
calls per invocation were excluded from those columns. Three packed
allocation calls and the expected
three typed pushes per input cell were positive controls. All five
instrumented outputs matched the independent complete CLI digest oracle
and exit 0. Diagnostic stderr is counters, not the original stderr contract.
No diagnostic timing is claimed.

| n | Multiply packed allocations | Multiply typed pushes | Multiply length/get/set/bounds fallback calls | Digest length fallback | Digest generic get + float decode (each) |
|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 0 | 0 | 0 | 0 |
| 1 | 3 | 3 | 0 | 0 | 1 |
| 16 | 3 | 768 | 0 | 0 | 256 |
| 32 | 3 | 3072 | 0 | 0 | 1024 |
| 128 | 3 | 49152 | 0 | 0 | 16384 |

The initial n=0 controller incorrectly expected a dynamic digest length
helper call, but its emitted guarded length fast path bypasses the call.
The revised controller reused the same already-linked diagnostic ELF,
retained the n=0 observation, verified every actual linked wrapper callsite,
and completed the remaining four controls. No relink or n=0 repeated
observation was required.

For this actual packed-array workload, the multiply executes the guarded
direct path throughout: absent fallback calls are not merely inferred from
a packed allocation name. However, the repeated inline kind/tag/flag,
length/index and data-pointer checks remain in the O(n³) loop. The digest's
generic boxed-value path adds n² `rt_array_get` and
`rt_value_as_float` calls despite a static [f64] input. This identifies two
different optimization opportunities, not two separately measured costs.

Evidence: `wrapper-diagnostic/{wrap.c,replay.py,resume.py,execution/}`
under the root above. `replay-identity.json`, `link-authority.json`,
`static-return-pcs.json`, `linked-wrapper-pcs.json`,
`resume-controls.json`, `counts.tsv`, `summary.json` and linked
disassembly preserve exact artifact/callsite evidence and raw counts.

## Existing optimizer ownership and current evidence limit

Inspected the emitted producer source and unchanged owner paths. The
existing LLVM dense helpers in
`src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl`
retain a checked slow path for nonmatching runtime representation or
invalid index. Removing guards solely from static [f64] is not safe.

The existing `src/compiler/60.mir_opt/mir_opt/loop_licm.spl` structure-
mutation classifier does not list the actual `rt_typed_f64_at`,
`rt_typed_f64_set` or `__simple_intrinsic_bounds_check` symbols. That is
a concrete source-level gate to investigate, not evidence that changing
the list alone will activate or correctly transform the measured loop.
In particular, the Rust provider's generic setter fallback can unpack
foreign values, changing backing/representation. Blanket whitelisting
setters cannot justify hoisting data pointers or representation checks.
The existing fresh byte-array proof is a narrower read-only U8 proof, not
a mutable multi-array F64 proof.

The safe direction is an existing-optimizer, dominance/alias/effect-scoped
proof for fresh local packed F64 arrays, frozen length/backing after
construction, no escape/unknown calls or shape-changing stores, checked
index arithmetic and zero-trip behavior. The original guarded path must
remain for unproven types, layouts, aliases, mutation or range. Preserve
strict FP accumulation order and fallback error semantics. Do not infer
no alias from static F64 type, or bypass bounds merely to match C.

Separately, in `src/compiler/50.mir/mir_lowering_stmts.spl`
`lower_for_array_indexed` currently selects checked typed getters for
U8/U32/U64 but not F64. The measured digest uses generic get and float
decode accordingly. A narrow candidate should select the **existing**
checked `rt_typed_f64_at` only for proven exact F64 element MIR type,
excluding erased/generic and real struct-name overrides; use its actual
double return type and preserve packed/boxed fallback semantics. Reuse
the existing typed access owner, not a new unchecked indexing ABI.
Acceptance must exercise actual emitted MIR and native packed/boxed data,
generic/record and unsigned paths, empty/zero-trip and mutation/size
behavior; no new compiler option may bypass its environment/cache
identity or become active without verification.

One exact diagnostic object build requested
`SIMPLE_KEEP_LLVM_IR`, `SIMPLE_LLVM_KEEP_STAGE` and `SIMPLE_KEEP_MIR`.
It emitted the identical prior aggregate object SHA-256
`a16c02feaa99f065eb1ac11636b1b74dc8b89b7a6cb22a8d001029c115625423`
but retained zero .ll/.bc/.mir files; no actual MIR/LLVM dump is claimed.
See `ir-capture/execution/`.

The bounded actual frontend→HIR→MIR owner component probe against the
same retained compiler/runtime attempted the existing lowering API and
serialized MIR, without changing producer source. First, exact selected
Git source roots lacked four tracked external example alias targets;
SCV rejected `src/app/cmm_lsp` before compilation (child 1,
18.896 seconds). One material recovery included all four exact Git
target trees and preserved their tracked aliases; SCV admitted 17,490
entries and selected a 640-file component closure. The 4 GiB address-space
/120-second native-build cap then expired (child -15, no artifact);
last logged parse progress was 50/640. The HIR worker profile additionally
refused an unsupported `SIMPLE_WORKTREE_STORAGE_ROOT` environment key
and fell back to in-process serial lowering. This bounded attempt did not
reach an executable lowerer test; it does not establish a MIR semantic
failure. No stubs, fake optimizer output or full compiler build followed.
Evidence: `C:/dev/wt-perf/f64-for-in-current-component-20261206/`
(`baseline/`, `baseline-alias-recovery/`, exact source authority and
terminal logs). Production lowering and loop proof remain pending actual
producer/component verification.
