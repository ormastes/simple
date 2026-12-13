# SCV untracked reconciliation exceeds Windows argv limit

Status: FIX IMPLEMENTED, VERIFICATION PENDING (native). Observed 2026-12-01. Read-only reproduction by Astra.
No native target qualification is claimed; see the 2026-12-13 note at the end.

Producer: pure-Simple Stage 2 SHA-256
`658d1176189bcc0f07798c4498c157b95b6e19357818f465e4242f2c2f1607ee`.
The retained source owner is `src/app/compiler_entrypoint/inventory_events.spl`
near line 1015 in the producer snapshot and line 1047 in the reviewed tree.

The inventory was cold-initialized while the worktree's sparse index was
incomplete. Its cursor retained 15,440 supposedly untracked source identities.
After checkout completed, only the two newly authored candidate specs remained
untracked, and both already existed in the retained membership. The reconciler
classified the other 15,438 paths as removed and attempted to determine their
tracked status using one literal `git ls-files --cached -- <paths...>` call.

Reconstructing that exact read-only command produced 894,537 command-line
characters. Windows rejected process creation with error 206 before Git ran.
The compiler emitted `SCV-E-ADMISSION: untracked-membership-reconcile-failed`.
Candidate additions alone do not explain this failure; the previously incomplete
index and the unbounded reconciliation argv do. This does not diagnose the
independent native codegen wait.

Preserve the old CURRENT cursor, membership digest
`0396c5617733e3755f591b57132c0ed3a467d5f20580494eda36db342a8cca94`
and its `.paths` blob as reproducer inputs. Do not delete candidate specs or
invalidate every cache. Begin inventory initialization only from a stable,
complete index. A future qualified diagnostic may use the supported explicit
SCV cold-init/source-authority refresh mechanism while retaining old evidence.

Repair proposal: bound literal pathspec batches by platform command-line size,
check every subprocess result, preserve unexpected-path rejection and error
precedence, and retain the original process-creation reason. Regress empty,
addition-only, removed, now-tracked, quoted/CR/unexpected output and large
Windows inventories with a real owner-path test and no admission bypass.
The present native-build investigation exhausted its six-attempt budget;
this report does not authorize another build or mark the defect resolved.

### Prepared repair, parallel SCV lane (not yet executed)

`inventory_git_batches.spl` plans ordered literal pathspec batches using the
runtime argv encoder's conservative `2 * UTF-8 byte length + 4` estimate for
every argument. The 6,000-unit soft budget includes root/fixed arguments and
a 1,024-unit allowance for the resolved executable/framing. It is a batching
policy, not a guaranteed platform limit: the process owner resolves the actual
executable, and an indivisible oversized path is passed alone for existing OS
validation rather than rejected by a new path-length rule.

The planner is used to select one query, not to execute sequential live-index
batches. Small requests retain the exact literal-name query and its unexpected
row rejection. When the plan exceeds one batch, one `git ls-files --cached`
query covers only validated selected families (`src`, `test`, or
`examples/10_tooling`). Its response rejects quoted/CR/malformed/out-of-family
paths, then projects exact removed-name membership. All results therefore
come from one Git process's index view rather than incompatible successive
live indices. Deletions retain original order and are built only after this
query succeeds. No index copying or Git mutation is introduced.

The large-request fallback reads more tracked names than the former intended
exact query. It avoids a full repository scan by retaining the selected family
scope, but a large family can exhaust the existing output/time budget and fail
closed. This correctness tradeoff is not a measured speed improvement.

The read-only query retains one monotonic 120-second scheduling/capture budget and an
aggregate 16 MiB captured stdout-plus-stderr budget. Each query requests one
extra byte and rejects captured totals above the remaining budget before
parsing any rows. This rejects even a complete-line prefix returned by a
legacy truncating owner. Current C text capture instead retains head/tail
with an inserted truncation marker; no exit-status-only completeness claim
is used. The ordinary text capture entry accepts the extra-byte limit; the
separate raw-byte entry's 16 MiB argument restriction is not this route.
It checks the deadline before and after each owner call, rejects backwards
samples, and guards deadline-addition overflow. Clock provider failure retains
the existing time owner's fail-closed behavior. The existing process facade resolves tools before checking its
admission deadline; POSIX resolution invokes unbounded `which`. This repair
preserves that limitation and does not promise a hard whole-operation wall
deadline. No CURRENT or membership blob is changed by the query helper.

Prepared regression sources:

- `test/01_unit/app/inventory_literal_pathspec_batches_spec.spl`: empty/single,
  ordered and duplicate names, command estimate, Unicode/quote/root accounting,
  oversized singleton, exact response validation, and complete-line/combined
  capture-budget boundary rejection, plus family-scoped exact projection and
  invalid/quoted/CR/out-of-family response rejection.
- `test/02_integration/app/inventory_literal_pathspec_batches_git_spec.spl`:
  actual staged Git names beyond the soft command budget, literal brackets/spaces, deletion
  ordering, and missing-repository failure through the production owner. The
  fixture claims its root through the existing portable `secure_temp_dir`
  owner (exclusive private directory creation), and aborts explicitly on any
  setup failure. Before any fixture writes, it queries the installed Git's
  `rev-parse --local-env-vars` inventory and refuses any inherited selector
  (plus `GIT_TEMPLATE_DIR`) using canonical `env_get_nullable` presence checks.
  A nonempty PATH lookup is a mandatory positive control before trusting any
  absence result. Execution additionally requires an identified current-source
  nullable-environment provider whose empty-versus-unset behavior is qualified;
  the positive control alone cannot prove those semantics. Retained RC71 is
  not admitted to qualify this fixture/provider path. This prevents Git init/add from selecting an ambient
  repository/index/object store. It introduces no platform conditional or Unix executable. The
  fixture is retained as evidence; this spec performs no recursive deletion.

These sources have not been run in this lane. They supply no PASS, native
execution, performance or complete Windows reproduction claim. The original
CURRENT cursor and membership blob remain preserved; no cache invalidation or
admission bypass is part of the repair.

### Retained RC71 validation blocker, 2026-12-02

The retained self-hosted RC71 executable (SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`)
executed the capture-budget scenario successfully: five expectations, receipt
1 passed / 0 failed. The following empty/single planner scenario then exited
1 with `error: failed to run -c snippet`; it did not complete the pure suite.
That passing scenario has not been rerun.

Two finite diagnostics supplied additional boundaries, as observed by the
integration owner:

1. A minimal function returning an empty `[[text]]` completed and its assigned
   result's length was 0. The real planner printed its before-call marker but
   did not reach its after-call marker. This does not support blaming general
   nested-array return syntax.
2. The instrumented planner diagnostic printed direct argument cost 8, entered
   the fixed-argument loop, printed first argument `-C` and its cost 8, then
   failed before another marker. The remaining interval includes
   `fixed = fixed + cost` and advancement to the next iteration. It does not
   isolate either operation as the root cause, or establish a native ABI defect.

The diagnostic sources are retained under
`build/jit-loader-evidence/parallel-scv-diagnostic/` as
`inventory_empty_batch_diagnostic.spl` and
`inventory_empty_planner_trace_diagnostic.spl`. They are diagnostic statements
for the `-c` wrapper, not production specs or performance evidence. Their
execution was coordinated by the integration owner; this implementation lane
did not execute them. The generic CLI error hides the underlying non-success
result, so a compiler/interpreter-owner diagnosis remains required. No grammar
workaround, array rewrite, or unsupported full-suite PASS is claimed here.

Subsequent source diagnosis found an existing canonical owner defect and landed
repair, rather than a new nested-array/frame defect:
[HIR interpreter desugared merge bug](hir_interp_desugared_merge_unresolved_2026-12-01.md),
commit `f6d615c52db`. The old frontend's Pattern B rewrites
`x = x + <identifier>` into `x.merge(identifier)`, while the retained HIR
interpreter lacks that merge arm. This strongly explains the observed interval
around `fixed = fixed + cost`, but the generic CLI failure did not expose the
underlying runtime error and therefore does not independently confirm that
cause for this binary. A fresh identified runtime containing the landed repair
is required to qualify the new source. The production expression remains
unchanged; no grammar workaround or new frame-bug claim was introduced.

## 2026-12-13 Windows seed verification

The batching repair above is in the tree. Its real-Git integration spec still
failed on Windows: `private fn time_now_micros of module sffi/time.spl is not
visible to inventory_events.spl`, so the owner path could not run at all. The
function is now `pub`. On the Rust seed (interpreter):

- `test/01_unit/app/inventory_literal_pathspec_batches_spec.spl` 7/7
- `test/02_integration/app/inventory_literal_pathspec_batches_git_spec.spl`
  0/1 before the `pub` change, 1/1 after

Still pending: a native Windows SCV run over a large inventory.

Review note (2026-12-13): `pub` is a workaround, not the root fix.
`inventory_events.spl` imports `time_now_micros` through `io.time_ops`, which has
its own `pub`, fail-closed copy. The Rust seed instead bound the name to the
private twin in `sffi/time.spl` (probably via the glob in `sffi/__init__.spl`).
The seed name mis-binding is still open, and which body the inventory code now
calls is unverified (the `sffi` one has no `E-SFFI-TIME-003` panic).
