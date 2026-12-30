---
name: spipe
description: SPipe Skill — runner/docgen/process around executable SSpec `.spl` scenarios. Step-based SSpec test writing, matchers, file structure, and doc generation. Use when writing or editing `*_spec.spl` test files, debugging matcher failures, or scaffolding from `.claude/templates/spipe_template.spl`.
---

# SPipe — SSpec Runner and Docgen Process

## Bootstrap failure collection

For one-thread crash diagnosis, host CUDA policy, RAM cache-parent staging and
owned-process finality, use [native staging and terminal evidence](../../doc/07_guide/tooling/bootstrap_native_staging.md).
A compile last-line/exit/object-size observation is not an SSpec verdict. Preserve
actual test counts, stopped bug records, campaign Phase 3 priority and the full
CLI command-owner gate; authored fixtures remain unexecuted until observed.

For cached per-file continuation and manual link diagnosis, use
[cached object continuation and early linking](../../doc/07_guide/tooling/bootstrap_failure_collection.md#cached-object-continuation-and-early-linking).
Keep tagged workarounds separate from permanent fixes; create a reproducing
scenario and similar prevention scenarios, with authored tests clearly marked
unexecuted until the real runner executes them.

Stage 2 native miscompile classes seen in Phase 3 (symptoms, workarounds, status):
[catalog](../../doc/07_guide/compiler/robustness/stage2_native_miscompile_classes.md).

For bootstrap build/test sweeps, continue independent scenarios after failures
and collect terminal results. A usable artifact plus minimum sanity permits
diagnostic continuation; failed qualification still prevents admission and
release. Follow the
[shared collection policy](../../doc/07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

SPipe is the process layer. SSpec is the executable `.spl` scenario authoring
surface. New manuals should be written as step-based SSpec scenarios and run or
mirrored through SPipe.

> **Modern SSpec** = a spec written *manual-first* so docgen produces a
> professional scenario manual, not a test log: user-voice `"""..."""`
> docstrings, outcome-named `it` blocks, imperative `step("...")` calls,
> capture evidence, `@manual_section` grouping, and `@req` traceability. A terse
> spec still generates a correct skeleton (screens + steps) but no explanations —
> the generator assembles, it never invents prose. Do NOT ship the anti-patterns
> in `doc/07_guide/infra/sspec_antipatterns.md`.

> **Run specs on the pure-Simple self-hosted binary, not the Rust seed.** The
> SPipe runner, docgen, and every `bin/simple test`/`run` invocation default to
> the self-hosted `bin/release/<triple>/simple` (built via bootstrap), not
> `src/compiler_rust/target/bootstrap/simple` (bootstrap-only). If a spec is
> slow or flaky because of a self-hosted compiler perf/robustness bug, fix it in
> pure-Simple (`src/compiler`/`src/lib`/`src/app`) and re-deploy, or file a
> bug/feature request — don't switch the runner back to the seed. See
> `.claude/rules/bootstrap.md` § "Default tooling runs on pure-Simple".

> **Verify at the cheapest tier that actually decides. A full bootstrap is a
> last resort, not a default.** Before rebuilding anything, ask which tier of
> `.claude/rules/bootstrap.md` § "Verification tiers" your change needs: T0
> hosted seed probe (seconds), T1 incremental kernel build, T2 full kernel
> rebuild, T3 full bootstrap. Most verification — including most compiler-source
> edits whose effect is observable in a probe or a single spec — is decided at
> T0/T1. Escalating a one-file change to T3 costs hours and blocks every other
> lane on the machine.
>
> When you do build incrementally, you MUST confirm reuse actually happened:
> set `SIMPLE_NATIVE_INCREMENTAL=1`, pass a **stable** `--cache-dir`, and read
> back the `[native-incremental] N reused / M rebuilt` receipt. No receipt, or
> `N=0`, means you ran a cold full build no matter what you intended.
>
> **Worktree trap (cost four cold rebuilds on 2026-07-27):** a fresh
> `git worktree` gets its own EMPTY `build/`, so every build in it is cold even
> though a warm cache with thousands of objects sits in the main tree. Reuse
> only an idle compatible cache, or copy it into a separately owned lane after
> checking phase, producer, entry, and input identities. Never symlink a live
> writable build tree between concurrent lanes. Confirm actual reuse in the
> build receipt; an object count alone does not prove a cache hit.

For installed UI/GUI/TUI CLI evidence, drive the production command (for
example `simple ui gui` or `simple ui tui_web`) and bind the receipt to the
resolved compiled sibling artifact path and digest. Running a raw
`backend_entry_*.spl` file or checking source strings proves only routing
intent, not the deployed product. Static review may accept code and evidence
contracts, but completion still requires the fresh pure-Simple live gate and
any required external GUI evidence. When the self-hosted retry cap is reached,
record the lane as blocked and stop; never substitute the Rust seed or reuse a
stale PASS artifact.

> **Interpreter-mode verification caveat.** `it` bodies may execute, but the
> outer file summary can still print `PASS`/exit 0 after matcher failures. A
> focused `interpret_file` execution must reuse
> `build_interpreter_result_wrapper` so the same compilation unit inspects
> `get_executed_test_count` and `get_exit_code`; `CompileResult.Success` alone
> is never PASS. Calibrate with deliberate-red and zero-executed fixtures, and
> keep interpreter evidence diagnostic. Tracked:
> `doc/08_tracking/bug/test_runner_interpreter_file_summary_greenwash_2026-07-03.md`.
> Reuse `build_interpreter_result_wrapper` for interpreter diagnostics. Native
> font diagnostics use `src/app/test/font_evidence_runner.spl`, which calls
> `preprocess_spipe_native_result_file`; it is not an interpreter wrapper. Do
> not create another result wrapper.

> **Test runner operational caveats.** Section/directory test runs must be SEQUENTIAL (parallel database access corrupts state); only the final `Results:` summary line is authoritative (intermediate diagnostics mislead); single-file targets use the Rust-embedded runner (reliable), directory targets use the Pure-Simple daemon (known fresh-seed hang). See `doc/07_guide/infra/testing.md` § "Runner Operational Caveats" for F1–F4 facts and remedies.

> **DB evidence: know which of the three Simple DBs you tested.** Simple has a
> **textual DB** (SDN-file store: `database/core.spl` `SdnDatabase`, WAL,
> tracking DBs), an **embedded DB** (in-process SQL: `database/pure_sql`,
> C SQLite via SFFI; interpreter `rt_sqlite` emulation — non-ACID, no ORDER BY
> semantics, constraints unenforced), and the **DB server**
> (`std.database.server` = `src/lib/nogc_sync_mut/database/server/` —
> sessions, capabilities, transactions, commit-before-ack durability;
> `postgres_mimic` is only its PostgreSQL compatibility surface). Canonical
> map: `doc/07_guide/lib/database/db_implementations_map.md`. Specs run under
> `bin/simple test`/`run` exercise the embedded DB's emulation; any
> durability, ordering, constraint, or transaction claim about the **server**
> tier needs evidence against the DB server (or real SQLite on a native
> build), and the spec/receipt must say which backend produced it.

> **Verify which binary produced your evidence.** `bin/simple` resolves through
> `bin/release/<triple>/simple`, which can be a stale seed rather than the
> self-hosted binary. Before trusting or attributing test/run evidence: run
> `<binary> --version` and check for the seed warning banner, and `readlink -f`
> the path. A seed banner + old mtime means findings apply to the SEED, not the
> self-hosted compiler — attribute accordingly. Known failure modes, both of
> which present as a HANG with no output (not a test failure):
> 1. universal single-file `simple test` hang on a stale seed (see
>    `doc/08_tracking/bug/deployed_seed_test_runner_init_hang_2026-07-17.md`);
> 2. **self-delegation loop** on binaries built between 2026-07-24 and
>    `0531ca8ce266` — the CLI resolved its own identity by shelling out to
>    `readlink -f /proc/self/exe`, which returns the HELPER (`/usr/bin/readlink`),
>    so it delegated to `bin/simple` = itself forever. Tell it apart from a real
>    hang by letting stderr through instead of piping to `tail`: the loop floods
>    `seed sibling not found, skipping delegation: /usr/bin/simple_seed`. A bare
>    `timeout ... | tail -N` hides it and it reads as a silent hang. Drive
>    `bin/release/<triple>/simple_seed` until redeploy. See
>    `doc/08_tracking/bug/cli_symlink_argv0_seed_sibling_lookup_2026-07-24.md`.

> **A stale DEPLOYED binary fails healthy specs, and it looks like your code.**
> When a spec dies with `semantic: unknown extern function: <rt_*>` or with a
> parse error inside a library you did not touch, suspect the artifact's AGE
> before your change: compare the binary's mtime against the commit that
> introduced that symbol or that grammar. On 2026-08-04 the Jul-25 macOS deploy
> was stale in two independent ways at once — it predated the
> trailing-comparison line-continuation grammar fix (`023a60a05aa`, 2026-07-30)
> so `src/lib/common/web/browser_renderer_protocol.spl` would not parse, and its
> extern registry lacked `rt_raw_i64_to_string` so every spec transitively
> importing `src/lib/common/ui/native_scalar_text.spl` died. Five specs
> "failed" with nothing wrong in them. Isolate with a minimal probe spec that
> imports ONLY the suspect module; the verdict is *redeploy*, never a fallback
> to the seed. Bug docs:
> `doc/08_tracking/bug/deployed_binary_missing_rt_raw_i64_to_string_extern_2026-08-04.md`,
> `doc/08_tracking/bug/parser_trailing_comparison_line_continuation_2026-08-04.md`.
>
> **`build/bootstrap/stage3/<triple>/simple` is NOT a substitute for a deploy.**
> It is bootstrap-only and has no `run` command (`error: unknown command 'run'`).
> It builds kernels fine — the SimpleOS WM gate drives it as `SIMPLE_BIN` — but
> it cannot execute a spec. Do not plan a verification path around it: a redeploy
> means a real stage4 build.

The SPipe dev entrypoint lives at:

**[.claude/agents/spipe/dev.md](../agents/spipe/dev.md)**

Codex routes SPipe development work through `$sp_dev`:

**[.codex/skills/sp_dev/SKILL.md](../../.codex/skills/sp_dev/SKILL.md)**

### HAL tests through Simple

Implement HAL/runtime behavior tests as modern SSpec `*_spec.spl` scenarios
run through `simple test` wherever Simple can reach the contract. Prefer the
production SOSIX/HAL facade; for a low-level ABI or provider contract, Simple
can call backed `rt_*` symbols via explicit `extern fn` declarations. Verify
the actual signature, linking/registration, and execution mode first. This is
a focused test-boundary exception, not permission for product code to bypass
its facade. C harnesses support only the portions Simple cannot exercise;
record the limitation and keep reachable assertions in Simple.

Native HAL acceptance requires the selected real provider on the required
host, executed examples, and the exact compiler/runtime identity. Interpreter
emulation, unsupported-host branches, missing externs, and zero executed
examples cannot qualify it. Read the
[HAL testing procedure](../../doc/07_guide/infra/testing.md#hal-and-runtime-tests-through-simple)
for facade/FFI selection, host guards, and evidence accounting.

### MC/DC and RT/HAL evidence lane

For `mcdc_rt_hal_hardening`, retain three separate evidence states: static-off
artifact proof, bounded static-on/dynamic runtime proof, and compiler-staged
V3 RT/HAL/environment proof. A self-hosted-runtime outage leaves every state
**unverified**; do not change a scenario to `skip` or claim source/manual
presence as execution. Use the 24-kind `EnvAccessPlan` receipt matrix, keep
Pure Simple as the one effect owner, and run the matching criterion once after
convergence. Canonical guide and plan:
`doc/07_guide/compiler/mcdc_rt_hal.md` and
`doc/03_plan/sys_test/mcdc_rt_hal_hardening.md`; concise expert map:
`doc/00_llm_process/feature_expert/mcdc_rt_hal/skill.md`.

### Protected PR self-review handoff

GitHub forbids PR authors from submitting an `APPROVED` review on their own PR.
`SPipe Self Review Admission` is instead a ten-minute required status check; it
never claims provider or independent approval. Ordinary code/text is eligible
by default absent an external operator deny/constrain. Scopes are `code`,
`text`, exact `file`, immediate `directory_files`, and recursive
`directory_recursive`.

Preserve the reported reason in the SPipe log. Drift or expiry needs a fresh
exact-head high-effort review with zero P0/P1 and a new dispatch; deny needs
external policy-owner action or an eligible independent route; uncovered scope
needs a smaller diff or new constraint; unsafe/secret material must be removed
and exposed credentials rotated. Never attempt author `APPROVED`, reuse a stale
check, or weaken merge, candidate, release, signing, or publication authority.

For broad SPipe lanes, split independent checks across lower-model sidecars
when available (Codex Spark, Claude Haiku, Claude Sonnet, or **GLM** via z.ai —
setup: [doc/07_guide/infra/model_providers/glm.md](../../doc/07_guide/infra/model_providers/glm.md)),
then require a normal/highest-capability review before accepting done marks,
broad exclusions, or release-blocking verification. The first architecture pass defines shared
interface names, manual `step("...")` flow helper names, and setup/checker
helper names; placeholder helpers must fail explicitly (`assert(false)` or
`fail(...)`).

Before accepting done, enumerate every required host/capability row. Each row
needs fresh native PASS evidence or an explicit linked TODO and plan naming the
owner, missing prerequisite, exact resume command, and retained artifacts;
otherwise it remains active or blocked. Postponement is not completion and
cannot cover a capability executable on the current host. Preserve the affected
acceptance-criterion IDs: a postponed row stays out of exclusions, keeps its
TODO open, and blocks any phase, verify report, or goal whose acceptance depends
on it until resumed and proved.

For Cosmos+ NVMe physical evidence, accept BT-001..BT-006 only after
`scripts/check/check-nvme-firmware-remaining-gates.shs --board-evidence DIR`
passes. A result summary alone is invalid: each BT row binds a retained raw log
by SHA-256, names the independent campaign reviewer, and matches the verified
v3 package source, board, boot mode, and artifact identities.

For cross-host or native-only matrices, keep every unavailable row visible in
executable and generated-manual evidence as `unsupported` or `blocked`; never
omit it, convert it to `skip()`, or count it as PASS. A run may report
`current-host scope complete`, but the umbrella feature, SPipe phase, verify
report, and goal remain incomplete while a required row lacks fresh native
evidence. Deferral is valid only while the linked TODO remains open and its
resume plan records the host/capability, prerequisites, exact command, retained
artifacts, owner, and final reviewer.

If the user asks to close the coding phase while those rows remain unavailable,
publish an implementation handoff: land the host-independent code/tests, add
or refresh the Todo DB rows, and update the plan and feature-expert wiki. This
does not convert the blocked rows into PASS and cannot close verify, release,
or the umbrella goal.

For QEMU timing evidence, derive native applicability from the retained,
validated argv that was actually executed, and bind that exact argv to the same
serial artifact as the timing samples. Cached evidence must fail if its argv or
applicability is relabeled. Matching host and guest ISAs alone do not prove
native execution: require an explicit available KVM, HVF, or WHPX accelerator;
classify explicit TCG as correctness-only even on the same ISA. Keep mapping,
negotiation, and completion receipts ordered and correlated, and do not promote
a single timing sample to warm p95 evidence.

For SimpleOS filesystem-exec matrix work, every reusable QEMU lane must use
`scripts/qemu/simple-qemu-settings.shs` and
`scripts/qemu/simple-qemu-host-admission.shs` before launch. A PASS row needs
one immutable, per-run media copy; a distinct collector nonce emitted exactly
once before `guest-entry`; real `/SYS/APPS` listing; mounted filesystem program
stdout; exit status 37; exact reap; and `TEST PASSED`. Preserve the workload
nonce separately when it is intentionally echoed by both kernel and child.
Publish the row only through
`scripts/check/produce-sosix-qemu-native-pass-bundle.shs`, then import it only
through `scripts/check/collect-sosix-qemu-evidence.shs`. The collector's
24-row requirement is a parent-authoritative matrix commit: a single row PASS,
diagnostic transcript, host-side command, or postponed external host never
promotes the matrix. See
`doc/03_plan/sys_test/sosix_qemu_matrix_evidence_status_2026-08-13.md` for
current row ownership and resume commands.

Final verification must fail stale workflow/tooling documentation instead of
deferring cleanup to release. If a lane changed workflow, evidence wrappers,
generated-manual shape, or verification contracts, refresh the matching
`doc/07_guide`, `doc/06_spec`, `.codex/skills`, `.agents/skills`,
`.claude/skills`, `.claude/agents/spipe`, and `.gemini/commands` instructions
before accepting PASS.

For SPipe dev lanes that produce requirement option docs, selected options must
be resolved before completion: write the final feature and NFR requirement docs,
delete the unchosen `*_options.md` files, and update the matching
`doc/07_guide` page. Do not accept a verify PASS while "Pending Selection"
option docs remain for the active feature slug.

Do not mark a goal, SPipe phase, verify report, or ship lane complete when
workflow/tooling behavior changed but the matching guide, skill, agent,
command, or generated/manual spec docs are stale. The documentation freshness
gate is part of completion, not a release follow-up.

For lifecycle-persistence lanes, use the canonical
`std.lifecycle_persistence` model and
`doc/07_guide/lib/lifecycle_persistence.md`. Express levels, dependency edges,
transitions, recovery registrations, and policies with ordinary structs,
enums, constructors, functions, annotations, and SDN. Do not introduce
`life`, `virtual life`, `transition`, or `recovery ... for ...` grammar merely
as feature-local DSL sugar. Any grammar expansion needs its own selected
requirements and parser/compiler compatibility evidence. SPipe scenarios must
distinguish metadata validation from real durability evidence such as storage,
restart, boot, or power-cut behavior.

For formal-verification evidence, generated Lean/BYL artifacts must stay
separate from manual theorem or constraint files. A SPipe scenario, generated
manual, or hardening report may cite generated artifacts only when it also names
the stable manual proof entry point and the post-regeneration gate that checked
it (`lake build`, `simple gen-lean verify`, or `simple verify check`). Treat
generated-only Lean/BYL citations as stale evidence whenever a manual proof
layer exists; update the generated contract and manual proof layer together
before accepting regeneration-safe PASS. For RISC-V evidence that spans
generated RTL sidecars plus Lean/BYL, cite
`sh scripts/check/check-riscv-formal-dual-track.shs` so SPipe evidence covers
the sidecar self-test, normal sidecar contract, and manual proof gate together.
RISC-V RTL artifact evidence must additionally cite
`sh scripts/check/check-riscv-rtl-truth.shs`: it fails closed on fake-CPU
evidence (empty architecture, `smoke_handoff` step-counter core, decode-free
core, wrapper instantiating an undefined entity) and classifies each lane as
`reference-handwritten`/`fixture`/`generated-contract`/`generated-real`. A
declared `generated-real` or FPGA/Linux RISC-V lane whose SPipe evidence does
not name this checker is not release evidence; a VIOLATION is a finding to file,
never a rule to relax. Also treat advertised profiles as capability claims:
`GC` march or hard-float `*d` ABI strings require implemented+tested F/D
hardware — soft-float lanes must advertise `imac_zicsr_zifencei`/`ilp32`/`lp64`.
BYL is a backend/interchange surface, not the proof result. It is helpful when
SPipe needs cheap regenerated facts, but added proof intent belongs in the
manual Lean theorem or constraint file and the generated contract must name any
BYL export consumed by that manual layer.
Mission-critical SimpleOS release SPipe evidence must also cite
`sh scripts/check/check-simpleos-mission-critical-release.shs` and keep
`release_blockers=none`; matrix readiness alone is not release evidence.
Every release-bound SPipe lane must also pass
`bin/simple test test --whole --mode=interpreter`, which combines all
spec/long-test discovery with `.spl` comment doctests and configured Markdown
code-fence tests. `--all` or `--only-slow` alone is not whole-release evidence.
Registration must use the same canonical extractors as execution: closed,
non-empty `simple`/`spl`/`sdoctest` Markdown fences and closed, non-empty
`#`/`##`/`///`, fenced-docstring, or docstring `sdoctest:` source examples. Use `text` for illustrative
non-runnable snippets, run changed doctest files explicitly, and force
`--refresh-manifest` after bulk moves; ordinary refresh is TTL plus size/mtime.
Mandatory-check ledger v3 rows must name an owner and actionable unblock
condition for TODO/blocked work; PASS rows use `unblock_condition=none`.
If the hardening matrix reports `reason=stale-static-reports`, refresh the
named reports until `simpleos_hardening_stale_reports=none` before accepting
the lane.
SimpleOS compiler-in-filesystem lanes must prove install-image deployment and
in-guest execution. The target-native Simple payload must be embedded in the
SimpleOS filesystem under `/usr/bin/simple(.smf)`, `/bin/simple(.smf)`,
`/sys/apps/simple(.smf)`, `/sys/apps/simple_compiler(.smf)`,
`/sys/apps/simple_interpreter(.smf)`, `/sys/apps/simple_loader(.smf)`, and
`/SYS/SIMPLETOOL.SDN`. Host `bin/simple`, placeholder marker apps, host-side
compile/run evidence, or QEMU fixed-command SSH responses are not PASS evidence.
Require a QEMU or physical-board transcript that runs `/usr/bin/simple
--version` and compiles/runs a small `hello world` from the mounted SimpleOS
filesystem. For physical-board claims, also record board identity,
download/boot path, and serial or SSH transcript; otherwise classify the lane as
QEMU-only or source-present.
Ground truth (2026-07-14): cross-build + boot + FS-exec *staging* of the
target-native Simple compiler is proven on all three simpleos arches
(`bin/release/<arch>-unknown-simpleos/simple`, 4 MB static EXEC, fail-closed
`readelf` gate). In-guest *interpreter execution* is now PROVEN on x86_64 under
real OVMF (`fe9fbd8c2285`): `ssh root@guest /usr/bin/simple /hello.spl` prints
"hello from simple on simpleos" — gate `scripts/os/ssh_simple_hello_uefi.shs`
rung L4b PASS, rc=0, an ARBITRARY program (not a fixed-command fixture). Root of
the last blocker: the guest lexer's `src[start:pos].join("")` (native value-type
array-slice + join) returns `""` in the guest, so every identifier token came out
empty and nothing resolved — fixed with a char-index loop. **Lesson: native array
`[s:e]` slice + `.join()` is unreliable in guest-run code; use index loops.** The
interpreter goal was reached via the focused `simpleos_tool` payload built with
`src/compiler_rust/target/bootstrap/simple` — the deployed *full CLI* still has
separate blockers (stale two-argument `rt_env_set` artifact ABI
(`doc/08_tracking/bug/deployed_selfhost_env_set_miscompile_segv_2026-07-14.md`)
and the #99 seed-cranelift enum miscompile). So: build the payload with
`src/compiler_rust/target/bootstrap/simple` (the deployed `bin/simple` SEGVs on
every `native-build`), and classify a compiler-in-filesystem lane as
staging-proven (not in-guest-run) until the self-hosted redeploy lands. Do NOT
mark such a lane PASS on staging alone.
Starvation, fairness, race-condition, scheduler, channel, lock, or
resource-lifecycle claims require a concurrency/resource model gate or an
explicit blocker; a single interleaving test is not formal evidence.
For flight-level or mission-critical robust-software lanes, use
`doc/07_guide/app/spipe/mission_critical_robust_sw.md` as the operator-facing
contract before claiming Simple compiler, SimpleOS baremetal, NVMe firmware, or
thread/process/coroutine hardening evidence.

Check or install that wiring with:

```bash
sh scripts/setup/install-spipe-dev-command.shs --check
sh scripts/setup/install-spipe-dev-command.shs --apply
```

## Quick references in the same directory

- [`.claude/agents/spipe/research.md`](../agents/spipe/research.md) — SPipe research phase
- [`.claude/agents/spipe/spec.md`](../agents/spipe/spec.md) — SPipe spec phase
- [`.claude/agents/spipe/implement.md`](../agents/spipe/implement.md) — SPipe implementation phase
- [`.claude/agents/spipe/verify.md`](../agents/spipe/verify.md) — SPipe verification phase
- [`.claude/skills/lib/spipe_phases.md`](lib/spipe_phases.md) — phase map
- [`.claude/skills/lib/spipe_diagrams.md`](lib/spipe_diagrams.md) — diagram & concision rules (≤30 lines + ≥1 SDN diagram)
- [`.claude/skills/lib/spipe_ui.md`](lib/spipe_ui.md) — **UI skill**: the 3 main GUI check apps + framebuffer capture/verify & backend-parity gates
- [`.claude/skills/lib/spipe_notebook.md`](lib/spipe_notebook.md) — **Notebook skill**: Jupyter/Codex session testing, SKIP-clean lane gating, magics and lifecycle specs
- [`.claude/skills/scv_migration.md`](scv_migration.md) — **SCV migration lane**: month plan, signature-gated hourly ledger checker, timer, fail-closed unsigned-step policy
- [`doc/07_guide/app/spipe/mission_critical_robust_sw.md`](../../doc/07_guide/app/spipe/mission_critical_robust_sw.md) — flight-level / mission-critical robust-software gate contract
- [`doc/07_guide/infra/sspec_scenario_manual.md`](../../doc/07_guide/infra/sspec_scenario_manual.md) — SSpec scenario manual, capture, inline/previous scenario, and environmental-test guidance
- [`doc/07_guide/platform/simpleos/qemu_system_tests.md`](../../doc/07_guide/platform/simpleos/qemu_system_tests.md) — **System tests over QEMU**: per-arch live-boot SSpec specs (`test/03_system/os/qemu/`), `qemu_systest_contract.spl` descriptors, pass/missing-media/boot-fail classification (fail-closed, never `skip()`), and `scripts/check/qemu-storage-audit.shs`
- [`doc/07_guide/platform/simpleos/simpleos_baremetal_board_support.md`](../../doc/07_guide/platform/simpleos/simpleos_baremetal_board_support.md) — SimpleOS board support and the Simple compiler install-image/filesystem contract

## Landing a PR here (measured 2026-09-06 — read before you push)

> **Force-land (2026-09-28):** `spipe-vcs-v3-main` now carries ONE bypass
> actor — the owner, `bypass_mode: pull_request` (canonical
> `admin_merge_bypass: owner_pull_request_only`). Review the PR, post a
> `--comment` review (approve is impossible, self-authored), then
> `gh pr merge <n> --admin --merge` lands it even when `BEHIND`. Direct push to
> `main` stays rejected (GH013). `release/*` has the same owner PR-only
> bypass: self-review admission is a user/LLM review the owner may override. Full recipe and rules:
> `.claude/rules/vcs.md` § "Force-landing a PR". The older 2026-09-07 note
> that direct push succeeded via a `RepositoryRole` bypass is obsolete.

`main` is ruleset-protected (`spipe-vcs-v3-main`). Two required
checks: **`Code Idiom & Structural Ratchet Gates`** and **`SPipe Self Review
Admission`**.

**Push ONCE. Every force-push destroys an in-flight run.** Since 2026-09-27 the
required idiom context is the one-job `required-gates.yml` ("Required Gates",
job `fast-gates`); `repo-hygiene.yml` no longer runs on PRs, and every other
non-required PR workflow runs only when the PR is labelled `ci:full`
(`doc/07_guide/infra/vcs/pr_landing_timing_race.md`). `required-gates.yml`
declares `concurrency: group: ${{ github.workflow }}-${{
github.ref }}` with `cancel-in-progress: true`, and the repo has **0
self-hosted runners** with **53 runs queued/in-progress** measured on
2026-09-06 across the parallel agent sessions. So a re-push does not "retry" —
it cancels the running gate and re-queues you behind everything else. Get the
commit message and the rebase right BEFORE the first push; amending a message
afterwards costs a full queue cycle.

**There is a receipt fast path for the idiom gate; it works, but nothing is
admitted yet.** `code-idiom-gates` consults a signed local-CI receipt
(`simple.local-ci-receipt/v1`) and picks one of FOUR modes: `sanity` (measured
~8 s — receipt verify plus the conflict-class guards), `escalate` (sanity set
plus only the gates whose declared `inputs` intersect a rebase diff), `docs`
(changed paths are entirely documentation; never applies to `.github/**`) or
`full` (everything, and every undecidable case). It is fail-closed: an unset
`skip_ids` runs every gate.

Identity binds the jj `change-id` header when present, else `git patch-id
--stable` for non-merge commits, else unbindable. That fallback matters here:
0 of the last 40 origin/main commits and 0 of PR #380's head commits carry a
change-id header, because the `git worktree add --detach` + `gh pr create`
route does not write one — so a real PR binds by patch-id today.

**What still stops a PR taking the fast path** is not the mechanism but the
setup: `config/check/ci_receipt_allowed_signers` ships with ZERO keys
(deliberate, fail-closed), and the signer has no note-emission flag, so
attaching the receipt to `refs/notes/ci-receipts` is a manual `git notes` step.
Until a key is added, the "push ONCE" advice above still governs.
Full details, key onboarding and the verdict-string troubleshooting table:
[`doc/07_guide/infra/local_ci_receipt/operator_guide.md`](../../doc/07_guide/infra/local_ci_receipt/operator_guide.md).

**The admission check has two traps, and the fix for one causes the other.**
1. `gh pr edit --body-file` with byte-identical content fires no `edited`
   event, so no check-run is ever created and the PR sits `BLOCKED` forever.
2. The admission workflow also cancels its own in-flight run on each new
   event — so "fixing" trap 1 by editing repeatedly kills the very run that
   would publish the check (3 cancelled runs before this was spotted).
Fire ONE genuine body change, then wait. Diagnose with
`gh api repos/<r>/actions/workflows/<id>/runs` and read `event` +
`conclusion` — the check-runs list shows nothing while the workflow is in fact
firing correctly, which reads as "never triggered" and is wrong.

On a `pull_request` the admission job is **skipped** (its `if:` is
`github.event_name == 'workflow_dispatch'`), and GitHub's rollup **accepts a
skipped required check** — that is how PRs land normally. Dispatching it
deliberately is the OWNER SELF-ATTESTATION path:

```bash
gh workflow run review-admission.yml --repo <r> \
  -f pull_request_number=<n> -f session_id=<session> \
  -f reviewer_model=<model> -f reviewer_effort=high -f self_attestation=PASS:0:0
```

`self_attestation` is a claim in the repo owner's name and the workflow's own
config says it is **not** independent authentication. Never dispatch it without
the user's explicit instruction, and only when the values are true.

**No temporary bypass window any more.** The old "PUT an `always` bypass,
merge, PUT `[]` back" recipe is retired: the permanent owner PR-only bypass
replaces it, and an `always` bypass would also re-open direct push. Do not
widen it; `check-github-policy-projection.shs` fails on any other bypass shape.

**Lanes that are red for everyone — never attribute them to your change.**
`Containerized Tests` (publishes `Unit Test Discovery (Podman)`, `Verify
Resource Limits`, `render_2d Container Suite`): 12 failures and **zero**
successes in its last 40 runs, on `main` and unrelated branches alike.
`publish` and `aot-lane-fences`: both die with `no runnable bin/simple` on a
fresh runner. None is ruleset-required. Diagnose by diffing your failing set
against an unrelated open PR **and** checking whether the lane merely *queued*
there — "fails only on mine" is usually "only ran on mine".

You cannot approve your own PR (`Review Can not approve your own pull
request`), and `required_approving_review_count` is 0, so approval never
unblocks anything.

**A pending PR is not waiting for review — diagnose before waiting (2026-09-27).**
`spipe-vcs-v3-main` sets `required_approving_review_count: 0`, and every PR
here is self-authored, so no provider approval will ever arrive and none is
needed. When a PR sits `BLOCKED`, read the cause instead of waiting:
`gh api repos/ormastes/simple/rulesets/21573643 --jq '.rules[]|select(.type=="pull_request").parameters.required_approving_review_count'`,
`gh pr view <n> --json reviewDecision,statusCheckRollup` — a required context
`QUEUED` means runner starvation (cancel
in-progress runs whose PR is already merged or closed), a missing `SPipe Self Review Admission` means do the
self review: a **higher model than the authoring session** (Fable/Opus, effort
`high`+; for web, GUI, browser and window-manager work it must be Fable, see
rule 3 of "Which repo, which tip, which reviewer" below) reviews the exact head, posts it as `gh pr review --comment`, and on
zero P0/P1 dispatches the admission. Never park a self-authored PR "awaiting
review".

**Resolve your own PR — the author lands it; nobody else will.** PR approval is
impossible here (every PR is self-authored as `ormastes`; `gh pr review
--approve` always fails) and not required (count 0). So the agent that opened a
PR owns it until it is merged or closed:
1. Review the exact head at high effort with a higher model than the author
   (`claude -p --model claude-fable-5-1 "review PR #<n> ..."`); fix every P0/P1
   on the branch; post the review with `gh pr review <n> --comment`.
2. Draft -> `gh pr ready <n>`. Superseded/duplicate -> `gh pr close <n>
   --comment "superseded by #<m>"`.
3. Bring the branch up to date with `origin/main` (merge, keep both sides).
4. Fire the admission check: `gh pr edit <n> --body-file <f>` with a body that
   really differs (identical body = no event = no check-run).
5. Poll `gh pr view <n> --json mergeable,mergeStateStatus` every 20 s; merge
   with `gh pr merge <n> --merge --delete-branch` once `MERGEABLE` and
   `CLEAN|UNSTABLE`; on "base advanced" repeat 3-5.
6. Verify with `git ls-remote origin main`. Never end a session with your PR
   parked "awaiting review".

### Which repo, which tip, which reviewer (owner rules, 2026-12-22)

For web, GUI, browser and window-manager work these rules override steps 1 and
3 above, which describe a PR to `main` of this repo.

1. **Land in the repo that owns the path.** Check the
   [ownership map](../../doc/03_plan/infra/ecosystem_presentation/repository_ownership.md)
   before editing. For web/GUI work:

   | Path | Repo and base |
   |---|---|
   | `src/app/browser/**` | `ormastes/simple-browser`, `main` |
   | `src/os/**`, `examples/09_embedded/simple_os/**` | `ormastes/simple-os`, `main` |
   | `src/lib/**` (web engine, 2D, DOM), `src/app/ui.web/**` (host WM) | `ormastes/simple`, `release/1.0.0` |

   The copies of the first two rows in this repo are frozen
   (`push-frozen-migrated-sources`). The
   `Allow-Frozen-Legacy-Update: <id>` trailer is only for a release maintenance
   backport with its exception id and an upstream reference; never use it to get
   ordinary product work past the gate. Work that spans repos becomes one PR per repo, each from its own worktree.
2. **Rebase on that repo's current tip** before the first push, and read its
   recent commits first: another session may already have landed the fix. Once
   the PR is open, merge the base in instead, so the reviewed commits keep
   their shas.
3. **Fable reviews the exact head before the merge.** An Opus review does not
   replace it unless the owner says so for that batch.
4. **After the merge, compare content, not only ancestry.** Another lander can
   rewrite the branch first. #19367 merged as an ancestor of release, but its
   Web Animations API commits were not on the merged head although the title
   named them. Run `git cherry <base> <your-tip>` and grep the base for the new
   symbols before deleting the branch or worktree.
5. If `push-frozen-migrated-sources` names files the PR never touched, the
   branch is stale. Merge the current base into it; do not edit the files.

## Resolving a PR queue (measured 2026-09-07, ~35 PRs landed)

Written after taking the queue from 31 open to 0. Every rule cost something.

### Fast path — conflict check, two gates, push

Full gates per PR is over-processing: `check-guard-wiring` alone costs minutes,
and most gates check what a *clean* merge cannot have touched.

```sh
M=$(git rev-parse origin/main); S=$(git rev-parse refs/tmp/prNNN)
git merge-tree $(git merge-base $M $S) $M $S | grep -c '^<<<<<<<\|^changed in both'
# 0 -> merge in a detached worktree, then ONLY:
sh scripts/check/check-tree-size-push.shs           $M..$NEW
sh scripts/check/check-no-conflict-markers-push.shs $M..$NEW
```
Those two catch the real disasters (wiped/truncated tree; marker text in file
CONTENT) in seconds. A PR landed this way in ~30 s vs minutes before. Run the
heavy ratchets (`guard-wiring`, `rt-dual`, `runtime-source-list-parity`) ONCE at
the end of a batch — they catch what a batch introduced, not what each clean
merge did. Batch several PRs into one chain, push once; if one conflicts against
the growing chain (not `main`), skip it and retest after the siblings land.

### `merge-base --is-ancestor` tests SHA identity, not CONTENT identity

A PR already landed under different shas (rebased/squashed elsewhere) still looks
open. Merging adds history and changes ZERO files, and the markers gate then
correctly says `ERROR — nothing was checked`. Measured: three PRs "landed" that
way added 8 commits, 0 files. Discriminator:
```sh
git diff --name-only $M $S | wc -l    # 0 => content already in main
```

### Conflicts go to a HIGH-CAPABILITY model

A small-model agent triaging 43 branches reported "all 20 conflict, none
landable" when **7 of 43 merged cleanly** (one labelled CONFLICT merged with
zero), then recommended discarding 12 it had never examined. Acting on it would
have destroyed 9 commits later landed clean.

| Task | Model |
|---|---|
| detect a conflict (`merge-tree \| grep -c`) | small — mechanical |
| count / grep / cluster / fixed command lists | small |
| **resolve a conflict** | **high only** |
| **decide what to discard** | **high only** |
| **push to `main`** | **high only** |

A wrong conflict verdict is not a wasted run; it is silent data loss.

### `git rerere` replays STALE resolutions that drop landed work

On PR #493 rerere auto-resolved a census doc missing **192 lines present in
`main`** — no markers left, no failing gate. Auto-resolution is not verification:
```sh
comm -23 <(sort -u <(git show HEAD:$F))    <(sort -u $F) | wc -l   # must be 0
comm -23 <(sort -u <(git show $PRHEAD:$F)) <(sort -u $F) | wc -l   # must be 0
```
For append-only tables (census, symbol roster) the correct resolution is a UNION,
not a side pick. #493 resolved to 800 lines = main's 754 + 46 unique rows, 0
missing from either side.

### `--generate-baseline` silently deletes the review history

Both ratchet baselines carry the REASONING for every prior update; regenerating
discards it while turning the gate green:

| baseline | comments before | after regenerate |
|---|---:|---:|
| `runtime_source_list_parity_baseline.txt` | 59 | 16 |
| `rt_dual_implementation_baseline.txt` | 108 | 13 |

`rt_dual`'s comments live in THREE non-contiguous regions (leading header + two
trailing blocks), so a naive `awk '/^#/{print;next}{exit}'` grab keeps only 30.
```sh
cp $B /tmp/before.txt
sh scripts/check/<gate>.shs --generate-baseline
diff /tmp/before.txt $B        # audit EVERY line
# rebuild: leading header + new note + data + trailing comment blocks
comm -23 <(grep '^#' /tmp/before.txt|sort -u) <(grep '^#' $B|sort -u) | wc -l  # must be 0
```
Audit the data diff BY CLASS. Real example: +95/-68 decomposed into 89 deliberate
C-only trap stubs, 6 rust-only `rt_simd_*` matching 45 already baselined the same
way, 68 rows that genuinely GAINED a second lane (verified in both
`runtime_native.c` and `compiler_rust value/mod.rs`), and 7 merely reordered with
identical qualifiers. Rows you cannot account for are rows you must not land.

### Run gates from a CLEAN DETACHED CHECKOUT

Many rows scan the working directory, not the pushed commit. Same commit:
```
dirty checkout : sffi-v2-authority: PASS — all 46 guard(s) passed
clean checkout : sffi-v2-authority: FAIL — 3 of 46 guard(s) failed
```
`4 of 8` gates diverged in a controlled comparison. Always
`git worktree add --detach <dir> <sha>` and run inside it.

**And always confirm WHICH worktree you are editing.** A `cd` that silently
resolved to another session's worktree modified its `spipe.md`; caught by a line
count that did not match and reverted with `git checkout --`. Write the intended
path to a file and read it back rather than re-deriving it.

### `ERROR — nothing was checked` is CORRECT, not a broken gate

Twice in one session an ERROR was nearly filed as a defect. It means there was
nothing to scan (empty range, content-identical push). Treat it as "do not push
on this evidence", find out why the range is empty, then decide.

## Container test runs

**Never `COPY . /opt/simple` (or any whole-repo COPY) into a test-isolation
image build.** In this shared dev tree `build/` is 184GB and `.git/` is 51GB
(~235GB build context); a `.dockerignore` excluding them does NOT make the
build fast — the builder still walks the full tree to filter, and other large
dirs remain uncovered. `tools/docker/Dockerfile.test-isolation:12` hit this:
10+ minutes at high CPU with no end in sight, killed.

Use a deps-only image (no repo COPY) plus a runtime bind-mount instead — image
build becomes seconds and repo-size-independent:

```bash
docker run --rm -v "$REPO_ROOT":/opt/simple:ro -w /opt/simple \
  simple-test-isolation:local bin/simple test <target>
```

Writable paths (test db, `doc/08_tracking` outputs) get specific `rw` mounts or
tmpfs, never a whole-tree rw mount. WM/GUI tests need no display server in
container — `HostCompositor.new_headless` is fully in-process. Canonical
harness (bind-mount design, cited by `.claude/rules/testing.md`):
`scripts/local-container-test.shs`.

## Scenario Manual Quality

SSpec scenarios are executable `.spl` tests. SPipe runs those tests and
generates the mirrored manuals. For user-facing, operator-facing, MCP/tooling,
UI, protocol, hardware, system, and environmental tests, generated
`doc/06_spec/...` must read like a scenario manual:

- primary flows visible as ordered `step("...")` calls;
- `@inline` setup hidden as standalone content and expanded through `@prev` or
  `@include`;
- capture evidence attached under the step that caused it;
- advanced/edge/matrix/stress details folded or skipped by policy;
- executable SSpec folded below the manual.

Run `bin/simple spipe-docgen <spec> --output doc/06_spec --no-index` and
revise the spec until the generated manual is usable without opening the source
and reports `0 stubs`.

**Never ship these anti-patterns** (full guide with real file:line evidence and
BAD→GOOD fixes: [`doc/07_guide/infra/sspec_antipatterns.md`](../../doc/07_guide/infra/sspec_antipatterns.md);
target output + worked specs:
[`doc/07_guide/app/spipe/scenario_manual_example.md`](../../doc/07_guide/app/spipe/scenario_manual_example.md)
and [`manual_examples/`](../../doc/07_guide/app/spipe/manual_examples/)):

1. Test-speak scenario names (`it "test 1"`) — name the user-observable outcome.
2. Assert-only bodies with zero `step()` — the manual renders one word.
3. Placeholder docstrings ("Comprehensive branch coverage…") — say what/why/who.
4. Magic numerics with no domain meaning (`verify(sum == 435)`).
5. Zero captures in user-facing specs — no TUI/CLI evidence blocks.
6. Fake system narrative — "end-to-end workflow" that is string/array math.
7. Flat scenario dumps — no `@manual_section` folding of edge cases.
8. Boilerplate repeated inline instead of a named `@step` helper.
9. No troubleshooting / verification appendix metadata.
10. Copy-paste "At a Glance" metadata with empty Feature IDs.
11. Internal tags leaking into user output (`(slow)` on every scenario).
12. No step vocabulary at all — neither `Given_/When_/Then_` nor `step()`.

**Capture kinds (target feature set, FR-1..FR-6 — see requirements doc):**
`tui_grid`, `gui_image`, `protocol_json`/`protocol_binary`, `bit_table` (8/16/32),
`statistics`, and user-defined kinds via a capture registry. Design:
[`doc/05_design/sspec_capture_extension.md`](../../doc/05_design/sspec_capture_extension.md);
impl plan: [`doc/03_plan/sspec_modernization_plan.md`](../../doc/03_plan/sspec_modernization_plan.md);
authoritative feature set today:
[`doc/02_requirements/feature/sspec_scenario_manual.md`](../../doc/02_requirements/feature/sspec_scenario_manual.md).

## Scoring 90+ (modern-sspec documentization score) — MEASURED recipe

The scorer is `src/app/sspec_maintain/` (`source_facts.spl` extracts facts,
`analyzer.spl` turns them into `SSDOC-*` findings, `rules.spl` fixes each
finding's deduction, `score.spl` aggregates). It is a **structural, line-based
heuristic**: every rule below is satisfied by a literal token in a literal
position. This section is derived from that code (read 2026-09-05, rule
version `ssdoc-rules/1`), and every number in it was MEASURED with the real
scorer through the seed lane described at the end — not hand-estimated.

### The arithmetic (budget before you write)

```
raw       = (narrative*15 + structure*15 + oracle*20 + traceability*15
             + evidence*15 + coverage*10 + maintainability*10) / 100   # integer division
effective = 49 if ANY blocker finding (ORA-001, ORA-002, TRC-002, TRC-003) and raw > 49, else raw
```

Each dimension starts at 100 and loses the finding's deduction (clamped to
0..100). So one dimension point costs **0.15 aggregate** (narrative, structure,
traceability, evidence), **0.20** (oracle) or **0.10** (coverage,
maintainability). A 90 leaves you **10 aggregate points**; a blocker leaves
you nothing. There are TWO scoring surfaces and they differ:

| surface | function | who runs it | extra rules |
|---|---|---|---|
| **GATE** | `analyze_sspec_text` | `bin/simple test` (`src/app/test_runner_new/sspec_score_gate.spl`, default min **80**, `SIMPLE_SSPEC_MIN_SCORE` overrides, `0` disables) | none — source only |
| **SCAN** | `analyze_sspec_pair_text` + `inspect_sspec_lifecycle_links` | `simple sspec-maintain scan <spec> [--min-score N]` | **MNT-002** (-25 mnt = **-2.5**) when `doc/06_spec/<mirror>.md` is missing/stale; **MNT-009** (-10 mnt = -1 each) per lifecycle path that does not exist; MNT-005/008, EVD-002/003 only when a mirror exists |

Target the SCAN surface: a spec that scores 100 on GATE scores **97** on SCAN
with no mirror (the mirror needs `spipe-docgen`, which cannot run on a
bootstrap-only host). Budget accordingly — after MNT-002 you have **7.5**
points of slack, i.e. at most FOUR of the -10 warnings below, or two EVD-001
plus one MNT-007.

### Rule-by-rule checklist (what to literally write)

Facts are extracted per LINE after `.trim()`; "inside a scenario" means a line
indented deeper than its `it "..."` line; a `"""` docstring is skipped
line-by-line but is still visible to whole-file substring checks.

| rule | costs | fires when (from `source_facts.spl`/`analyzer.spl`) | write this |
|---|---|---|---|
| **NAR-001** | -20 nar (-3) | the file lacks (`purpose and audience` or `## purpose`, case-insensitive) **or** has no `"""` anywhere | a top-of-file `"""` docstring whose first heading is `## Purpose and audience` |
| **NAR-002** | -20 nar (-3) | any of `todo: describe`, `todo: author`, `description of this block`, `lorem ipsum` | never leave scaffold prose |
| **NAR-003** | -15 nar (-2.25) | the same `#` comment line (>20 chars, containing purpose/audience/`research:`/`plan:`/`architecture:`/`design:`) appears 3+ times verbatim | one header block, not one per scenario |
| **BEH-001** | -10 str per scenario (-1.5), cap -40 | an `it` body contains no `step("` | ≥1 `step("Imperative sentence")` inside EVERY `it` (also `slow_it`/`ignore_it`) |
| **BEH-002** | -5 str per scenario (-0.75), cap -30 | name is `works`/`test`/`passes`/`should work`/`should pass`/`can work`/`can pass`, starts with `test `, or contains `is unresolved` | name the product outcome |
| **ORA-001** | **blocker** | `real_assertion_count == 0` for the file, **or** any scenario has a pending STATEMENT: a line that IS `pass_todo`, `pass_do_nothing`, `pass_dn`, `pending`, `pending(`…, `fail("todo:`…, or a `skip(` call outside a string | a real `expect(...)`/`assert_*`/`check(` in the body; an in-development spec goes RED through a failing real assertion, never through a pending marker |
| **ORA-002** | **blocker** | a scenario asserts source text (`expect(source.contains(`, `expect(file_read(`…`src/`…, the words `source text oracle`) **or** a tautology: `expect(<numeric literal>)…` or `expect(x).to_equal(<exactly the text x was bound to>)` for a `val` **or `var`** `x` that was not reassigned before the assertion (fixed 2026-09-05: `var` no longer exempts, and a trailing `# comment` no longer hides the match) | assert what the product returned, never what you just typed |
| **ORA-003** | -10 ora per literal (-2), cap -30 | `expect(x).to_equal(<numeric literal>)` without `# oracle:` or `# explained:` on the SAME line | `expect(n).to_equal(8)  # oracle: plan §2 lists eight groups` (the marker excuses ORA-003 only; it does NOT excuse a tautology) |
| **TRC-001** | -20 trc (-3) | no `REQ-` and no `@req` anywhere | `# @req REQ-<AREA>-<NNN>` inside each `it` body |
| **TRC-002** | **blocker** | a line carrying a `REQ-…` id AND the word `planned` or `selected`, whose id is never bound inside an `it` | never write "planned"/"selected" on a REQ line |
| **TRC-003** | **blocker** | any `REQ-…` token outside a `"""` block (header comments, `@req` above the `it` line, fixture strings) that is not also inside some `it` body | declare REQ ids ONLY inside `it` bodies; a header may name them only inside the `"""` docstring |
| **EVD-001** | -10 evd per stepped scenario (-1.5), cap -30 | a scenario with a `step(` has no capture line inside its body | inside the body, immediately before the step it documents: `# @capture(<kind>): <what is retained>` (docgen attaches it to the NEXT step — see `spipe_docgen/parser.spl` `pending_capture`), or a real call: `evidence_manifest(`, `compare_evidence(`, `render_manual(`, `capture_*`, `terminal_grid`/`tui_grid`/`gui_image`/`action_trace`/`bit_table`/`binary_layout`, or a `<spec>.evidence.sdn` name. **A `#` comment counts ONLY through `@capture` or `.evidence.sdn`** (fixed 2026-09-05: `# evidence(...)` prose no longer scores) |
| **COV-001** | -20 cov (-2) | the file says `must reject`/`shall reject`/`invalid input`/`boundary behavior`/`recovery behavior`/`unsupported behavior`/`ambiguity behavior` and NO `it` name contains negative/boundary/reject/invalid/recover/unsupported/ambigu/error | always include one adverse scenario, e.g. `it "rejects a database without a requirements table"` |
| **MNT-001** | -15 mnt (-1.5) | >1 scenario and no `@manual_section`/`@manual`/`@fold` anywhere | `# @manual_section: <name>` once above the `describe` |
| **MNT-003** | -10 mnt (-1) | a line starts with `@step ` (bare decorator) | `# @step: Label` |
| **MNT-004** | -10 mnt (-1) | `@internal`, `@qa-only`, `@execution-only` anywhere | don't |
| **MNT-006** | -10 mnt (-1) | `before_each` and `setup` both present and no `fn setup` | name the helper `fn setup_<domain>()` |
| **MNT-007** | -10 mnt (-1) | the file lacks any of the four substrings `doc/01_research/`, `doc/03_plan/`, `doc/04_architecture/`, `doc/05_design/` | a `# Lifecycle:` comment listing one EXISTING file under each — and see MNT-009 |
| **MNT-009** (scan) | -10 mnt (-1) per path | a `doc/01_research/…`/`03_plan`/`04_architecture`/`05_design` token does not exist on disk (trailing `.`/`,`/`;`/`:`/`)` are stripped since 2026-09-05; a bare directory is ignored) | never fabricate a path; if no research/architecture/design doc exists for the plan, accept the single -1 from MNT-007 |
| **MNT-002** (scan) | -25 mnt (-2.5) | no current `doc/06_spec/<mirror>.md` | regenerate with `spipe-docgen` when a full CLI exists; otherwise budget for it |

Acceptance-spec shape that keeps ALL of the above (this is the file measured below;
`# @tag:in-development` stays on line 1 — it is a separate runner mechanism and
costs nothing):

```simple:skip
# @tag:in-development
"""
## Purpose and audience
Acceptance oracles for the open remains of doc/03_plan/<plan>.md (<which checkbox>).
Audience: the operator who closes that checkbox and needs one spec that turns
RED-to-GREEN when the promised export lands.
## Operator workflow
bin/simple test test/03_system/plan_acceptance/<name>_spec.spl
## Compatibility and limitations
Tagged in-development: it pins the promised interface and fails until the
plan checkbox is implemented. Unsupported: running under the Rust seed.
## Verification guidance and troubleshooting
The captured `.evidence.sdn` sidecar records every step; a missing
`<promised symbol>` is the expected RED until the plan lands.
"""
# doc-path: doc/03_plan/<plan>.md
# Lifecycle: doc/01_research/<existing>.md ;
# doc/04_architecture/<existing>.md ;
# doc/05_design/<existing>.md
# @manual_section: plan-acceptance

use std.spec.{describe, it, expect}
use std.nogc_sync_mut.io.file_ops.{file_read, file_exists}
use std.nogc_sync_mut.test_runner.req_trace.{generate_req_trace_md}

val req_trace_md_path = "doc/08_tracking/trace/req_trace.md"
val test_db_path = "doc/08_tracking/test/test_db.sdn"

fn read_or_fail(path: text) -> text:
    match file_read(path):
        case Ok(content): content
        case Err(e): fail("could not read {path}: {e}")

describe "sspec_modernization_plan.md — req_trace.md generation":

    it "`req_trace.md` is regenerated from `test_db.sdn` on every test run":
        # @req REQ-SSPEC-PLAN-REQTRACE-001
        step("Read the committed test database that seeds the trace")
        val db = read_or_fail(test_db_path)
        step("Generate the requirement trace from it")
        val rendered = generate_req_trace_md(db)
        val committed = read_or_fail(req_trace_md_path)
        # @capture: evidence_manifest("req_trace_generation") -> req_trace_generation_spec.evidence.sdn
        step("Compare the generated trace with the committed one")
        expect(rendered).to_equal(committed)

    it "rejects a test database without a `requirements` table instead of writing an empty trace":
        # @req REQ-SSPEC-PLAN-REQTRACE-002
        step("Generate the trace from a database that lacks the requirements table")
        val rendered = generate_req_trace_md("schema: test_db/v1\n")
        # @capture: evidence_manifest("req_trace_reject_missing_table") -> req_trace_generation_spec.evidence.sdn
        step("Verify the generator refused rather than emitting an empty document")
        expect(rendered).to_contain("error: missing requirements table")
```

**Measured 2026-09-05** (the exact text above, file `build/nb/fixtures/worked_example_spec.spl`):
`GATE SCORE 100 raw=100 blockers=0` and `SCAN SCORE 97 raw=97 blockers=0`
(only finding: `SSDOC-MNT-002 -25 mirrored manual is missing`). Command:

```bash
sh scripts/check/sspec-score-seed-lane.shs build/nb/fixtures/worked_example_spec.spl
```

Calibration the same run proved (so the lane measures the REAL scorer, not a
guess): a one-finding-per-rule fixture predicted from the source at 75
measured **75** with every dimension matching; a four-blocker fixture measured
**49** (`raw=68`); `var x = 7` / `expect(x).to_equal(7)` measured **49**
(ORA-002 + ORA-001); the same `var` reassigned in a loop before the assertion
measured **100**.

### Traps that cost real points (each observed in the 2026-09-05 acceptance batch)

- `# @capture` ABOVE the `it` line (the old template shape) closes the previous
  scenario and is attributed to nothing — EVD-001 still fires. Put it INSIDE the
  body.
- `# @req REQ-X` above the `it` line is a DECLARATION outside any scenario —
  TRC-003 blocker unless the same id also appears inside a body.
- `var x = 7` + `expect(x).to_equal(7)  # oracle: ...` — the `# oracle:` marker
  silences ORA-003 but the line is still an ORA-002 tautology (blocker). Eight
  such pairs across three specs were written on 2026-09-05 because the scorer
  then exempted `var` and ignored the trailing comment; both holes are closed
  and those three specs now measure 49.
- `# evidence(...)` prose inside the body no longer counts as a capture (specs
  with an EVD-001 finding went from 8 to 20 of 35 when that closed).
- A docstring sentence ending `…/plan.md.` used to be a MNT-009 stale-link
  finding; punctuation is now stripped, but a genuinely wrong path still costs.
- Any of these anywhere in the file, even in prose: `must reject`, `invalid input`,
  `boundary behavior` → you now owe an adverse-named scenario (COV-001).
- Never write a literal `"""` inside a `#` comment: until 2026-09-05 it flipped
  the scanner's docstring state and hid every later line from the per-line
  rules (the scaffold template scored 49 that way). Fixed, but a `"""` in a
  code line or string still toggles it — keep fixture docstrings balanced.
- The gate's cache (`.simple/cache/sspec-score-gate/`) keys on path + source
  hash only; after touching `src/app/sspec_maintain/`, delete it or old scores
  are reported.

### Measuring on this host (no full CLI deployed)

`simple sspec-maintain scan` needs the full pure-Simple CLI, which is not
deployed here (`bin/simple` and `bin/local/phase2-*/simple` are the bootstrap
CLI; `simple_seed run src/app/sspec_maintain/main.spl` dies in the seed's
parser). The working lane is

```bash
sh scripts/check/sspec-score-seed-lane.shs <spec.spl|dir> [...]   # ~60s for 40 specs
```

It reshapes whitespace-only copies of the five scorer modules for the seed's
older grammar, PROVES each copy equals its source modulo whitespace/comments
(sha1 of the residue; a DIFF is exit 2), substitutes three named deltas the
seed forces (zero-arg `split()`, `sha256_text`, `file_exists` — all via runtime
externs, none in the rule logic), and prints per spec `GATE SCORE n` and
`SCAN SCORE n` plus every finding with its rule id and deduction. Read the
numbers; the script itself judges no threshold. Why the other lanes are dead
(all measured 2026-09-05): `phase2 native-build` fails on a three-line hello
world (`AOT compile error ... <invalid-heap:...>`, both backends) and exits 139
after monomorphize completes on the analyzer entry; the seed's per-spec `run` lane dies on
`variable always_inline not found` loading `file_ops` — records in
`doc/08_tracking/bug/`.

## Typed evidence (Modern SSpec)

An **observation** is what the capture recorded; an **oracle** is the typed
check that decides pass/fail — never assert on a string built from the
observation itself.

| Surface | Primary oracle |
|---|---|
| Interactive (TUI/GUI) | `tui_text_exact`/`style`/`scoped`/`masked`/`semantic_and_grid` profile over `TerminalCell` grid |
| Text protocol | `ProtocolTrace`/`ProtocolFrame` checks: exact / full_pattern / ignore(reason) / multiset / bind+same_as |
| Binary layout | `BinaryLayoutIR` field/bit checks (round trip, one-hot, adjacent-preservation, reserved policy) |
| Domain profile (scene/sim/audio/perf/ML/hw) | oracle bundle over the profile's canonical evidence |

For a perf profile, pair baseline and candidate cohorts on the same workload,
host, fixture, warmup, and sample count. Record immutable binary identities,
p50/p95 time, and peak/steady RSS for each startup, warm, or build row. First
seek an improvement in both time and memory. If one metric regresses, accept
the tradeoff only when `candidate_p95 / baseline_p95 +
candidate_peak_RSS / baseline_peak_RSS < 2` beyond measurement noise and both
independent hard budgets pass. Report both ratios and their sum. Missing or
unmatched samples cannot pass; use `perf_joint_compare_v1` for the typed SPipe
verdict, and keep release cohort-size gates separate.

Module: `src/lib/common/spec/evidence/model.spl` (selectors, `OracleCheck`,
`OracleSpec`), `evidence_comparator.spl` (`compare_evidence`).

```text
val checks = [
    check_exact("frame.type", "SYN"),
    check_full_pattern("frame.nonce", "hex:16"),
    check_ignore("frame.timestamp", "non-deterministic wall clock"),
    check_multiset("frame.flags", ["ACK", "URG"]),
]
val spec = oracle_spec("protocol.v1", checks)
```

```text
# correlate a request id echoed back in the response
val checks = [
    check_bind("request.id", "req_id"),
    check_same_as("response.id", "req_id"),
]
```

```text
val result = compare_evidence(evidence, spec)
expect(result.status).to_equal(EvidenceStatus.passed)
```

**Fail-closed rules:** parse error fails · unresolved selector fails ·
ambiguous cardinality fails · `check_ignore` without a reason fails · a spec
where every check is `ignore` (no positive oracle) fails · closed-mode
(`oracle_spec`, not `oracle_spec_open`) rejects undeclared fields · bind-only
oracles fail vacuity · non-numeric tolerance fails · tolerance overflow fails ·
manifest digests must be 64 hex characters.

For parent-authoritative actor/process scenarios, keep actor and process
observations separate: use closed `actor-channel-authority/v1` for the
same-thread scheduler-owned actor compatibility surface and closed
`parent-commit-piped-result/v1` for framed child-result ingress/commit/lifecycle.
The canonical steps, manuals, and blocked Stage-4 commands are in
`doc/03_plan/sys_test/actor_channel_authority.md` and
`doc/03_plan/sys_test/parent_authoritative_actor_process.md`. A source-built
`CanonicalEvidence` value is a real oracle check but not retained execution
provenance; do not label an authored mirror generated until pure-Simple docgen
and maintenance pass, and never substitute the Rust seed.

Guide: [`doc/07_guide/infra/sspec_typed_evidence.md`](../../doc/07_guide/infra/sspec_typed_evidence.md);
design: [`doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md`](../../doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md);
plan: [`doc/03_plan/infra/sspec/modern_sspec_parallel_agents_plan.md`](../../doc/03_plan/infra/sspec/modern_sspec_parallel_agents_plan.md).

## Writing a Simple Counterparts Compare Test

The **Simple Counterparts Compare Test** program runs the Simple implementation
and an independent open-source counterpart over the same input at a frozen
boundary (`<domain>.<mdsoc-layer>.<stage>@<schema-version>`), then compares
under a declared relation. Before writing a new differential spec, check
`doc/00_llm_process/feature_expert/counterpart_conformance/skill.md` — there
is exactly one such pipeline, do not start a second.

Import surface:

```text
use std.spec.evidence.counterpart.model            # frozen contracts (common)
use std.spec.evidence.counterpart.evidence_projection
# registries / converter graph / relation engine / matrix / artifact store:
# src/lib/nogc_sync_mut/spec/evidence/counterpart/
```

**A provider that cannot run reports `ProviderStatus.unavailable` and the run
is REJECTED — never reported as a pass.** Do not fabricate the expected
counterpart output from the candidate's own output, and do not substitute a
hand-typed literal for what the counterpart tool actually printed.

Two harness facts that cost lanes hours:

- **`executed=0` in a verdict is a parse error; `timeout=1` is a harness
  budget kill.** Neither is evidence for or against the thing under test —
  don't record either as a result.
- **Use `--no-session-daemon` for real counterpart-tool invocations.**
  Measured ~38x faster on a minimal spec (0.68s vs 26.08s default) because the
  session daemon runs a full-tree lint pass twice per run; it also caps a
  worker at 120s, which a real subprocess call (e.g. `vulkaninfo`, `glslang`)
  can exceed. Pair with `--timeout <secs>` when a real tool call needs more
  room:

```bash
bin/simple test test/01_unit/infra/counterpart/<spec>.spl --no-session-daemon --timeout 60
```

- **Lint cost picture changed materially (2026-08-18).** The 2026-08-18 06:12
  seed redeploy (env-cache + parser fixes; root cause in
  `doc/08_tracking/bug/lint_timeout_hwir_zca_rows_2026-08-17.md`) cut lint
  fixture cost sharply (e.g. a tracked fixture 49s -> 14s; a 501-line /
  125-fn arithmetic file lints in ~76s vs the pre-fix ~436s for a smaller
  90-fn file). Any lint-budget numbers dated 2026-08-17 or earlier in this
  skill or in `.claude/rules/commands.md` predate the fix — re-measure before
  relying on them. Fresh cross-language numbers:
  `doc/10_metrics/startup/cross_language_compute_compile_benchmark_2026-08-18.md`.

Every lane must ship a sabotage spec that turns green to red — "the adapter
ran" is not an acceptance criterion. Add a new provider or plan as a
**descriptor**, not by editing central registry files. See also Boundary,
Counterpart, Independence Group, Relation, Execution Receipt, GPU Gate,
Vacuity, and Conversion Loss in `doc/glossary.md`.

## Declare the entry layer

A compiler-layer spec (parser, HIR, MIR, borrow-check, codegen, …) sometimes
must hand-build its input at a mid-pipeline layer — e.g. constructing HIR
directly — when a front-end gap makes real source text unusable; that is
legitimate, but state *why* in the spec header (cite the blocking bug) and say
which layer the spec actually reached. A pipeline of mid-layer specs can each
pass while the layers don't connect. Where feasible, pair mid-layer specs with
at least one end-to-end spec that drives real source text through the whole
chain (source → parse → HIR → MIR → the layer under test); the e2e spec is
what proves the wiring, not just each stage in isolation. Worked example:
`test/01_unit/compiler/borrow/iso_move_pipeline_spec.spl` (mid-layer, header
explains the front-end gap it works around) paired with
`test/01_unit/compiler/borrow/iso_use_after_move_e2e_spec.spl` (end-to-end via
`parse_full_frontend`) — the e2e spec caught a real defect every mid-layer spec
missed.

## Test API Imports

Use `std.spec.*` as the canonical SSpec test-library import in new executable
specs:

```text
use std.spec.*

describe "Feature":
    it "operator completes the primary flow":
        step("Open the feature surface")
        expect(surface.status).to_equal("ready")

        step("Submit valid input")
        expect(result.message).to_contain("saved")
```

For CLI/TUI-facing scenarios, include a real text capture so readers can inspect
what the surface looked like. Use
`test/02_integration/app/ide/ide_feature_check_integration_spec.spl` as the
current model: it records `**TUI Captures:**`, writes
`build/test-artifacts/.../feature_check_tui.txt`, verifies the capture matches
the command output, and mirrors the sample under `doc/06_spec/...`.

`std.spipe` remains a compatibility alias that re-exports the same public
surface for existing specs. `Given_*`, `When_*`, and `Then_*` helpers are legacy
manual text helpers; prefer `step("...")` for new scenario manuals. Do not
create feature-specific replacements for `describe`, `it`, `expect`, `step`, or
the built-in matchers. UI, SGTTI, Draw IR, MCP, and protocol checks should add
helper functions that run inside normal SSpec `it` blocks executed by SPipe.
SGTTI must be zero-overhead in production paths. Keep SGTTI imports and capture
builders in explicit test/debug entrypoints; normal product entrypoints must not
import `std.ui_test.sgtti`, `SgttiTestDriver`, or debug-TUI capture modules. For
native entry-closure builds, SGTTI should be elided when not imported. Any spec
that introduces SGTTI evidence must include an import-boundary check proving the
normal path does not construct or poll the SGTTI surface.

For file/process/env I/O inside specs, import the existing facades from
`std.io_runtime` or `app.io.mod` (`file_read`, `file_write`, `file_exists`,
`process_run`, `env_get`, …) — do NOT declare raw `extern fn rt_*` intrinsics
in a spec. Spec/test files live outside the privileged runtime tiers
(`src/lib`, `src/runtime`, `src/compiler`), so a raw `rt_*` extern now trips the
`raw_rt_access` lint (warning). Route through a facade, e.g.
`use app.io.mod.{file_read_text, file_write}`.
The same rule applies to evidence tools and fixture helpers: minimize runtime
coupling first. Prefer an existing facade or add the smallest owner-module
facade instead of adding tool-local `rt_*` aliases, runtime-backed fixture
bypasses, direct backend field poking, or env/process shortcuts. A build-local
alias is a last-resort compatibility shim, not the default path for new
capability. Only runtime-owned lanes, or lanes with a proven runtime/codegen bug
and a focused gate, should edit the runtime boundary.

Before adding any new `rt_*` import, extern, wrapper, alias, runtime-backed
fixture bypass, or direct backend field access outside `src/runtime/**`, record
the decision in the lane state with `runtime_need`, `facade_checked`,
`chosen_path`, and `rejected_shortcuts`. The default `chosen_path` is
`reuse-facade`; if that is not enough, use `add-smallest-owner-facade` or
`fix-codegen-runtime-owner` before `runtime-owned-change`. Rejected runtime
shortcuts, especially fixture-only branches that hide real pixel mismatches,
must stay recorded so later agents do not repeat them.

Before touching runtime-adjacent code in an existing lane, read that lane's
recorded `rejected_shortcuts` first; do not retry a rejected `rt_*`, fixture
bypass, backend-poke, or generated-code workaround unless new evidence changes
the decision.

> **An unimplemented dispatch arm returns an error; it never aborts the
> process.** Five `_ => unreachable!(...)` fallbacks in the interpreter's winit
> SFFI turned any unimplemented extern into a whole-process abort with a
> panic-inside-panic, destroying the diagnostics of the very run that found it
> (`dispatch_window called with unexpected name:
> rt_winit_window_staging_ptr` killed a demo launch instead of failing one
> call). They are now `Err(unknown_function(name))`. Any name-dispatch table you
> add — extern router, capture-kind registry, backend selector — must make its
> default arm a catchable error so the run still reports what was missing.

Before handoff, run `sh scripts/audit/direct-env-runtime-guard.shs --working`
for runtime-adjacent lanes and treat any new raw env/process/runtime access
outside owner modules as a fix-before-done issue.

For UI layout, border, color, style, or text-bound parity, prefer structured
Protocol-v2 Draw IR evidence with
`/api/test/draw-ir/diff?baseline=...&capability=draw_ir` or
`common.ui.draw_ir_diff` before relying on pixel-only assertions.
For GUI render-location assertions, use
`/api/test/draw-ir/layout?id=...&capability=draw_ir` or `expect_draw` to prove
the stable id, role/kind, geometry, hit rect, parent, and computed style inside
the SSpec case.

## UI-lane specs & diagnostics

`std.diag` (`src/lib/nogc_sync_mut/diag.spl`, guide
`doc/07_guide/infra/debugging/easy_debug_infra.md`) is the shared debug
primitive set (P0 of `doc/03_plan/ui/testing/ui_test_infra_plan.md`) that
UI-lane specs should instrument with rather than ad-hoc `print`:

```text
use std.diag.{dbg_stage, dbg_deadline, dbg_deadline_clear, dbg_time_begin,
              dbg_time_end, dbg_summary, dbg_provenance, dbg_event_hop,
              dbg_force_facet, dbg_diag_reset}
```

- `dbg_stage(component, stage)` — stage tracer, ring cap 256; `dbg_deadline(label,
  budget_ms)` / `dbg_deadline_clear` — cooperative (thread-free) watchdog,
  breach dumps stage history once; `dbg_time_begin/end(label)` + `dbg_summary()`
  — aggregating timers, the quadratic-path finder; `dbg_event_hop(chain_id, hop,
  detail)` — one line per event hop; `dbg_provenance(claimed, actual, context)`
  — ALWAYS-ON anti-fakery assert (never gated).
- Gate with `SIMPLE_DIAG=all|stage,watchdog,timers,events` (read once, cached).
  Since specs run in the same process as module load, use the two test-only
  hooks instead of env: `dbg_force_facet(facet)` to force a facet on mid-spec,
  `dbg_diag_reset()` to clear all module state between `it` blocks.

**Two interpreter landmines proved during the P0 spec work** (both documented
in `diag.spl`'s header and `diag_spec.spl`'s header comment):
1. `if val Some(x) = dict.get(k):` **silently never matches** — `Dict.get()`
   returns the raw value or `nil`, NOT a `Some(..)`-tagged Option. Use
   `dict.get(k) ?? default` or `!= nil` instead.
2. Module globals mutated inside functions are **stale when read directly from
   a spec `it` block** — the interpreter snapshot the `it` block sees does not
   reflect writes made by module functions. Always assert through the module's
   own accessor functions (e.g. `dbg_last_emit()`, `dbg_timer_stats(label)`),
   never by reading a module-level `var` directly from the spec.

**Two more spec-authoring landmines proved by the 2026-07-20 web/GUI/WM/GPU/
DrawIR/3D hardening campaign** (found independently by four separate lanes —
treat both as default assumptions when writing a spec or probe):
3. **A top-level `fn` mutating a top-level module `var` does not persist** —
   not just when read from an `it` block (landmine 2 above) but between the
   function's own calls. A probe that increments a shared `pass_count`/
   `fail_count` inside a `check()` helper prints every PASS/FAIL line
   correctly and then reports `0/0` in its summary — a silent false green
   in the exact place you look for the verdict. Thread an immutable tally
   struct (or a small class mutated via `me`) through the case functions and
   return it; never accumulate through module scope. Always prove the
   failure path is real with a deliberate-red run (expect nonzero rc) before
   trusting a probe's `fail=0`.
4. **The `simple test` daemon evaluator and `simple run` diverge on
   optional-returning lookups compared with `== nil` / `!=`** — a helper
   returning `text?` and compared that way passed under `run` and in 10 of 11
   daemon examples, then mis-evaluated equal values as changed only in the
   larger (~20+ element) daemon case. Avoid optionals in comparison paths in
   spec-support helpers; use a membership check or `.has()` + `[]`. Tracked:
   `doc/08_tracking/bug/bug_sspec_daemon_optional_lookup_equality_divergence_2026-07-20.md`.
   Corollary: a spec that is green under ONE runner is not proven — the
   campaign's convention of shipping a `bin/simple run` probe mirror
   alongside each spec exists precisely to surface this class.

**UI interaction (Playwright-like `UiTest`/`locator`) is designed, not yet
implemented.** See `doc/05_design/ui/testing/ui_test_infra_design.md` (the
`UiSession`/`Locator`/`Lane` API) and `doc/03_plan/ui/testing/ui_test_infra_plan.md`
(phases P1-P6). Specs that need to click/type/snapshot a live UI should follow
that plan rather than hand-rolling a driver against `ui.test_api`/SGTTI directly.

## Rendering Checks (`expect_draw` style)

For GUI, Web, 2D, Draw IR, and WASM rendering specs, use `expect_draw`-style
helper functions inside normal SSpec `it` blocks. The helper may wrap repeated
setup/readback, but it must contain real assertions and must not replace
`expect`, `describe`, `it`, or the canonical matchers.

For GUI/web font work, reuse the canonical `FontRenderer` and assert semantic
`DrawIrComposition` text/style before backend/readback evidence. `WebIR` remains
the existing semantic/layout model; transient `FontRenderBatch` atlas/device
material belongs only to Engine2D, never WebIR or Draw IR. The canonical
Web producer uses the HTML/WebIR-to-DrawIR owner; the canonical GUI producer
uses `widget_tree_to_draw_ir`, never a private widget command collector. The
submitted payload must be that exact composition before dispatch can pass; a
separate frame event leaves dispatch `not_requested`. Preserve the executor's
exact readback source instead of replacing it with generic provenance. The
canonical WM frame route is `SharedWmScene -> DrawIrComposition -> Engine2D`;
`shared_wm_scene_render_*_to_backend` and `_to_pixel_buffer` are compatibility
renderers, not selected-font completion. Reject evidence built on an app-private
font draw path or on Engine3D HUD/world as a GUI/web/2D shortcut. A synthetic
composition is supporting evidence only: production acceptance must exercise
the real hosted frame owner, canonical SimpleOS entry wiring, and the retained
QEMU framebuffer crop, with platform backends limited to final-pixel
presentation.

Shared-font SSpec manuals freeze these exact steps: `Load the pinned multilingual
font manifest`; `Accept exact-face-bound simple-script shaping`; `Prepare one
shared font batch for 2D and 3D`; `Emit the selected font composite program and
plan compilation`; `Prove native submission and device readback`. Engine3D
HUD/world stays a separate consumer lane. Full rules live in `$sp_dev` under
“Shared multilingual font work.”
The final irreversible registered-only SimpleOS shaping scenario uses exact
validated Arabic/Devanagari registered bytes, no host font ABI or filesystem
access after the mode switch, handle-free Draw IR, and the existing
selected-byte `FontRenderer`; it never implies a QEMU framebuffer PASS.
AC-13 review rejects raw `rt_mutex_*` ownership in font modules, mutable
module-global engine pools, and hosted unsynchronized generation counters;
freestanding initialization constraints must be repaired through the existing
facades rather than by adding parallel runtime owners.
NFR-008 promotion must flow from `VulkanFontCompositeEvidence` and
`vulkan_font_stage_evidence_ready` into durable `FontPerfBudgetEvidence`, then
through `read_font_perf_evidence` and `expect_font_perf_budget`. `queue_device`
is one fused submit-through-device-completion interval; the later `sync` field
is fence observation, not disjoint device time. Offscreen rendering records
`not-applicable-offscreen` presentation and still requires device readback.
Vulkan promotion also requires the exact pinned precompiled-SPIR-V hash;
magic-valid alternative modules and runtime GLSL remain unpromoted. The checker
requires extracted optimization/font source bytes to match their emitter-declared
hashes and rejects missing or malformed hashes before compilation. A well-formed stale
Vulkan source may compile and retain `.comp`/`.spv` candidates for review, but
evidence remains invalid until both source and artifact pins match.
Portable font admission aggregates only `PORTABLE_COMPUTE_TARGETS` and first
requires emitted semantics to match `PORTABLE_COMPUTE_EXPECTED_SEMANTICS`,
`candidate_compiled=true`, and `artifact_validated=true`. Evidence records the
compiler and validator path/version/SHA-256; Vulkan additionally requires a
passing `spirv-val` row. Stale pins remain `pinned_verified=false`. Independent
review may then update tracked source/artifact pins, after which a reproducing
run must set `pinned_verified=true`; never repin merely to green the first run.

For RenderDoc evidence, use the shared helper interface instead of spelling
`renderdoccmd` directly in each spec or check script:

- `scripts/tool/renderdoc-evidence.shs capture-simple` for the Simple
  in-application `rt_renderdoc_*` Vulkan Engine2D path.
- `scripts/tool/renderdoc-evidence.shs capture-html` for original RenderDoc
  Chrome HTML/CSS capture.
- `scripts/tool/renderdoc-evidence.shs capture-electron-html` for bundled
  Electron Chromium HTML/CSS capture.

Record `.rdc` path, `RDOC` magic validation, capture log path, and any
host-unavailable reason as artifact captures. Screenshot-only evidence is not
Vulkan IO-level RenderDoc evidence.

For HTML-backed GUI modernization, screenshots and DOM audits are not enough
when a lane claims event handling. Require structured Electron interaction
evidence for focus, keyboard/input, pointer, and click delivery on visible
controls, or an explicit host-unavailable result. The production GUI/web
renderer parity wrapper now consumes
`scripts/check/check-wm-browser-event-routing-evidence.shs`; a green production
claim must expose `production_gui_web_renderer_parity_event_routing_*` with
focus, move, maximize, title-command, text-input, pointer-down, pointer-up, and
browser timing/animation proof: `performance_now_available=true` with a positive
`performance_now_delta_ms`, at least two animation frames,
`css_animation_probe=true`, and `blur_or_tolerance=false`.

For GUI/web/2D Vulkan comparison, use
`scripts/setup/setup-gui-web-2d-vulkan-env.shs --check` for readiness,
`--browser-backing` for focused direct Electron Chromium backing proof, `--run`
for direct Electron/Chrome/Simple launch probes, and
`--renderdoc-simple` for the Simple in-application RenderDoc debug path on a
prepared Linux or macOS RenderDoc host. Normal runs use the repo-managed
self-hosted `bin/simple` selected by the wrapper. If it is unavailable or lacks
the current RenderDoc externs, report the bootstrap/runtime gap; never substitute
the Rust seed. Use all-lane `--renderdoc` only for cross-surface
evidence collection. For Windows setup, read
`doc/07_guide/app/ui/gui_web_2d_vulkan_setup.md`: `vulkaninfo --summary`,
DirectX availability, Chrome installation, and Electron installation are host
readiness only, not browser Vulkan proof. Vulkan SDK readiness requires a fresh
shell where `glslangValidator`, `spirv-as`, and any required shader compiler
such as `dxc` resolve; if the SDK installer is canceled at an administrator
prompt, record `sdk-tools-missing`. The Mac setup starts with Homebrew Vulkan tooling
(`vulkan-tools`, `vulkan-loader`, `vulkan-headers`, `molten-vk`,
`spirv-tools`, `glslang`) and `vulkaninfo --summary` showing the Apple GPU
through MoltenVK. That only proves host readiness. Completion evidence still
needs Simple Vulkan/Engine2D readback or RenderDoc proof, original
Chrome+RenderDoc proof, Electron+RenderDoc proof, and production GUI/web parity
proof. If Chrome or Electron renders pixels but its log says `angle=vulkan` was
not in the allowed implementations, classify the browser lane as
`vulkan-angle-unavailable`; do not treat the bitmap as Vulkan-backed proof.
Browser `RDOC_RENDERDOC_HOOK_CHILDREN=0` and Chromium `--in-process-gpu` runs
are diagnostic only unless they still emit valid browser GPU-process `.rdc`
evidence with `RDOC` magic and prove Vulkan remains active.
The aggregate audit must also expose comparison artifact status keys:
`gui_web_2d_vulkan_comparison_fixture_status`,
`gui_web_2d_vulkan_comparison_artifact_status`,
`gui_web_2d_vulkan_comparison_artifact_reason`,
`gui_web_2d_vulkan_electron_argb_viewport_match_status`,
`gui_web_2d_vulkan_electron_argb_file_status`,
`gui_web_2d_vulkan_electron_argb_nonblank_status`,
`gui_web_2d_vulkan_chrome_argb_file_status`,
`gui_web_2d_vulkan_chrome_argb_viewport_match_status`,
`gui_web_2d_vulkan_chrome_argb_nonblank_status`,
`gui_web_2d_vulkan_simple_evidence_file_status`, and
`gui_web_2d_vulkan_simple_backend_status`. The audit may still emit
`gui_web_2d_vulkan_chrome_screenshot_*` diagnostic keys, but a missing Chrome
PNG is not a comparison blocker when the Chrome ARGB artifact is present,
viewport-matched, and nonblank.
Artifact presence is not a pixel-equivalence claim. Require
`gui_web_2d_vulkan_pixel_comparison_status=pass`,
`gui_web_2d_vulkan_pixel_comparison_mode=pairwise-argb-diff`, ARGB metadata for
Electron/Chrome/Simple, and the zero-mismatch pairwise diff statuses
`gui_web_2d_vulkan_electron_chrome_pairwise_diff_status`,
`gui_web_2d_vulkan_electron_simple_pairwise_diff_status`, and
`gui_web_2d_vulkan_chrome_simple_pairwise_diff_status` before claiming the
Electron baseline, Chrome Vulkan-backed render, and Simple GUI/web/2D Vulkan
render match pixels. If the aggregate reports
`gui_web_2d_vulkan_pixel_comparison_status=fail` with
`gui_web_2d_vulkan_pixel_comparison_mode=pairwise-argb-diff-mismatch`, treat it
as a real pixel mismatch to fix, not as missing evidence.
Browser Vulkan proof must be read from
`gui_web_2d_vulkan_browser_backing_status`,
`gui_web_2d_vulkan_browser_backing_reason`, and
`gui_web_2d_vulkan_browser_backing_mode`; fallback bitmap comparison is not
Vulkan-backed browser proof, and the aggregate GUI audit must remain incomplete
until browser backing is `pass`.
Read current macOS blocker lanes from
`gui_web_2d_vulkan_renderdoc_blocker_status`,
`gui_web_2d_vulkan_renderdoc_blocker_reason`,
`gui_web_2d_vulkan_renderdoc_blocker_gate_count`, and
`gui_web_2d_vulkan_renderdoc_blocker_gates` before claiming that RenderDoc,
Simple, Electron, or Chrome Vulkan-backed capture is ready; blocker status
`blocked` is a completion blocker, not a warning.
GUI widget fixture evidence must also prove per-widget feature witnesses via
`gui_widget_rendering_fixture_coverage_renderdoc_fixture_widget_features`,
not only widget/class presence.
When the claim is that all GUI items are RenderDoc-tested, run
`scripts/check/check-gui-widget-renderdoc-goal-status.shs`; require
`gui_widget_renderdoc_goal_status=pass`,
`gui_widget_renderdoc_goal_widget_feature_covered_count=43`,
`gui_widget_renderdoc_goal_simple_gate_status=pass`,
`gui_widget_renderdoc_goal_electron_gate_status=pass`, and
`gui_widget_renderdoc_goal_blocked_gate_count=0`. Normal non-Mac runs may report
`incomplete`, but release or completion claims must use `--strict` with real
Simple Vulkan Engine2D and Electron Chromium/Vulkan `.rdc` evidence.
Defer Linux claims until platform-specific runbooks validate the same evidence
keys and RDOC gate contract.

For Tauri2 mobile renderer parity, use
`scripts/check/check-tauri-mobile-renderer-parity-evidence.shs`; it requires
desktop production GUI/Web parity first, iOS WKWebView screenshot evidence with
Metal markers, and Android WebView screenshot evidence with Vulkan/skiavk or
host-emulator Vulkan markers. It also requires the mobile MDI proof statuses
for events, capture, performance, and animation to pass. Read those from
`*_mdi_event_status`, `*_mdi_capture_status`, `*_mdi_performance_status`, and
`*_mdi_animation_status`; they are derived from the `[tauri-shell] mdi proof:`
JSON and prove event routing, viewport capture dimensions, `performance.now()`,
requestAnimationFrame, and CSS animation support. Treat `F/DEBUG`,
`Fatal signal`, `VulkanManager`, `Headless UI completed`, or subprocess parse
failures in Android logcat as hard blockers, not as Vulkan proof.
Host/emulator ANGLE/Vulkan startup logs are supporting evidence only when
`com.simple.ui` remains foreground, a `[tauri-shell] render, html_len=` marker
is present, the screenshot is captured from the live app, and the MDI proof is
valid.

Prefer the strongest available oracle for the surface:

- HTML/CSS/WASM-backed surfaces: first assert HTML, DOM-visible text,
  attributes, layout-relevant objects, or canvas/wasm bridge state.
- Draw IR and object-model surfaces: assert emitted draw commands, scene nodes,
  object state, bounds, colors, event/source metadata, or deterministic hashes.
- Native GUI/raster-only surfaces: use screenshots, goldens, framebuffer
  readback, pixel diffs, or hashes as fallback or supplemental evidence.

Do not accept placeholder rendering passes: no `pass_todo`, no
`expect(true).to_equal(true)`, no empty draw helpers, and no screenshot-only
claim when HTML, Draw IR, object state, or visible-text evidence is available.
If the host cannot execute a renderer, skip with a concrete reason or assert an
available non-raster oracle. Keep executable specs under `test/...`; generated
manual docs and evidence assets belong under `doc/06_spec/...`, and
`doc/06_spec` must never contain executable `.spl` specs.

Before final verify, run `sh scripts/audit/direct-env-runtime-guard.shs --working`
and `sh scripts/audit/direct-env-runtime-guard.shs --staged` so new app/gc env
reads and process calls use env/process facades instead of local `rt_env_get`,
`rt_process_run`, `rt_process_run_timeout`, `rt_process_spawn_async`,
`rt_process_wait`, `rt_process_is_running`, `rt_process_is_alive`, or
`rt_process_kill`.

For IDE Office Markdown/PPT rendering hardening, keep the canonical guide at
`doc/07_guide/app/ide_office_plugin_suite.md` current. Specs should prove the
Markdown GUI path uses `wysiwyg_preview_document_html` with escaped content and
CSS, while slide/PPT HTML render specs should prove escaped text, sanitized
`#RGB`/`#RRGGBB` colors, clamped geometry, and positioned slide boxes. The IDE
feature-check report must expose these markers in both TUI and GUI modes:
`css_doc=true escaped=true` for Markdown and
`ppt_html=true safe_css=true positioned=true` for slides.

### Simple Web production hardening

For Simple Web/browser production-boundary work, keep the selected Feature
Option C and NFR Option C contract current:

- final requirements live at
  `doc/02_requirements/feature/simple_web_browser_production_hardening.md` and
  `doc/02_requirements/nfr/simple_web_browser_production_hardening.md`;
- executable traces belong in `test/01_unit/app/ui/web_auth_hardening_spec.spl`,
  `test/01_unit/app/ui/ws_handler_spec.spl`,
  `test/03_system/gui/simple_web_browser_production_hardening_spec.spl`, and
  `test/03_system/gui/wm_compare/production_gui_web_renderer_parity_hardening_spec.spl`;
- regenerate mirrored manuals with `bin/simple spipe-docgen ... --output
  doc/06_spec --no-index`, require `0 stubs`, and keep
  `find doc/06_spec -name '*_spec.spl' | wc -l` at `0`;
- canonical `/ui/ws` requires an origin-bound bearer token, legacy `/ws` returns
  `404`, and query-string bearer transport is non-authorizing even if
  `SIMPLE_UI_WEB_ALLOW_QUERY_TOKEN=1` is present;
- local Linux evidence may record deterministic `host-unavailable` rows, but
  macOS Metal, AMD ROCm/HIP, Windows DirectX, and real browser WebGPU native
  device-readback remain external-host gates until proven on those hosts.

For compiler cache, formal verification, loader, JIT, or accessor-forwarding
changes, add semantic invalidation specs. Public ABI changes, field-wrapper
changes, forwarded getter/setter changes, and generated accessor dependency
changes must miss stale interpreter, SMF, and JIT cache entries instead of
reusing old code. Keep the spec close to the cache owner and mirror it into
`doc/06_spec` as a readable scenario manual.

### Native HTTPServer benchmark evidence

Use the nginx measurements in `doc/10_metrics/webserver/nginx_baseline_2026-05-27.md`
and `doc/10_metrics/webserver/nginx_compare_baseline.sdn` as historical
reference. The Simple rows are pending and the release branch has no automated
parity gate. Follow `doc/07_guide/infra/testing/benchmarking.md` to collect
comparable measurements for a native HTTPServer performance claim.

Avoid boolean-wrapper assertions such as `expect(a == b).to_equal(true)` or
`expect(a != b).to_equal(false)`. Prefer direct value matchers such as
`to_equal`, `to_be_greater_than`, `to_contain`, or `to_be_nil`; use
`to_be(true/false)` only when the boolean itself is the behavior being tested.

### Notebook lanes

Notebook-lane specs verify interactive Python/computational-notebook sessions
(Jupyter, Codex) without requiring host QEMU, CUDA, or Vulkan. The
`NotebookExecutor` trait (`src/app/notebook/nogc_sync_mut/executor.spl`) is the
session seam: mode selection (`%mode`/`%%mode` magics), cell execution, probing
(available/skip:/blocked:), and interrupt/reset/shutdown.

Lane-gated specs use the composite spec grammar verbatim (`test_executor_composite_parse.spl`) and
reuse probing wording (skip: / blocked:) with the test runner. Test tiers:
- `test/01_unit/lib/notebook/` — unit tests for session lifecycle, cell-delta
  execution, magics parsing, and lane locks
- `test/03_system/tools/jupyter/` — system specs for live Jupyter sessions

Write SKIP-clean specs: lanes must gracefully skip when hardware is absent
(no host GPU, no QEMU boot). Link `doc/00_llm_process/feature_expert/notebook_lanes/skill.md`
for design and magics reference. See `doc/07_guide/app/tools/jupyter.md` for the user-facing
Jupyter integration guide.

### GPU-offload and effect discriminators

When a feature claims work is offloaded to the GPU (or that an effect like
transparency/blend is applied), the spec must *discriminate the claim*, not just
observe a pass:

- **CUDA and Vulkan on one NVIDIA container remain distinct lanes.** Expose
  `NVIDIA_DRIVER_CAPABILITIES=compute,utility,graphics` and retain
  `nvidia-smi` plus `vulkaninfo --summary` as inventory, but never accept that
  inventory as execution. CUDA requires its own submit/readback receipt;
  Vulkan requires a separate selected-Vulkan submit/fence/device-readback
  receipt with no fallback. Neither headless result proves physical scanout.
  Prepare the campaign image with
  `scripts/setup/prepare-render-perf-8k80-container.shs`: the base is an NVIDIA
  CUDA devel digest, packages use the pinned snapshot, `vulkan-tools` and
  `/usr/bin/time` are mandatory, and `mesa-vulkan-drivers` is forbidden.
  Record Docker's immutable image ID and require NVIDIA Toolkit injection;
  never use Mesa Vulkan enumeration as NVIDIA evidence. For execution use
  `scripts/check/check-render-perf-8k80-container.shs` and the feature wiki at
  `doc/00_llm_process/feature_expert/render_8k80/skill.md`.

- **Legacy font payload bridge.** The checksum-verified
  `{CUDA,ROCM,HIP,OPENCL}_{VECTOR,BITMAP}_FONT_*` environment transport proves
  only the legacy payload bridge, not direct native dispatch. Its compatibility
  spec asserts BOTH states: with NO payload → CPU fallback
  (`gpu_returned_glyphs == 0`, `cpu_fallback_hits > 0`, reason
  `production-gpu-dispatch-not-wired`); with a matching payload → GPU stats
  (`gpu_returned_glyphs == 1`, `cpu_fallback_hits == 0`). Add a corrupt-checksum
  case that must be REJECTED (falls back). If the impl reports GPU-offloaded
  regardless of payload, it is a cover-up and the compatibility spec must fail
  it. See
  `test/01_unit/lib/common/text_layout/bitmap_font_gpu_offload_spec.spl`.
- **Shared font batch native proof.** Direct 2D/3D font composition must begin
  with the same batch generation plus quad/atlas payload hash (do not infer
  face/glyph identity from fields the current compatibility batch lacks), then
  separately prove compiled
  versioned entry, nonzero device/program/texture/sampler/pipeline handles,
  true atlas/destination allocation counts with guarded indices, atlas upload
  and bind, submit/draw, completed fence, and device-origin
  readback against an absolute CPU oracle. Emitted source, environment payload,
  upload alone, software backend names, simulation, or equal checksums are not
  native proof. Record unavailable hardware as `unavailable`; never promote it.
  Before native promotion, the exact Pure Simple shaping/corpus gate must accept
  the face for the language/script; a codepoint raster/layout witness alone is
  diagnostic and leaves the matrix cell `unavailable`.
  Run shared multilingual font acceptance SSpecs with
  `SIMPLE_NO_STUB_FALLBACK=1 bin/simple test <spec> --mode=native`; interpreter runs are diagnostics and cannot
  promote a manifest cell, backend, or performance row.
  The pure test runner and canonical `src/app/test/font_evidence_runner.spl`
  must share `build_interpreter_result_wrapper`, which appends `print_summary`,
  `get_executed_test_count`, and `get_exit_code` checks to the interpreted source.
  `CompileResult.Success` alone is false green: matcher failures only update
  spec state. Require exit 1 plus `test-runner: spec failed` for deliberate-red
  and exit 1 plus `test-runner: no examples executed` for zero-executed before
  using that runner as diagnostic evidence; reject 2/124/139. Use
  `scripts/check/fixtures/font_evidence_runner_fail_spec.spl` and
  `scripts/check/fixtures/font_evidence_runner_empty_spec.spl`. It must use the
  existing file facade, map every non-success `CompileResult` nonzero, and
  delete its temporary wrapper. Retain exact commands, runner binary SHA-256,
  and both logs under the canonical `$system_test` artifact path.
  Resolve matrix policy by exact language and category. Unknown axes fail
  closed, and `witness_family` must not be treated as a loadable asset unless
  the resolved status is `native` or `fallback`.
  Supplementary-plane/emoji claims must exercise a real format-12 cmap witness
  (currently `U+1F600`) and prove the selected run face owns the returned glyph
  ID; parser-only lookup is not fallback acceptance.
  Shaped-run rendering must fail closed unless the `OtFont` is explicitly bound
  to the same live runtime face generation, blob/runtime cmap glyph IDs agree
  for every codepoint, and cache/atlas identity includes face + generation +
  glyph index + size. A codepoint used as a fabricated glyph index or a stale
  freed handle is a hard failure. Engines consume the neutral text-layout run
  and `FontRenderBatch`, never the Skia shaper type directly.
  Preserve absolute source index and cluster identity inside each shaped glyph
  before any reversal/reorder; language/script/direction and current advance/
  offset metadata must stay aligned with glyph order. Cmap parity is direct
  material evidence only: complex scripts and multi-codepoint emoji sequences
  remain invalid while substitution/positioning completeness is false.
  Engine3D neutral HUD/world acceptance is CPU compatibility evidence only:
  world text projects one anchor into a screen-space billboard. It does not
  prove native texture upload, depth/occlusion, pipeline draw, fence, or
  device-origin readback.
  Distinguish GPU atlas composition from CPU glyph rasterization and from direct
  GPU outline rasterization.
  The OpenCL adapter must additionally prove the versioned shared source,
  generation-keyed atlas upload with load/unload invalidation, checked dirty-row
  offsets after the initial full upload, full upload on reset/gap/invalid dirty
  metadata, exact 0..14
  argument binding, submit/synchronize, and `device_readback`; conditional unit
  execution is not a release PASS when the device is unavailable.
  The CUDA adapter must prove the separately source-tracked Simple-generated
  PTX companion passes runtime PTX-hash, entry, and program-version checks,
  while checker/SPipe exact equality binds its pinned source and emitter-version
  hashes to the current Simple emission and
  the default 2D module provides no font entry; all 15 value/pointer slots are ordered exactly,
  atlas generation is invalidated on font replacement, each accepted prefix is synchronized before
  CPU-mirror parity is updated, and final pixels come from `device_readback`.
  Production loading additionally requires packaged or tracked Simple-generated
  PTX bound to an immutable trusted hash and program version; ignored `build/`
  output and caller-provided adjacent hashes are not trust anchors.
  The Metal adapter must prove compiler/runtime source equality, the optional
  native pipeline, exact 13-word/52-byte ABI, native-only typed routing (never
  `metal-on-vulkan`), completed prefix dispatch, and device-origin readback.
- **CLDR ranking replay.** A release top-language claim requires pinned
  `common/supplemental/{supplementalData,supplementalMetadata,likelySubtags}.xml`
  from the selected CLDR object, verified source hashes, two byte-identical
  `cldr_rank_languages` generations, and exact top-10 plus rank-11 comparison.
  Compare every language total and script subtotal with the checked-in derived
  ledger. The synthetic unit fixture proves scanner/arithmetic behavior only.
- **Effect oracles are absolute, not "non-zero".** Transparency/blend specs use
  effective alpha `sa=(coverage*fg_a+127)/255`; when `sa==0`, output is the
  unchanged background. Otherwise assert
  `dst_weight=bg_a*(255-sa)/255`, `out_a=sa+dst_weight`, and
  `out_rgb=(fg_rgb*sa+bg_rgb*dst_weight)/out_a`.
  Full coverage replaces the foreground only when `fg_a==255`. See
  `font_glyph_transparency_spec.spl`.
- **Config/env backend selection.** When one API selects its lane (SIMD CPU vs
  GPU) by environment (`SIMPLE_2D_BACKEND`), assert the override is honored when
  the backend initializes AND ignored (auto-probe, value changes) when it cannot —
  never just that some backend is returned. See
  `engine2d_env_backend_select_spec.spl`.
- **Config-variable shared tests (one body, N configs).** When the same API must
  hold across a config matrix (e.g. engine2d's 6 CPU lanes: x86_64/aarch64/riscv64
  × scalar/simd), do NOT copy the spec per config. Model each config as a plain
  data record (`class KernelConfig: arch/feature/simd/level`), list them in an
  `all_configs()` function, and write the shared invariant as ONE function taking
  the config and returning a fail-reason text (`""` = pass); the `it` block loops
  `for cfg in all_configs(): expect(body(cfg)).to_equal("")` so a failure names
  the offending lane. Config-SPECIFIC behavior (a branch only one lane takes, a
  strict evidence gate, an arch-only diagnostic) gets its own additional `it`
  blocks indexed off the same config list — never a separate spec file per arch.
  Host hardware fixes which lane runs natively; keep the shared body pure-Simple
  (scalar-reference parity, synthetic evidence records) so all lanes' branches
  are exercised on any host, and add a separate host-lane sanity `describe` for
  the one lane that genuinely executes. Reference implementation:
  `test/01_unit/lib/gpu/engine2d/simd_kernels_config_matrix_spec.spl`.
- **ExecTarget (std.compute) two-level + suggest/require.** The compute stdlib
  (`src/lib/nogc_async_mut/compute/`, guide
  `doc/07_guide/lib/compute/exec_target_compute_stdlib.md`) tags a device CLASS
  (`default/cpu/simd_cpu/gpu/fpga/simd`) and auto-resolves the BACKEND. Specs must
  prove BOTH enforcement modes: `suggest` falls back to the best available
  (`resolved=true`), `require` of an absent class/backend fails closed
  (`resolved=false` → caller `rt_exit 70`) — never a silent downgrade. Dispatch
  honesty is payload-gated like font offload: a device target with NO payload runs
  the CPU reference (`ran_on_cpu=true`, no masquerade); the value must equal the CPU
  oracle in both branches. Avoid generic `!=`/2-arg `==` on `[T]` in comparators
  (interp bug; use `less` + derive equality).
- **Per-backend kernel EMISSION (no GPU needed).** Verify only targets the
  emitter actually supports: CUDA `__global__ void`, OpenCL `__kernel void`,
  Metal `kernel void` + `[[thread_position_in_grid]]`, and WebGPU
  `@compute @workgroup_size`. Vulkan requires validated SPIR-V evidence, not a
  fabricated text marker. See `gpu_compute_algorithm_kernels_spec.spl`.
  When font composition accompanies a generated optimization module, require a
  separate font artifact/compile plan, a distinct `_font_atlas` path, and the
  versioned font entry in exported-symbol evidence. Never concatenate WGSL
  modules whose storage/uniform bindings overlap.

### GPU / drawing / event honest backend baseline (2026-07-06)

Before writing GPU-processing, 2D-drawing, or event specs, read the intensive
test plan `doc/03_plan/ui/testing/gpu_draw_event_intensive_tests.md` (+ `_tldr`)
and the coverage guide `doc/07_guide/testing/gpu_rendering_tests_gap_analysis.md`.
The plan is: **shared portable bodies (Linux CI) + system-specific device
checkpoints** across processing {vulkan, metal, cuda, hip} × drawing {metal,
vulkan, directx}, with `read_pixels()`→PPM as the absolute oracle. Honest state a
spec must not paper over:
- GPU compute (`std.compute`/ExecTarget) is a **payload-gated simulation** — it
  reports GPU provenance but runs a CPU reference; real device execution is proven
  only on Metal. Assert value == CPU oracle in BOTH branches + the provenance flag.
- **Vulkan** `line`/`circle_outline`/`rounded_rect` dispatch a validated EMPTY
  shader (zero pixels); **Metal** `clip` is a no-op; **cpu_simd** is an honest
  alias of `cpu` (no live SIMD). A drawing spec must catch these, not match a
  same-code-path tautology.
- The GPU job/event scheduler (`host_gpu_event_queue.spl`,
  `draw_ir_runtime_queue.spl`) is real (EMPTY→QUEUED→SUBMITTED→COMPLETED); the
  debug-log feature instruments it with `std.diag` (`dbg_event_hop`/`dbg_stage`/
  `dbg_provenance`, `SIMPLE_DIAG=events,stage`) — never re-introduce a fabricated
  `estimated_ms` speedup.
- HTML/CSS Draw-IR boxes now render borders/gradients/radius/shadow (not flat
  fill); `<img>` remains blocked (`engine2d_draw_ir_image_path_no_resolver_2026-07-06`).

### Backend isolation in UI specs (2026-07-06)

Specs for **app-level** UI behavior must drive a **facade**, never a backend or
`rt_*` extern directly — the spec exercises the same isolated path the app ships:

- 2D: `Engine2D.create_requested_backend(w,h,name)`; HTML→pixels:
  `web_render_backend(name,w,h).render_html_to_pixels(html)` (`name` =
  `pure_simple`|`chromium`); windows/sessions: `GuiRenderer` once it lands
  (P3 Gap A). Never construct `MetalBackend`/`SoftwareBackend`… or call
  `simple_web_engine2d_render_html_pixels`/`simple_web_layout_render_html_*`
  from a spec that stands in for app code.
- Parity/readback specs assert **provenance**, not just pixels — check the
  `ReadbackSource`/backend name the facade reports (e.g. metal vs software) so a
  silent software fallback (MEMORY 06-10) fails the spec instead of green-washing.
  Equality-to-CPU-oracle alone is a same-path tautology; see § "Equality is not
  correctness".
- Backend-engine or `rt_*` calls belong only in `src/lib/**/gpu/**` and the
  designated `io`/`ffi` facades. A spec that must touch those directly is a
  backend/library spec, not an app spec — place it accordingly.
- Full rules, allowlist, per-lane call patterns, and the source-contract gate:
  [`doc/07_guide/ui/rendering/backend_isolation_guide.md`](../../doc/07_guide/ui/rendering/backend_isolation_guide.md).

## Startup-Sensitive Specs

If a SPipe change touches `simple run`, direct file argv parsing,
`get_cli_args`, `std.cli`, `.shs` dispatch, mmap/read-ahead startup loading,
launch metadata, or startup dynlib policy, keep this executable integration
spec in the evidence set:

```text
test/02_integration/app/startup_argparse_mmap_perf_spec.spl
doc/06_spec/02_integration/app/startup_argparse_mmap_perf_spec.md
```

Do not move executable startup specs into `doc/06_spec`, and do not route
script startup through compile/JIT as a workaround for a failing fast path. Fix
the fast path or record a concrete bug.

For MCP/LSP/tool-server startup work, follow the startup-reduction ladder in
`doc/07_guide/app/mcp/startup_performance.md` (tldr alongside): measure direct
vs through-the-wrapper first (a ~2× gap means the wrapper duplicates work,
e.g. a probe handshake), then remove work in order — no double start, exec
compiled artifacts, lazy tool registry, SHB interface-only loading, thin
host-wrapper imports — before moving work (background compile, keep-warm).
Startup gates bound startup only; MCP stdio reads must never gain timeouts.
For Stage 4 full-CLI acceptance, run the bounded
`scripts/check/check-bootstrap-essential-tools-smoke.shs` once after candidate
admission and before later bootstrap/deploy work. Point it at the exact fresh
CLI, disable stub fallback, and require calibrated test-runner, lint, and
duplicate-check outcomes plus the aggregate pass marker. Raw source, a deployed
wrapper, Rust seed, or stale binary is not evidence. This sanity does not
replace release `--whole` or repository-wide policy checks, and it must not be
copied into compiler Stages 2 or 3.

An explicitly admitted Stage 2 or Stage 3 Simple binary may run focused
pure-Simple compiler/interpreter/loader work under
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`. Record
path/hash/stage/provenance/commands, isolate output/cache, fail closed on
unsupported commands, and label evidence by stage. It does not substitute for
deployed Stage 4, general `run`/`test`/SPipe/docgen, release, convergence, or
cross-host evidence; never silently fall back to the Rust seed.
If a direct lexer probe and parser-facing token stream disagree, capture both
streams plus continuation state in one compiled probe. After three distinct
fix/probe cycles, update the tracked bug and lane state and stop; do not rewrite
valid source merely to bypass the parser defect.
Authenticated interpreter `--assert-ran` requires canonical `simple-bdd-v1`
evidence; stdout summaries or colored pass markers are never execution proof.
During repair of a crashing stale pure-Simple runner, the Rust bootstrap may
run test evidence only through explicit `SIMPLE_TEST_RUNNER_RUST=1`, the
canonical resource cap, `timeout -k`, and redirected output. This is temporary
repair evidence, never a production fallback or release PASS; remove it once
the rebuilt pure runner passes the same fixture.
For bootstrap MCP acceptance, run the shared bounded checker once after both
Stage 5 outputs exist and before deploy. Point it at the exact fresh MCP/LSP
paths, disable fallback, send initialize/initialized/tools-list, and require
successful semantic `simple_status` and `lsp_symbols` results. Missing or stale
artifacts, crashes, timeouts, malformed/error responses, and nonzero exits fail
closed. Do not copy this gate into compiler Stages 2 through 4; `--no-mcp`
makes no MCP health claim. See
`doc/07_guide/tooling/mcp_handshake_regression.md`.

### dynSMF Background Compile Startup

If a task mentions compiling SMF while the interpreter reads/runs scripts,
precompiled dynSMF artifacts, GUI-library SMF loading, or `build/dynsmf/*.smf`,
start from the general dynSMF lane:

- implementation: `src/os/smf/dynsmf_session.spl`
- startup adapter: `src/app/startup/dynsmf_autoload.spl`
- canonical wrapper: `scripts/check/check-low-dependency-dynsmf-build-plans.shs`
- unit spec: `test/01_unit/os/smf/dynsmf_session_spec.spl`
- startup integration spec: `test/02_integration/app/simple/dynsmf_autoload_policy_spec.spl`
- guide: `doc/07_guide/lib/api/dynlib_api.md`

Do not treat this as a GUI-only feature. GUI renderer artifacts are consumers of
the same manifest/build-plan/background-compile evidence contract used by
non-GUI entries such as `file_io` and `net_io`. Startup may record
`compile_background` queued evidence while continuing interpreter execution, but
checked autoload must remain fail-closed until a valid `SMF\0` artifact exists.

## Equality is not correctness (false-green guard)

A parity/equality assertion (`expect(a).to_equal(b)`, "backend A matches backend
B", "output == reference") passes whenever both sides are equal — **including
when both are empty, both are wrong in the same way, or both come from the same
code path.** Equality alone never proves the values are *right*.

When the two sides share the code you just changed, or one side can silently fall
back to mirroring the other, pair the equality check with an **absolute oracle**:

- a known fixed point with a known value (filled shape center == draw color; a
  far/background pixel == background; a counter == an independently computed total);
- proof the producer actually ran (e.g. a GPU `gpu_frame_complete`/hit-counter
  flag, not just "no error"), so a no-op fallback can't pass as success;
- two *independently produced* artifacts, never one value compared to itself.

This area of the codebase has a documented false-green history (software-vs-itself
"GPU parity", scalar paths reporting `has_neon` without running NEON, all-black
buffers matching all-black, and **hard-coded captured-browser pixel tables pasted
over the renderer output** — memorizing the reference instead of rendering it,
which silently goes stale and is machine/version-specific). See
`doc/07_guide/ui/engine2d_cpu_metal_bit_parity.md` ("MATCH ≠ correct"). When a
real renderer genuinely cannot bit-match a reference (e.g. software text AA vs a
browser font rasterizer), do **not** memorize pixels — render honestly and mark
the case known-divergent (the web-layout manifest's `policy=track-text-divergence`
classifies such cases as *tracked*, not *exact* or *fail*). When the
test runner can't execute the `it` blocks (e.g. it segfaults importing a heavy
module graph), run the same assertions through a `bin/simple run …` harness and
keep the absolute oracle in it — don't downgrade to "files load".

## Source-text assertions are not evidence (grep-a-spec anti-pattern)

A spec that `read_text("src/…/foo.spl")` and asserts the file *contains* a
symbol name proves only that a string exists. It passes while the function
returns `[]`, is never called, or is dead code. On 2026-07-29 the IDE
extension suite's largest "system test" was 159 such assertions — duplicated
verbatim in two files, 318 total — and every one of them was green while the
manifest loader discarded themes/keybindings, the debug-adapter parser
returned a literal `[]`, commands had no handlers, and a flagship command
(`md.toggleBold`) was declared with **no implementation anywhere in the repo**.
The suite would also have broken on any refactor with zero behavior change.

Rules:
- Source-structure claims belong in architecture lint / API-surface lint /
  generated-code checks — never in a system spec, never as end-to-end evidence.
- A system spec must *run* the thing: construct the host, dispatch the command,
  assert on the resulting state or artifact.
- When you delete such a spec, replace it in the same change with the behavior
  spec it was pretending to be (here: discover → lazy activate → real handler
  runs → deactivate disposes everything).

**Grepping a BINARY for a symbol is the same anti-pattern, and it fails
closed.** A capability gate must exercise the capability. The macOS WM Metal
harness decided whether a driver had GUI support by grepping the executable for
the extern name `rt_winit_window_set_fullscreen`; release LLVM lowers that
dispatch's string match into immediate-operand compares, so the literal is
absent from rodata in a perfectly good gui build → false
`gui-driver-missing-or-stale`, and the harness refused to run at all. The fix
was a 4-line probe spec that CALLS the extern: a capable driver validates the
argument types, an incapable one reports `unknown extern function`.

## Shared working tree: blob-first landing (2026-08-07)

On this repo's shared working tree, a concurrent session's checkout/reconcile
can silently WIPE an in-progress file — no `git status` trace, not even
"deleted". Mitigate immediately after writing anything you intend to land:

1. `git hash-object -w <file>` right after writing it; record the blob SHA.
2. Build the landing commit from blob SHAs, never a working-tree re-read:
   `git update-index --add --cacheinfo <mode>,<sha>,<path>` into a scratch
   index, then `write-tree` / `commit-tree`.
3. If a file vanishes from the tree, restore it with
   `git cat-file -p <sha> > <path>` using the SHA you recorded in step 1.

The three push guards (`check-no-conflict-tree-push.shs`,
`check-no-conflict-markers-push.shs`, `check-tree-size-push.shs`) default to a
jj/HEAD-relative range that is WRONG for a plumbing-built commit — always
invoke them with an explicit `BASE..NEWCOMMIT` range, or they silently check
the wrong diff and pass vacuously.

## Reading the verdict — how a spec run lies to you (2026-08-05)

Everything below cost a lane real hours on 2026-08-04/05, and every item is
reproducible. **Getting the verdict wrong is the single most common way work in
this repo produces a confidently wrong answer**, so read this section before you
grep a log, and before you believe a number you did not personally anchor.

### The two summary grammars are DIFFERENT — grep the right one

| command | line it prints | emitter |
|---|---|---|
| `bin/simple test <spec>` | `Results: N total, M passed, K failed` | `src/app/test_runner_new/test_runner_single.spl:225` |
| `bin/simple run <spec>` | `N examples, M failures` | `src/compiler_rust/driver/src/cli/test_output.rs:164` |

A lane grepped `Results:` against `run` output, got nothing, read that as "no
tests", and had to retract a landed claim. Match `example` and `failure` as
**substrings**, not exact words: the runner emits the singular `1 failure`
(`test_output.rs:251`), so a `failures` pattern silently drops one-failure
blocks — the mirror of the `examples\?` trap already in `.claude/rules/testing.md`.

### A `Results:` FAIL can be harness plumbing, not the spec (2026-08-06)

Two confirmed, unrelated ways `bin/simple test` reports a spec FAILED with
**zero real assertion failures**, both in `src/app/test_runner_new/` (pure
`.spl`, fixed same day):

- **Session-daemon cache masked failures.** `--no-cache` never actually
  bypassed the daemon's stale-result cache — only `--clean` did — and a
  cached failure copied NO diagnostic text into the display, so a stale red
  result could show with nothing explaining why. Fixed in
  `test_runner_main.spl` (`20348690152`).
- **`fn main` name collision.** The lint CLI's own entry point
  (`src/compiler/90.tools/lint/_LintMain/entry_and_fixes.spl`) used to
  wildcard-re-export a bare `fn main`, colliding with the synthesized
  `fn main` every interpreter-mode spec gets. On collision the WRONG `main`
  ran (no args), hit its own usage guard, printed `Usage: simple_lint
  <file.spl> [options]`, and the runner miscounted that trailing text as an
  extra failed example — flipping an all-green spec (`4 examples, 0
  failures`) to `FAIL`. Renamed to `fn lint_main` + explicit non-wildcard
  re-export list (`1517fbe7b51`).

**Lesson:** a `FAIL` with an example count that doesn't match any visible `✗`
assertion, or with unrelated CLI usage/help text interleaved in the log, is a
harness-plumbing signature — re-run with `--no-session-daemon` and read the
full log for stray `Usage:`/tool-help text before trusting the fail as a real
regression in the spec's own code.

### Never `tail -1` a spec log

The `N examples, M failures` line is printed **once per top-level `describe`**,
and the file-level failure line goes to **stderr**, so stdout's last line can be
a green count from the last group while the file failed. Measured on the
nine-example `trait_scanner_spec.spl`: stdout ended `3 examples, 0 failures` —
the size of its last `describe`. That is exactly the "9 examples became 3" report.

**Use the authoritative per-FILE line instead**, landed in `5b57a79f8ba`
("fail the run when a spec silently drops examples",
`src/compiler_rust/driver/src/cli/basic.rs:144-176`):

```text
SPEC FILE VERDICT: <path> declared>=9 executed=9 passed=9 failed=0 dropped=0
```

One line per file, always, on stdout, last. Notes that matter when you parse it:

- It deliberately does **not** contain `examples, ` or `failures` — because
  `test_runner_single.spl:305` SUMS every per-describe line it sees, and a
  file-level line in that shape would double every count in the repo.
- `declared` is a strict lower bound (`unconditional_example_floor`): examples
  generated conditionally (`if cfg:`, `for x in xs:`), by `it_behaves_like`, or
  marked skip/pending contribute **zero**. So `declared>=` can legitimately be
  far below `executed`; only `executed < declared` is a drop, and that is
  arithmetically impossible without one. It cannot cry wolf.
- A file with `declared == 0 && executed == 0` prints nothing — absence of the
  line means "not a spec file", not "clean".

### Verdict lines are ANSI-colour-wrapped — strip before you anchor

`test_output.rs:164` emits `"\x1b[32m{} examples, 0 failures\x1b[0m ({}ms)"`.
Consequences, both observed:

- `^[0-9]+ examples` anchored at line start matches **nothing** — one lane read
  all 62 specs in its scope as "no verdict emitted".
- A pattern that scoops digits out of the escape sequence reads `[32m` as
  digits and inflates counts by roughly 10×.

Strip ANSI first (`app.test_runner.nogc_async_mut.test_runner_files.strip_ansi` is the in-tree
implementation, `test_runner_files.spl`), *then* anchor.

### Compare example COUNTS, not just failure counts

A module-load failure drops whole `describe` blocks and still exits 0. Zero
failures out of three examples where nine were declared is a red run wearing
green. Any before/after comparison must diff `executed`, not just `failed`.

### Which assertions actually assert

- **A bare `assert` is INERT.** `assert 1 == 2` has been observed reporting
  `7 passed`. Never gate on one.
- **`check()` IS a real assertion** (`check(condition: bool)`,
  `src/compiler_rust/driver/src/cli/test_runner/execution.rs:989`; `check_msg`
  at `:992`). This cuts both ways: a vacuity scan that looks only for `expect(`
  will mark a `check()`-based spec as assertion-free, **and** a spec full of
  `check(true)` is vacuous while passing that same scan. Score what the
  assertion's argument can vary over, not which function is called.
- **A failing `expect` does not abort the example body**, and only the **LAST**
  failure per example is printed. An example with four broken assertions reports
  one. Do not infer the number of defects from the number of printed failures.

### Exit status is a FAIL-OPEN oracle

- **An unresolved `use` is only a WARN — exit 0.** One spec in this repo was
  entirely dead for this reason, 12/12 examples failing at call time, while the
  run exited 0. Any "did my delete/rename break anything?" check built on exit
  status will pass on a spec that no longer loads its subject.
- **Exit 255 or 143 with no output is a timeout/kill, not a result.** 143 is the
  ~60s CPU guard (SIGTERM); 255 + `Process timed out` is the 600s daemon request
  cap. Directory-mode `simple test` killed at 60s emits only the runner's own
  warnings — which reads *exactly* like a clean corpus. See the two-limits table
  in [layer_expert/test_runner](../../doc/00_llm_process/layer_expert/test_runner/skill.md).
- Score the **verdict line**. Exit status is corroboration, never the primary.

### Coverage runs need three flags or they execute nothing

```bash
SIMPLE_COVERAGE=1 bin/simple test <path> --no-cache --no-cover-check --timeout 1800
```

- Without **both** `--no-cache` and `--no-cover-check`
  (`src/app/test_runner/nogc_sync_mut/test_runner_args.spl:458`), a run emits
  ~900 lines of lint, exits 0, and executes **zero** tests. Cached results plus
  the coverage precondition check between them satisfy the run without running it.
- Without `--timeout 1800`, the default budget expires and the timeout surfaces
  as a spurious "1 failed" — a fabricated defect, not a real one. (Note the
  daemon clamps `--timeout` at 600s; above that, run detached and read the log.)

### Waiter anti-patterns that fabricate results

- **Never `pgrep -f <pattern>`** as a completion waiter — the pattern matches
  the waiter's own command line, so it "finds" the job forever, or reports it
  done. This produced phantom results twice.
- **Never `kill -0` on a `setsid` launch** — the pid you hold is the launcher's,
  not the detached child's.
- **Never a long-lived poll loop inside one harness-managed call.** Launch
  detached, write to a log, return, and read the log on a later call.

### Corpus shape: what discovery does and does not walk

- **`test/unit/` is a frozen legacy mirror** of the maintained `test/01_unit/`.
  Excluded from **directory** discovery in `acea4ec4c1c`; still runnable by
  explicit path (same policy as `/fuzz/`, `/chaos/`, `/deploy/`, `/security/`).
  Rationale and measurements are in the source comment,
  `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl:25-45`: 874 shared
  pairs differ, sampling found ~33% with different example counts, and cases
  exist that are GREEN under `01_unit` and RED under `unit`. Never census both.
- **Discovery has a fast path and a slow path.** `discover_test_files` defaults
  to `discover_test_files_fast` (filters the warm manifest in memory) and never
  reaches `discover_test_files_slow` (the walk). **Patching one is inert** on
  every warm-manifest run. Any discovery filter must be applied in both.
- **`test/` contains 14 symlinks pointing into `src/`** — measured at
  `c605154975e` with `git ls-tree -r <sha> test/ | grep '^120000'`. A
  follow-links walk made 27% of one census's "test files" `src/` aliases. Walk
  **without** `-L` and dedupe by realpath.
  - Refinement worth knowing: **3 of the 14 are dangling**
    (`test/03_system/feature/lib/{app,compiler,lib}` → `../../../src/...`
    resolves to the non-existent `test/src/...`). A filter written as
    `[ -d "$(readlink -f $l)" ]` counts only **11** and silently drops them.
    Count the mode-`120000` blobs, not the resolvable directories.

### Don't destroy the evidence you're measuring

- **Verify a backup is non-empty before restoring from it.** `git show
  HEAD:<path> > <path>` can fail silently and leave a zero-byte file; a 673-line
  source was truncated by trusting exactly that. Check the line count of the
  backup *before* it becomes the restore source. `git checkout -- <path>` has
  also silently failed for a lane here.
- **`git fetch` without `GIT_SSH_COMMAND` silently fails auth on this host**,
  and a missing object then reads *exactly* like a wiped tree. Run
  `git cat-file -t <sha>` before concluding anything is gone. (Thirteen false
  "GONE" verdicts came from this.)
- **The deployed `bin/simple` is often a stale bootstrap seed.** Establish
  capability by **positive probe** — call the thing and read the diagnostic —
  never by binary size, `--version` banner, or grepping the executable for a
  symbol. Both size and banner have lied; the grep-the-binary variant fails
  *closed* (release LLVM folds the string away) and is covered above under
  "Source-text assertions are not evidence".

### Sabotage discipline

A sabotage arm that does not bite proves nothing about the code — it proves the
arm missed. When that happens:

1. **Say so in the commit message.** A silently-dropped non-biting arm is how a
   vacuous gate gets recorded as a passing one. Three lanes disclosed non-biting
   arms on 2026-08-04 and each was right to.
2. **Escalate to a broader arm** rather than concluding. Sabotage *all 33*
   increments, not 3. Sabotage *all 227* constants, not the one marker you
   picked. A narrow arm's silence is a statement about your sample.
3. Sabotage the **implementation**, not the shim in front of it, and not the
   spec's own input. Swapping a spec's fixture input and watching it fail only
   proves input-sensitivity — it does not prove the spec would catch a
   regression in the mechanism under test.
4. **Report all three numbers** — pre-sabotage green, sabotaged red, and
   reverted-green — not just the final green. When two concurrent fixes might
   both explain a closed case, disable one fix alone and confirm the case
   re-breaks; a green suite with both fixes present cannot tell you which one
   is load-bearing.

### Census discipline

Raw census false-positive rates measured on this repo, before validation:

| census | raw FP rate | what it was really counting |
|---|---|---|
| arity mismatch | 83.9% | overloads and bare-name collisions |
| constant scan | 74% | deliberate `FAILMARK` sentinels |
| dead code | 46.2% | re-exports and dynamically-dispatched entries |
| tautology | 31.5% | intentionally-constant fixtures |

**Bare-name collisions are the recurring culprit** — `ugrep` is the default
`grep` here, so pin `/usr/bin/grep`, anchor on a qualified name, and exclude
generic identifiers. **Validate every census against known ground truth before
believing any of its other output.** A census that cannot reproduce a fact you
already know is not evidence about the facts you don't.

Two judgement rules that go with it:

- **When every call site disagrees with a declaration in the same way, that is
  evidence against the declaration** — but only when the declaration
  *independently* shows stub signs. Two counterexamples in this repo had
  unanimous call sites and a correct declaration. Ask which side is
  **internally consistent**, not which side is more numerous.
- **Size never indicts a module on its own.** A file at 38% of its historical
  line count was a legitimate split; a 294-byte file was a deliberate facade
  over a 123 KB core. Size opens an investigation; it never closes one.

## Host-dependent specs read the host config (2026-10-09)

A spec or scenario that depends on host facts (worker count, cpu family / ISA
features, os, LLVM root, gpu) reads them from the layered host config, never
from a hardcoded value: `SIMPLE_HOST_<KEY>` env > `~/.config/simple/host.sdn`
> `config/host/<hostname>.sdn` > `config/host/host_config.sdn` (tracked, values
commented). Pure resolver: `std.common.config_core.host_config` (pass document
texts + env snapshot, so fixtures stay hermetic); shell: `sh
scripts/setup/host-env.shs --get <key>`. Gate an ISA-specific scenario on
`host_config_cpu_features(...)` and record the skip reason when the extension
is absent. Precedence spec: `test/01_unit/lib/common/config_core/host_config_spec.spl`.
Guide: `doc/07_guide/infra/toolchain/host_config.md`.
Cache settings live there too (`cache_root`, `cache_scope`, `frontend_cache`,
`hir_cache`, `native_build_cache_dir`, `cache_max_bytes`, `cache_max_gb`) as
defaults for the existing `SIMPLE_*CACHE*` vars; a spec that needs a specific
cache state sets the consumer var explicitly (it always wins) and never relies
on the host's user file. Use `host_config_cache_env(entries, env)` to test the
mapping hermetically.
Bootstrap tuning knobs live there too (2026-11-22): `mem_reserve_free_mib`,
`stage3_tree_rss_cap_kib`, `stage3_threads`, `stage3_file_workers`
default `SIMPLE_BUILD_MEMORY_RESERVE_BYTES`,
`SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB`, `SIMPLE_NATIVE_BUILD_THREADS`,
`SIMPLE_FILE_WORKERS` (env wins). Put host values in
`config/host/<hostname>.sdn` via `sh scripts/setup/update-host-config.shs
[--dry-run] [--set KEY=VALUE]`, not launcher env; table in
`doc/07_guide/tooling/bootstrap_options.md` § Host settings.

## Running specs on a loaded box (harness truths, 2026-07-29)

Under parallel sessions these look like test failures but are not:
- **The 60s CPU-spin kill daemon** (`scripts/resource/kill_simple_monitor.shs`)
  SIGKILLs a cold-recompile run before it reaches `Results:`. Prefix runs with
  `SIMPLE_TIMEOUT_SECONDS=900`.
- **Concurrent `bin/simple test` launches self-inflict** `ERROR: test daemon
  timed out` / `request expired before execution`. Run **one spec at a time**;
  a "batch of 4 in parallel" turns four healthy specs into four unverifiable
  ones (F1 lane lost its whole re-verify queue this way).
- Capture to a file and read the tail — piping eats the authoritative
  `Results:` line and replaces the exit code (see `.claude/rules/testing.md` F3).
- `@step "text"` as a decorator does **not** parse (`expected Fn, found
  FString`) despite appearing in older template text; the in-tree convention is
  a plain `# @step: text` comment.
- SDN literals containing `{}` inside double-quoted spec strings trigger string
  interpolation ("variable x not found") — use raw `'...'` strings.
- **Long gates are not hermetic.** Concurrent sessions edit this working copy;
  the SimpleOS WM gate hashes its sources before and after the build window and
  fails `wm-simple-web-build-source-changed` when a peer touches `src/os/**`
  mid-build. Re-run it — do not chase a phantom regression.

If a spec genuinely cannot reach `Results:` after retries, say so with the
attempt count and land it **flagged as probe-validated, not green** — never
report an unverified spec as passing.

**Triage into four verdicts, not two.** `passed` / `failed` /
**`environment-blocked`** (a prerequisite is absent from this host — GLFW is not
installed here, so `wm_full_stack_demo`'s lane cannot run at all, and reporting
that as a test failure would be wrong) / **`could-not-complete-in-time`**
(interpreter runs here carry ~10s session setup per `bin/simple test`
invocation, and some specs exceed 240s). Only `failed` is a claim about the code
under test.

## Spec-source landmines (the spec fails, the code is fine)

Some spec failures come from how the **spec source itself** is lexed, not from the
code under test. Recognize these before you "fix" working product code — the
2026-07-20 devhub sweep lost a full wave to one of them (a JSON parser was filed
as broken; the parser was correct and the *test fixture* was being truncated
by the lexer).

- **`}}` collapses to `}` inside a string literal.** Any nested-JSON fixture
  written as one escaped literal (`"{\"a\":{\"b\":1}}"`) silently arrives at the
  parser truncated, so the assertion fails for a reason that has nothing to do
  with the parser. Build nested fixtures by **concatenation or a small builder
  fn** (`"{\"a\":" + inner + "}"`), never as a single literal. Bug:
  `doc/08_tracking/bug/string_literal_double_brace_collapse_2026-06-16.md`.
- **`{name}` in a plain string is parsed as interpolation.** A fixture containing
  literal braces (a UUID like `{u1}`, a help string like `{a|b}`) resolves `name`
  as a variable and dies with "variable not found" — or crashes outright for the
  alternation form. Use a helper that concatenates the braces
  (`fn brace(s) -> "{" + s + "}"`), or `<a|b>` in help text. Bug:
  `doc/08_tracking/bug/interp_brace_literal_collides_with_string_interpolation_2026-07-03.md`.
- **`match` on a bare identifier naming a `val` constant is an irrefutable
  capture** — it always takes the first arm, so a spec that exercises every
  branch passes only the first one. Compare with `==` in an `if/elif` chain
  instead. Bug: `doc/08_tracking/bug/match_bare_ident_const_irrefutable_2026-07-20.md`.
- **`.split(sep, N)` ignores `N`** on the live seed (splits on every occurrence).
  A fixture parsing `key: https://host/path` this way keeps only `https`. Find
  the first separator explicitly. Bug: `text-split-limit-ignored` in
  `doc/08_tracking/bug/db/text-split-limit-ignored.sdn` (legacy row in frozen `bug_db.sdn`).

Rule of thumb: when an assertion fails on a value that *looks* mangled rather
than merely wrong (truncated at a brace, a URL cut at a colon, an empty string
where text was expected), suspect the literal before the logic — print the
fixture and compare it to what you wrote.

- **"Passes in `fn main`, fails only under an `it`" usually means
  JIT-vs-INTERPRETER, not spec-runner semantics.** Plain `bin/simple run`
  JIT-compiles; spec files fail JIT and fall back to the interpreter, so an
  interp-only bug *looks* sspec-specific. Before blaming the runner (or
  restructuring the spec), retest the plain-main repro with
  `SIMPLE_EXECUTION_MODE=interpreter bin/simple run ...` — if it now fails,
  the bug is in the interpreter, and the fix belongs there. Two same-day
  cases (2026-07-21), both misdiagnosed as spec-runner bugs at first:
  `doc/08_tracking/bug/interp_empty_event_array_result_match_erasure_2026-07-21.md`
  (extern shim contract drift) and
  `doc/08_tracking/bug/interp_var_reassign_const_after_me_method_in_spec_2026-07-21.md`
  (unframed static-method const poisoning; `SIMPLE_CONST_TRACE=<name>` traces it).
- **Runnable probe mirror for run-path coverage.** `simple test` (SSpec) and
  `run` use different evaluators, so a green spec does not prove the run/JIT
  path. For behavior worth gating on both, pair the spec with a runnable
  `probe_*.spl` beside it that prints per-stage `PASS`/`FAIL` lines and a
  final verdict line (pattern: `test/.../probe_interaction_core.spl`,
  `test/02_integration/ui/probe_event_loop_smoke.spl`).

## Silent defaults (`??` on a non-Optional) — the evidence is empty, the reason lies

`expr ?? default` fires **only on `nil`**. Applied to a non-Optional it is dead
code: the default is unreachable and the expression silently yields the empty/zero
value. Nothing warns.

The trap in this codebase is `env_get`, which exists with **two return types**:

| definition | returns | `?? default` |
|---|---|---|
| `src/lib/nogc_sync_mut/io_runtime.spl:174` (`std.io_runtime`) | `text` | **DEAD** |
| `src/lib/nogc_sync_mut/env/variables.spl:11` | `text` | **DEAD** |
| `src/lib/nogc_sync_mut/src/config.spl:764` | `text?` | works |

So `env_get("SOME_PATH") ?? path_join(root, "f.ppm")` yields `""` when the
variable is unset — and whether your code is correct depends on which import is
in scope. ~680 occurrences of the pattern in-tree; **occurrences, not bugs** —
check each against its own import before touching it.

**How it wastes a session.** An empty path produced `status=fail
reason=ppm-write-failed` in a showcase evidence lane. Permissions, directory
existence, 1.6 MB payload size, filename collision and `path_join` were all
tested and all fine — because the failing *value* was never printed. Two added
prints found it immediately.

**Rules for evidence lanes:**
- A failure branch must print the **value it failed on**, not just a reason slug.
  `reason=ppm-write-failed` with no path is unactionable; `failed_ppm_path=` +
  `failed_ppm_bytes=` is a diagnosis.
- **Never discard a status return.** `dir_create_all(x)` with the result ignored
  turns a directory-layer failure into a mystery write failure two phases later.
  One reason slug covering two distinct causes is what stalls root-causing.
- A reason slug is a **hypothesis**, not a finding. Confirm the named cause is
  the real one before acting on it (here it was not).
- `grep 'Results:'` / assert on artifact existence — never conclude from a
  `tail`, and never from a pipeline's exit code (`cmd | tail` reported `EXIT=0`
  while the build SIGSEGV'd).

Detail: `doc/08_tracking/bug/env_get_nil_coalesce_dead_fallback_2026-07-25.md`.
Glossary: *Dead Nil-Coalesce Fallback*, *Same-Name Divergence*.

## Watchdogs and isolation wrappers can eat your evidence

Before concluding "the lane produced nothing", rule out the harness itself. Three
independent kills sat in front of one host-WM showcase cell, each hiding the next:

1. **`examples/**` isolation buffers child output** and prints it only after
   `child.wait()` — a timeout kill discards everything, including `main()`'s
   first line. Symptom: **zero output AND exit 0**, which reads as success to any
   check that inspects only the return code.
2. **A 10s in-process watchdog** (`SIMPLE_TIMEOUT_SECONDS` default) against a
   capture lane whose bridge+frame waits budget ~8 minutes. It also *misreports*
   its own limit: the watchdog prints `(10s)` while the surfaced error says
   `exceeded 0 second limit`.
3. Only then the real defect (the silent default above).

Setting `SIMPLE_TIMEOUT_SECONDS=<n>` raises the watchdog **and** disables the
isolation re-exec (`examples_safety.rs:38,42` key off that one variable).

Corollary: "no verdict" is never self-explanatory — read the cause out of the log
every time. Detail:
`doc/08_tracking/bug/examples_isolation_buffers_output_lost_on_timeout_2026-07-25.md`.

## Fixtures that lie (mock stdlib on a real-IO path)

`std.nogc_sync_mut.file_system.file_ops` is a **mock**: `file_read_text` returns
`"mock file content: <path>"`, `file_exists` answers without touching disk. A
spec written against it is green while the product silently uploads placeholder
text (found twice: `wiki-confluence-mock-file-io`, and `storage cp` uploading the
mock string instead of file bytes). For any path that must touch the real
filesystem, use `std.io_runtime` (`file_read`, `file_size`, `file_exists`,
`dir_walk`, …) or the `rt_file_*` externs, and assert on **content round-trip**,
not just "the call returned ok". Grep a spec's imports for `file_ops` before
trusting it as evidence of real IO.

## Prevention mocks — `prevent`/`prevent_at_most`/`prevent_file` DSL (landed 2026-08-07)

A full pure-Simple mock library exists at `src/lib/nogc_sync_mut/src/testing/`
(facade: `mocking_core.spl`): `MockFunction` with call recording
(`mock/builder.spl`), `verify_called(mockfn, times)` / `verify_called_with` /
`Matcher` / `CallAnalyzer` (`mock/verification.spl`), and `Spy`
(`mock/spy.spl`). `mock/prevention.spl` adds `ForbiddenCallGuard` +
`check_guards(guards)`, and `src/lib/nogc_sync_mut/spec.spl` wraps those as
first-class spec DSL: `prevent(mockfn, reason)`, `prevent_at_most(mockfn, n,
reason)`, `prevent_file(mockfn, reason)` — one line instead of the manual
`verify_called(m, 0)` + `expect` idiom (that manual form still works and is
covered as a "bridges old idiom" example in
`test/01_unit/lib/std/testing/prevention_mock_spec.spl`).

**Import explicitly, fully-qualified — the wildcard alias does not resolve
these**: `use std.nogc_sync_mut.spec.{prevent, prevent_at_most, prevent_file}`.
`use std.spec.*` (the form the rest of the suite relies on) does not
reliably expose every `pub fn` in `spec.spl`, including long-standing ones —
this is a pre-existing wildcard-import gap, not specific to this DSL. Details:
`doc/08_tracking/bug/prevention_mock_deferred_arming_impossible_2026-08-07.md`
(Defect 3).

**Ordering contract — call AFTER the code under test has run, not at the top
of the `it` body.** The original plan called for "arm early, auto-check at
end of `_execute_it`"; that design turned out to be impossible under this
interpreter (a `MockFunction` stored in an array/class-field/closure is
copied by value, so a guard armed before the forbidden call always reports
zero calls — a fail-open DSL). All three functions instead check IMMEDIATELY
against the mock's current state at the call site, the same mechanism as a
failed `expect`. `prevent_file` is consequently a documented alias for
`prevent`, not true auto-checked file scope — call it explicitly in every
example (or from `before_each`/`after_each`) to approximate file-wide
coverage. Full writeup:
`doc/08_tracking/bug/prevention_mock_deferred_arming_impossible_2026-08-07.md`.
Guide: `doc/07_guide/infra/testing/prevention_mocks.md`. Adoption examples:
`test/01_unit/compiler/di/di_lock_spec.spl`,
`test/01_unit/app/devhub/adapter_bitbucket_spec.spl`.

Two limits to know before trusting a prevention mock as evidence:

- **No interception.** A mock only sees calls routed through it by
  composition/DI. It cannot observe a direct `rt_file_write_text` or real
  socket call — inject the mock at the seam, or use env-level probes
  (`engine_probe.spl`) for engine-identity prevention.
- **Mock-ban policy is separate.** `MockPolicy` / `MockMode`
  (All/HalOnly/Disabled/Custom) bans mock *creation* in system tests — see
  `doc/07_guide/infra/security/mock_policy_system_test_ban.md`. That prevents
  mocks; it does not provide fail-on-forbidden-call.

Directory-wide scope is still NOT specifiable today (runner has only the
repo-level `config/simple.test.sdn`; no per-dir fixture hook) — same root
cause as the file-scope limitation above (module-level spec state does not
persist across `it` examples). See
`doc/08_tracking/bug/sspec_no_dir_wide_prevention_scope_2026-08-07.md`.

## Hardware-model probes (riscv / link_mux) — runner + mode rules

Hardware `.spl` probes (`test/01_unit/lib/hardware/**`) are plain `run` probes
gated by `scripts/check/check-riscv-hardware-gates.shs`, not SSpec — but the
same false-green rules apply (conditional PASS markers only; final line
`<NAME> PROBE: ALL PASS`).

- **Execution mode is part of the spec.** The rv64 core/SoC/FPU models are
  INTERPRETER-only (seed JIT mis-executes them); such probes go in the gate's
  `INTERP_PROBES` list. Pure codec/mux probes (frame/mux/jtag_route) must pass
  BOTH interpreter and jit. "Passes in main, fails under it" ⇒ retest with
  `SIMPLE_EXECUTION_MODE=interpreter` before debugging the model.
- **Runner landmines** (2026-07-24, see `doc/08_tracking/bug/`
  `native_cli_run_std_hardware_brace_import_unresolved_2026-07-24.md`): the
  deployed CLI's in-process `run` fails to resolve `std.hardware.*`
  brace-imports. Delegate to the seed:
  `SIMPLE_BOOTSTRAP_DRIVER=$PWD/src/compiler_rust/target/bootstrap/simple
  bin/simple run <probe>` — or copy the CLI to a scratch name (`wjob`) with a
  `simple_seed` sibling (also dodges earlyoom, which kills processes named
  `simple`).
- **Tree landmine — stale `.smf` stubs** (2026-07-24, bug doc
  `smf_stub_shadowing_unresolved_describe_2026-07-24.md`): thousands of
  untracked 179-byte `*.smf` stubs under `src/`+`test/` shadow the real
  `.spl` modules — `std.spec` resolves to an empty stub and EVERY spec fails
  `unresolved name: describe` on every binary, mimicking a deploy clobber.
  Check `find src test -name '*.smf' | wc -l` FIRST; quarantine any hits
  (never git-tracked). Also confirm the frontend has its `simple_seed`
  sibling. Full triage: `doc/07_guide/infra/testing.md` § Troubleshooting.
- **Summary-less FAIL ⇒ verify via `run`.** `simple test` false-fails 10–99
  example specs with "no parseable pass/fail summary" (seed-JIT
  Option<i64>=3 landmine); `simple run <spec>` printing `N examples, 0
  failures` is the authoritative verdict.
- **Debug over the shared link:** the link_mux JTAG channel (remote_bitbang →
  TAP → DTM/DMI → debug module → rv64 hart) is the in-model debugger — halt,
  read/write GPRs and dpc, resume — proven by
  `test/01_unit/lib/hardware/link_mux/jtag_debug_probe.spl`. Prefer extending
  that probe over ad-hoc print-debugging of core state. FULL how-to (muxed
  serial JTAG + BSCANE2 board path, soak-over-JTAG evidence, troubleshooting
  table): `doc/07_guide/hardware/fpga/simple_riscv_jtag_debugging.md`.
- **Docgen authoring gotchas** (2026-07-24, learned writing
  `jtag_debug_scenario_spec.spl`): the template's bare `@step "text"`
  annotation is NOT valid outside a comment — use plain `step("...")` calls;
  docgen auto-narrates any bare non-`val`/non-`expect` statement into a
  literal bullet, so keep scenarios `val`-chained and name bit-extraction
  expressions (trailing inline comments corrupt the "Expected:" extraction).
- **`simple test` undercounts `it` examples** (2026-07-24, bug doc
  `sspec_test_runner_undercounts_it_blocks_2026-07-24.md`): the test-path
  evaluator prints fewer "total" than the registered examples (74 → "34
  total") while `run` counts all. Verdicts are still per-example correct, but
  never trust the `test` total as coverage evidence — cross-check example
  counts with `run` when it matters.
- Feature knowledge lives in
  `doc/00_llm_process/feature_expert/riscv_soc_linux/skill.md` — read it
  before any "does X exist / why does it fail" hardware question.

### Physical-board UART/JTAG acceptance

Run one bounded, stateful UART session for detection, load, ordered boot
markers, shell command, and transcript capture. Do not compose a PASS from
separate passive captures or fixed `/dev/ttyUSB0` assumptions. Resolve a probe
by stable VID:PID, serial, and USB interface metadata; if JTAG detaches a kernel
driver, record its original state and restore only the interface the tool
detached.

Classify unavailable adapter, silent UART, all-zero/all-one scan, or missing
provenance-admitted compiler as `BLOCKED` with exit 2 and a specific receipt
reason. Classify wrong TAP, target-observed boot failure, malformed/missing
evidence, forbidden flash command, or failed driver restoration as FAIL. An
SSpec helper must translate BLOCKED to `pending("BLOCKED: ...")` (or fail with
`Err("precondition: ...")` when an env-supplied fixture is missing); the runner
counts both as `blocked=<n>` / `outcome=BLOCKED` / exit 6, never PASS (see
`doc/07_guide/infra/testing.md` § BLOCKED). It must never
return early as success or assert that a blocked marker is a live PASS. Offline
contract and negative self-tests validate policy only. Physical PASS requires
the exact image/compiler hashes, load/entry and DTB contract, ordered target
markers, real mounted-filesystem output, bounded timings, transcript paths, and
restoration receipt from the same run.

The UART capture primitive itself is part of the oracle. Verify that a bounded
timeout retains partial reset-burst bytes in the artifact. A `timeout head -c`
reader may discard or fail to expose such bytes on a tty; use a byte-streaming
`dd`-style capture (or an equivalently proven reader). When a direct raw read
captures data but the wrapper reports silence, fail the wrapper and fix it
before attributing the result to board wiring.

For original UP Squared Apollo Lake, first light is a removable x64 UEFI image
at `EFI/BOOT/BOOTX64.EFI`, not an eMMC/NVMe install or firmware update. Use the
separate image builder, stable-by-id removable-media writer, and one-session
checker under `scripts/{os,check}/*up-squared*`. The media writer must remain
read-only until exact serial/capacity/image-bound authorization, then require a
full image-length readback receipt. CN16 is 3.3 V TTL; CN22 is a 1.8 V CPLD/BIOS
service connector and is never a CPU-JTAG shortcut. Board-attached USB is not
host-addressable unless a trusted board-side Linux/PXE environment is already
running.

## GPU / notebook remote lanes (planned, 2026-08-07)

`cuda` and `vulkan` are planned composite remote backends at the same grammar depth as
`t32`/`openocd`/`ghdl` — e.g. `--mode='interpreter(remote(cuda(sm80)))'`,
`jit(remote(vulkan(spv15)))`. Nothing is implemented yet; do not write specs that assume
these modes parse.

- Grammar/extractors live in `src/app/test_runner/nogc_sync_mut/test_executor_composite.spl`
  AND its duplicate `test_executor_composite_parse.spl` — a grammar change must touch
  both (plus audit the Rust seed driver's parser). Extending one copy only = specs pass
  under one runner and fail under the other.
- The GPU lanes reuse the GHDL mailbox constants byte-for-byte (trigger `0x0000DEAD`,
  exit `0xCAFE0000|ec`, timeout `0xDEAD0000`); host-aware `skip:`/`blocked:` semantics
  unchanged. FAIL is never converted to SKIP once a GPU is required or detected.
- Design + task breakdown: `doc/05_design/runtime/gpu_remote_interpreter_architecture.md`,
  `doc/03_plan/agent_tasks/gpu_remote_interpreter_parallel_plan_2026-08-07.md`; notebook
  consumers: `doc/03_plan/agent_tasks/notebook_lanes_parallel_plan_2026-08-07.md`.
  Feature knowledge: `doc/00_llm_process/feature_expert/gpu_remote_lanes/skill.md`,
  `doc/00_llm_process/feature_expert/notebook_lanes/skill.md`.

## Reproduce-first for bug-fix specs

A regression spec that was written *after* the fix is unproven — it may assert
something that was already true. Write the example first, **run it, watch it
fail with the exact symptom in the bug report**, then fix the code and re-run.
Report both observations (`3 failed → 21/0`, with the failing values quoted);
"added a spec, suite green" is not evidence the spec covers the defect.

A reproduction alone is still under-verified: the defect's shape usually
repeats in sibling paths (other match arms, the same API family's other
members, neighboring config axes, boundary values). Add similar-case examples
for the nearest siblings in the same spec, and close with a sabotage probe
(re-break the fix → specs red → restore → green, all three observed and
reported). See `.claude/agents/test.md` § "Every fix ships a reproduction
spec AND similar-case specs".

## GUI sanity tests (pure-Simple lane)

After any GUI / engine2d / web-render change, sanity-check the **three main GUI
check apps** (one per surface; on macOS the lane = Engine2D CPU/NEON + Metal):

1. **2D rendering** — `examples/06_io/ui/engine2d_shapes_gui.spl` (primitives;
   backend variants `engine2d_cpu_simd_gui.spl` / `engine2d_metal_gui.spl`).
2. **GUI widgets** — `examples/06_io/ui/widget_showcase_gui.spl` (full widget catalog).
3. **HTML rendering** — `examples/06_io/ui/web_render_file_gui.spl <file.html>`
   (real HTML+CSS → web layout → Engine2D; headless PPM via `web_render_page_ppm.spl`).

Launch (macOS): `scripts/gui/macos-gui-run.shs <app.spl>`. **Verify the
framebuffer, not the screenshot** (`read_pixels()` → P6 PPM is the absolute
oracle; region screen-capture is flaky). Full launch/capture/parity-gate details:
**[`lib/spipe_ui.md`](lib/spipe_ui.md)** (the UI skill). Reference:
`doc/04_architecture/ui/simple_gui_stack.md` → "GUI Sanity Apps". The web-layout
lane is interpreter-bound (~1.5 ms/px) — keep web sanity surfaces ≤ ~900×760.

## Template

```
cp .claude/templates/spipe_template.spl test/my_spec.spl
```

## FILE.md Enforcement

SPipe verify runs `sh scripts/check-workspace-root-guard.shs audit --strict`.
Default: diagnose and report. Auto-fix: trace origin and fix creating code.
See [`doc/07_guide/infra/file_manifest/file_manifest_tldr.md`](../../doc/07_guide/infra/file_manifest/file_manifest_tldr.md).

## Code Quality Checks

SPipe verify and implementation phases enforce these quality gates:

- **Duplication**: no line-level, token-level, or semantic duplicates; parameter
  lists with 3+ fields become a struct
- **Cohesion**: each file covers one concern; split large files by feature, not
  by number suffix
- **Coupling**: minimize public interface per layer and per feature; prefer
  private helpers
- **Naming**: files use descriptive names, never numbered copies (`_1`, `_v2`)
- **Docs**: every new doc produces a `xxxx_tldr.md` (≤30 lines + diagram)

### Strictness Tiers (lint-tier axis)

Code strictness uses the `moderate | strict | robust | critical` tier axis,
**orthogonal** to the stdlib memory tiers (`nogc_sync_mut`, ...) — never
conflate the two. `robust` is the strict-lint + planned primitive-use and proof-
coverage ladder that supersedes the rejected "High-robustness mode";
`critical` adds the mission-critical release rules. `lib`, `reliable`, and
`mission-critical` are deprecated compatibility aliases for `strict`, `robust`,
and `critical`. Select via `simple.sdn [lints] profile=`, `simple lint
--profile=<tier>`, or a `@lint_profile(<tier>)` file header (most-local-wins;
distinct from the R9 `@profile(critical)` must-use annotation). Unset = legacy
defaults. Every lint code is configurable via `[lints]` / `@allow`/`@warn`/
`@deny`. Guide: `doc/07_guide/language/strictness_tiers.md` (tldr alongside);
plan: `doc/03_plan/compiler/reliable_mode/reliable_mode_plan.md`.

## Feature Module Packaging (`.sfm`)

When a feature ships a runnable module, package it as a **Simple Feature Module**
(`.sfm`): embed the compiled SMF as an opaque payload plus a feature manifest
(exposed front-end/back-end layers + `SfmSecurityLevel`; mark `Trusted` only when
privileged layers must be gated). Consume it via `std.sfm`: `sfm_load` parses the
container, `sfm_resolve` resolves a manifest layer (DI wires layers from the
manifest; an AOP authz aspect enforces the security level). See
[`doc/04_architecture/language/simple_feature_module.md`](../../doc/04_architecture/language/simple_feature_module.md)
and [`doc/05_design/simple_feature_module.md`](../../doc/05_design/simple_feature_module.md).

## Performance Checking & Cross-Language Comparison

To verify correctness across execution modes and benchmark against other languages:

- **Guide:** [`doc/07_guide/compiler/check_perf.md`](../../doc/07_guide/compiler/check_perf.md) — interpreter / SMF loader / native mode checks + cross-language perf matrix
- **Harness:** `sh scripts/check/check-cross-language-perf.shs` — measures size, cold startup, warm throughput (fib35), parallel spawn + binary sizes + peak RSS (baseline-subtracted per-worker delta) against bun, python, go, erlang, java, C. Use `RUN_TIMEOUT=<seconds>` for bounded smoke or slow-host runs; the harness removes failed Simple outputs so stale native/SMF artifacts are not measured.
- **GUI perf:** `sh scripts/check/check-gtk-gui-size-speed-baseline.shs` — frame time, binary size, cache hit rates, peak RSS (Simple vs GTK; GTK measured inside xvfb-run)
- **Startup audit:** `sh scripts/check/check-startup-size-performance-audit.shs` — cold startup, binary size, ELF sections, library deps, peak RSS
- **TL;DR:** [`doc/07_guide/compiler/check_perf_tldr.md`](../../doc/07_guide/compiler/check_perf_tldr.md)

Correctness quick-check across all modes:

```bash
for mode in interpreter smf native; do
    bin/simple test path/to/spec.spl --mode=$mode
done
```

For concurrency perf work, do not collapse the Simple APIs into one "thread"
bucket. `thread_spawn` is the OS-thread primitive,
`cooperative_green_spawn` / `cooperative_green_spawn_value` in
`std.concurrent.cooperative_green` are cooperative queue APIs on the current OS
thread, `multicore_green_spawn` is the Pure Simple bounded-worker facade that
must prove `used_runtime_pool()` for M:N claims, and `task_spawn` is the
lower-level task facade over `multicore_green_spawn`. Keep
`doc/07_guide/lib/misc/stdlib.md`, `doc/07_guide/compiler/check_perf.md`, and
`.codex/skills/coding/SKILL.md` updated when those surfaces change.

Concurrency API misuse is enforced by `simple check` as the E-PAR rule family
(E-PAR-001..005: facade/alias/surface/call-shape/rt_pool rules; E-PAR-006:
cooperative/multicore green closures are share-nothing — no module-level
mutable `var` reads, no captured `var` writes; `thread_spawn` exempt). Both
compilers implement the
rules: the Rust seed in `driver/src/cli/check.rs`, the pure-Simple lints in
`src/compiler/35.semantics/lint/concurrency_{api_misuse,share_nothing}.spl`
wired into `src/app/cli/check.spl`. The self-hosted E-PAR-006 lane is fully
active — the parser lambda-argument gap (backslash lambda + block-in-parens) was
fixed; see `doc/08_tracking/bug/selfhosted_parser_lambda_gap_2026-06-11.md` for
the full fix record (remaining: superlinear parse perf at ~150+ lines). Fixtures:
`test/fixtures/concurrency_api_misuse/` + system spec
`test/03_system/feature/usage/concurrency_api_misuse_spec.spl`.

Native-mode SPipe specs are not always a reliable oracle for runtime ABI work:
unresolved generated BDD calls (`rt_bdd_*` / `std.spec`) can no-op or segfault
before `it` bodies execute. For native runtime hooks, pair interpreter SPipe
coverage with a direct native entrypoint that uses hard `rt_exit` checks.

For Pure Simple SSH/HTTPS server lanes, keep protocol code in `.spl` and limit
runtime/SFFI to host access: TCP accept/read/write, time, entropy,
filesystem/cert/key access, and process execution. `release` mode is the
production Simple protocol path. `alpha` and `beta` may use native/SFFI protocol
wrappers only as explicit comparison paths. Do not let `rt_ssh_*` or
`rt_tls_server_*` silently replace Simple protocol behavior in release mode.
A dedicated `pure_simple_servers.md` guide is planned but not yet written; see
`doc/07_guide/lib/algorithms/typed_alpha_algorithm_layers.md` for the related
typed-layer conventions in the meantime.

Optimization must stay **pure Simple** (`.spl`) — do not modify Rust seed or C runtime.
Exception: safety-critical guards in process/signal paths (e.g. `pid <= 0` checks
before `kill()`/`waitpid()`) belong in the seed runtime too — a failed spawn's
`-1` reaching `kill(-1)` SIGTERMs every user process (tmux + all SSH sessions +
`systemd --user`). Such seed changes only take effect after a seed rebuild
through `scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap --deploy`.
Normal bootstrap reuses the Rust seed and never runs cargo. The wrapper's
`-c 'print(1+1)'` probe is only compiler sanity; the Stage 4 essential-tools
gate above must pass before claiming the pure-Simple toolchain is healthy (see
`.claude/rules/bootstrap.md`).
See `doc/07_guide/runtime/process_kill_safety.md`.

### Bootstrap gate uses the deployed `bin/release`, not the Rust seed

`bin/simple build bootstrap` Stage-1 worker is the **deployed self-hosted**
`bin/release/<triple>/simple` (it self-execs — `interpreter: bin/release/.../simple`),
NOT `target/release/simple` or `target/bootstrap/simple`. `SEED=`/`SIMPLE_SEED=`
redirect only the bootstrap *driver*, not the Stage-1 worker. Consequence: when a
new `rt_*` extern lands in `.spl` (e.g. `rt_lexer_source_set` in `lexer.spl`), the
worker's stale native-build extern allowlist rejects it (`unknown extern function:
rt_lexer_source_set`) even though both Rust seeds accept it — a **circular redeploy
wall**: `bin/release` can only be refreshed by a bootstrap that runs `bin/release`.
This is the known-hard whole-compiler redeploy (memory: "#99 whole-compiler
redeploy — do NOT race"). Unblock by refreshing
`bin/release/<triple>/simple` from a CURRENT compiler via the `cp` to `.new` + `mv`
pattern (direct `cp` hits "Text file busy" when in use), then re-run the gate. So a
central-compiler resolver change is only *verified* after this refresh — a
probe-green interpreter run is not the bootstrap gate.

### SimpleOS freestanding-.spl discipline (kernel-path specs/code)

Three proven traps when Simple code targets the freestanding kernel
(x86_64-unknown-none) — each cost a debugging arc; all documented in
`src/os/kernel/loader/fs_exec_resolve.spl`'s header:
1. Module-level array/`[text]` initializers DO NOT RUN (garbage + fault on
   `.len()`): use function-returning constants + lazy-init behind a bool
   (scalar module vars land in zeroed .bss, so `false` is reliable).
2. class construction + trait-object dynamic dispatch corrupts ring-0 boot:
   use direct externs or @cfg dispatch in kernel paths.
3. `char_at`/`starts_with` are unreliable on DYNAMICALLY built strings:
   use the raw `[u8]` accessor pattern (rt_string_to_byte_array +
   rt_bytes_u8_at).
Also: deep-call-stack spawn/exec calls overflow the kernel stack — call
spawn-like entries from shallow frames (sshd accept loop, not packet
handlers). Current host-OS state + lane map:
`doc/07_guide/os/simpleos_host_os_guide.md` and
`doc/03_plan/os/simpleos/host_os_completeness_plan.md`.

### SimpleOS board-proxy evidence: OVMF pflash, never `-kernel`

For SimpleOS "board-runnable" claims, QEMU `-kernel` runs are NOT board
evidence — they bypass real firmware (the design ban: "no QEMU-only
mechanism"). The board-proxy gate is **OVMF pflash + GRUB-EFI**
(`scripts/os/scp_retrieve_over_ssh_uefi.shs` is the reference: boots the
128 MB-base kernel `linker_128mb.ld`, SSH → in-guest clang compile → `getfile`
byte-exact object → exit 7). Layout invariant to respect in any OS spec that
links or mmaps user memory: the OVMF kernel `.bss` band is
`[0x08000000, ~0x16400000)`; ring-3 payloads link at `0x40000000`, mmap base
`0x50000000` (`sysroot.shs` / `syscall.spl`). Evidence bar for any board-proxy
PASS: a durable serial transcript with the full ladder — never a verbal claim
(the 2e "FULL COMPLETE" mislabel was caught exactly this way). Physical-board
phases: `doc/03_plan/os/simpleos/hw_qemu/clang_board_bringup_x86_64_uefi.md`.

Reading that transcript: **anchor every marker with its brackets/prefix** —
grepping a serial log for `fault` also matches `[rfm] at=default-font`, so search
`\[fault\]`. Then symbolize a bare `[fault] rip=0x...` line directly with
`llvm-symbolizer --obj=<kernel.elf> 0x<rip>`; it works on the SimpleOS kernel ELF
and names the faulting Simple function immediately (2026-08-04:
`lib__common__encoding__sfnt__parse_fvar_axes`). `llvm-nm | sort | awk`
address-range hunting is unnecessary.

For SimpleOS QEMU host-GPU external-host evidence, use the postponement and
resume contract in `doc/07_guide/platform/simpleos/qemu_system_tests.md` and
the authoritative TODO matrix in
`doc/03_plan/agent_tasks/simpleos_qemu_host_gpu_external_host_evidence.md`.
Reuse its existing TODO owners: postpone only prepared Windows DirectX, macOS
Metal, NVIDIA CUDA, and the non-current native-host portions of TODO 563, TODO
569, TODO 570, and TODO 566; keep their current Linux Vulkan portions and all
hardware-independent TODO 566 source/parser/self-test work active. NFR-006
requires one guest-observed interval from device initialization through every
rejected or timed-out backend attempt to selection or CPU fallback. Daemon
HELLO `elapsed_us` and TCG are correctness evidence only; they cannot close the
500 ms native row. Resume only
on the prepared native host with a
pure-Simple compiler accepted by `simple_binary_is_valid`. Source inspection,
emulation, screenshots, cached reports, synthetic handles, or CPU mirrors are
not native PASS evidence; require device-origin readback, stable identity,
exact CPU-oracle parity, correlated IDs, and final high-capability review.

For memory-perspective work (gc/nogc boundary, leak checks, alloc enforcement):
the gc-boundary lint (`gc_boundary_crossing`) resolves alias shims via
`GC_ALIAS_MANIFEST` — kept in sync in BOTH compilers
(`src/compiler/35.semantics/gc_boundary_check.spl` and Rust seed
`src/compiler_rust/compiler/src/lint/checker_resources.rs`); update both when a
new gc_*-backed shim is added. Tooling research + 3-tier on/off recommendation:
`doc/01_research/runtime/memory_tooling/`. Open findings:
`doc/08_tracking/bug/gc_nogc_memory_audit_findings_2026-06-11.md`.
Mode escalation: interpreter (dev) → SMF (staging) → native (production).

## Dependency hygiene during refactoring

When refactoring imports or adding new `use` statements, run:

```bash
bin/simple deps fast   <entry.spl>   # cycle check + closure size
bin/simple deps normal <entry.spl>   # exclusive vs shared cost per import
```

Gates before merging:
- No new cycles (`fast` CYCLES section must be empty or pre-existing only).
- Closure growth is justified (a large exclusive count for a single-symbol
  import is a smell — import the submodule directly instead).

Avoid hub imports (`export use x.*` re-export hubs) for single symbols: one
such import can drag in hundreds of files (see `deps_tool.md` case study).
This is the same rule that caused `app.io` hub to break `deep_report.spl` at
startup — the `deps normal` exclusive column is the detector.

## Lib tier rule (default = nogc_async_mut)

`src/lib/nogc_async_mut/` is the default stdlib tier: every stdlib feature
must be reachable there. New stdlib features land in `nogc_async_mut` first
(pure Simple); other tiers (`nogc_sync_mut`, `gc_async_mut`,
`nogc_async_mut_noalloc`) only hold deliberate optimized/specialized
variants. A feature that exists only in another tier is a gap — close it
with an `export use <tier>.<module>*` wrapper in `nogc_async_mut`
(wrapper first, native port second). `common/` stays tier-neutral pure
functions. See `doc/04_architecture/lib/runtime_family_tier_defaults.md`.

Export strictness (E0410): `pub val` alone exports nothing — add explicit
`export NAME` statements; shims need `export use X.*` (plain `use` re-exports
nothing); stale sibling `.smf` files shadow `.spl` edits. Full rules:
`doc/07_guide/language/module_system.md` (E0410 section).

References:
- Full guide: `doc/07_guide/compiler/deps_tool.md`
- Lazy parsing prior art: `doc/01_research/compiler/parser/lazy_parsing_prior_art.md`
- Tier defaults ADR: `doc/04_architecture/lib/runtime_family_tier_defaults.md`

## Network types & algorithms (fully-typed layer)

When a task touches networking, protocols, wire codecs, or crypto/compression
algorithms, follow the typed-layer map — do not invent a parallel type or
reimplement an existing algorithm:

- **General network custom types** → `src/lib/common/net/` (`byte_cursor`
  big-endian `ByteReader`/`ByteWriter`, `addr`, `oid`, `ber`, `net_time`,
  `routing`, `anti_replay`). A type used by ≥2 protocols is promoted here.
- **App protocols** → `src/lib/nogc_sync_mut/<proto>/` (+ `<proto>/secure.spl`
  for the X-over-TLS wrapper). **L3/L4** → `src/os/services/netstack/`.
- **Algorithms** (reuse, never reimplement) → `src/lib/common/{crypto,compress,
  hash,base64,base_encoding,huffman,rsa,signature,jwt,...}`; verify against
  RFC/NIST known-answer vectors (never self-comparison — see false-green guard).
  For a codec, also check the ENCODER with an independent decoder (host
  `gzip -dc`): a same-path compress→inflate round trip hid a stored-block LEN
  truncated mod 65536 (2026-10-18). BLAKE3/XXH3/gzip map, vectors and seed
  coverage recipe: `doc/00_llm_process/feature_expert/hash_compress/skill.md`.
- **Custom-typed algorithm layers** (additive, wrap the primitive cores — never
  rewrite them): `src/lib/common/search/` (types + exact/prefilter/inverted
  index + BM25/TF-IDF + IVF/kNN ANN + roaring, fixed-point not f64),
  `src/lib/common/crypto/typed/` (`Digest`/`MacTag`/`Nonce`/`AuthTag`/
  `Plaintext`/`Ciphertext`/`SecretKey`/`PublicKey`/`Signature`/`SharedSecret`
  on `ByteSpan`, constant-time `ct_eq`; hashes/aead/asym + alpha `seam`),
  `src/lib/common/compress/typed/` (`LzToken`/`SymbolFreqs`/`HuffTable` + lz4/
  deflate/zstd/lzma2). Shared byte foundation = `src/lib/common/bytes/`. These
  ride the **alpha dual-backend** fail-closed seam (`src/os/crypto/
  dual_backend.spl`, guide `doc/07_guide/os/crypto_dual_backend.md`).
- **Conventions:** integer `val` constant dispatch (not payload enums); wire
  codecs on `ByteReader`/`ByteWriter`; parse loops offset-based/inline (never a
  free fn taking a reader by value); cross-module array helpers must return.
- A combined `typed_network_and_algorithms.md` guide is planned but not yet
  written; for the search/crypto/compress custom-typed layers, see
  [`doc/07_guide/lib/algorithms/typed_alpha_algorithm_layers.md`](../../doc/07_guide/lib/algorithms/typed_alpha_algorithm_layers.md).
- **JIT tuple-return gotcha:** network externs that return a tuple (e.g.
  `rt_http_request → (status, body)`) read as garbage in default JIT on builds
  before commit `49ca9697987` — cranelift unboxed the bridged composite result.
  Run such specs on a build that includes the fix, and assert on **both** tuple
  fields (`.0` and `.1`), not just `.0` — a spec that only checks the status
  passed even while the body was corrupted. Same hazard for text-returning
  externs. Bug: `doc/08_tracking/bug/itf_minio_sigv4_not_runnable_interp_or_native_2026-06-16.md`.

## Run

```
bin/simple test path/to/my_spec.spl
```

## Var-resolution lanes (`variants/` overlay)

Use this section when a lane touches `variants/` (the resolver-only variant
overlay), `variants/__init__.spl`, resolver root ordering, variant profile
selection, default fallback, or DI module selection. Background:
`doc/03_plan/compiler/module_resolution/var_resolution_plan.md`.

Hard rules:

- **No new grammar.** `var` is the mutable-variable keyword; never make `var.*`
  or `variants.*` an importable namespace. Source imports stable module names;
  SDN config selects the active variant.
- **`variants/` is the on-disk root** (vocabulary stays `var:` / `--var` /
  `SIMPLE_VAR_*` / `E-VAR*`). Do not reuse `var/` — it is FHS runtime state.
- Parse `variants/__init__.spl` with the bootstrap-safe line reader
  (`var_parse_manifest`), not the full SDN parser (resolver precedes it).

Required SSpec coverage before PASS:

- selected variant root resolves before any default root; any selected root
  before any group/global default root; group `order` breaks selected-vs-selected
  ties deterministically;
- group `default`, global `variants/default`, and `src` fallback each covered;
- missing `default` fails when `default_required: error`; unknown group/value
  fails; direct `var.*`/`variants.*` import is rejected;
- DI service declarations keep stable `module:` paths and resolve through the
  active var profile (DI selects at build time, when the factory module loads);
- **resolver cache keys include the active var fingerprint** — assert the cache
  invalidates across `--var-profile` changes in BOTH the Rust seed and the
  self-hosted Simple resolver (the Simple cache key historically omitted even the
  SIMD tier — parity is part of acceptance).

Generated manuals must show the active `config/var.sdn`, the candidate root list,
the selected resolved path, and fallback evidence. A stale
`doc/07_guide/compiler/module_resolver.md` / `var_resolution.md` or generated
`doc/06_spec/...` manual is a verify failure, not release cleanup.

### Seam qualification bar (before migrating ANY subsystem into `variants/`)

A candidate seam may be migrated ONLY if it passes BOTH:

1. **Real existing variation** in the code today — two+ genuine implementations of
   one interface, or real branching behind one interface. Refactor OUT existing
   logic; never invent a backend just to fill a group (violates no-unused-code).
2. **Genuine build/deploy-target choice, not a runtime-host/per-call decision.**
   The overlay resolves at COMPILE time, so the chosen variant is baked into the
   binary. A runtime-host value (host OS, negotiated content-encoding) or a
   per-call argument baked at build time REGRESSES correctness.

Rejected examples (recorded in `doc/08_tracking/bug/var_overlay_*`):
`path_separator` (runtime host), `encode_<arch>` (compiler is multi-target at
runtime — one binary emits all arches), crypto `constant_time` (no real alt
backend without FFI), compress codec (runtime-parameterized: codec is a per-call
arg / `Accept-Encoding` negotiation). An honest "no qualifying seam — needs
precondition X" is the correct deliverable when none passes; never force a weak
or behavior-breaking variant.

### Safe migration pattern (proven: ui.renderer, os platform-ext)

- Keep the EXISTING import path as the stable name; mirror its exact segments
  (including any leading `std`/`lib`) under `variants/<group>/<value>/<segs>.spl`.
  Change ZERO importers; create only non-default variant dirs (NOT `.../default`)
  so the default profile provably falls through to the canonical `src` impl.
- Make the canonical (src) seam preserve today's behavior exactly: delegate one
  selection point (e.g. `renderer_priority_order()`, `target_lib_ext()`); keep all
  implementations compiled in and any runtime override intact.
- Keep the active profile inert by default — `auto`/`default` create no selected
  root (a literal selected value like `cpu` IS a live root: a `config/var.sdn`
  `dev` footgun).

### Tooling: `simple var`

`simple var {list,check,roots,resolve <module>}` (`src/app/var/main.spl`,
`--var-profile <name>` override) inspects the active overlay: groups/values,
manifest validation (excludes the `auto` sentinel), active candidate roots, and
the resolved candidate file for a stable import. Use it in verify evidence
instead of hand-tracing resolution.

## Session update 2026-07-18

SimpleOS desktop bring-up knowledge lives in the C1-C8 baremetal codegen 
landmine catalog (doc/08_tracking/bug/). Canonical reference: 
doc/07_guide/os/baremetal/baremetal_simple_codegen_landmines.md (in progress). Recent 
fixes: seed import-alias (method dispatch), receiver-binding under --entry-closure, 
NVMe DMA phys=0 guard, interpreter stack overflow, i64 print truncation.

## Verification tiering (build infra)

Use the compatibility-driven policy in
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`: start
with the smallest named target/provider/SCI projection, require a build receipt,
and full-bootstrap only for a typed incompatibility or explicit release/trust
target. A compiler path is not a bootstrap reason; `Unknown` rebuilds the
smallest relevant closure and never authorizes reuse.

## Log-retention convention (debug/perf instrumentation)

General policy (canonical statement: `doc/07_guide/infra/logging/`): when
cleaning up instrumentation/debug/perf logs, do not delete the insert —
convert it to a level-gated log (debug level, or another appropriate level;
perf/timing instrumentation becomes a perf-level log disabled by default) so
it stays reusable for the next investigation. Deletion is reserved for
overly-specific one-off logs with no reuse value. Prefer one shared
gate/flag or an existing log facility over ad-hoc per-file booleans.

Worked example — baremetal/kernel entry files: debug probes are debug-gated,
not stripped. Prefer wiring into the existing
`src/os/baremetal/profile/log_policy.spl` `BaremetalLogPolicy` facility when
a target already threads it through; the minimal fallback for a target that
doesn't yet is a per-file `fn _probe_debug() -> bool: false` (flip the
literal to re-enable) — a **function**, not a module-level `val`, since
module-global initializers are unreliable on the freestanding lane
(module-init gap) and would make a bool `val`'s flip-to-`true` re-enable
silently no-op — with an early `if not _probe_debug(): return` guard in the
probe body so call sites stay untouched. Silent in production boots, still
there for the next investigation. Never gate a probe whose output an
evidence/gate script asserts on. See
`doc/07_guide/os/baremetal/baremetal_simple_codegen_landmines.md` § "Probe
caveats".

## Hardware / RISC-V RTL sanity — not SSpec, use the dedicated gates

Synthesizable hardware cores (`src/lib/hardware/{rv32i_rtl,rv64gc_rtl,soc_rtl}`,
`examples/09_embedded/fpga_riscv/rtl`) are **not** validated through SSpec
matchers — they run as GHDL simulations and as interpreter-driven `.spl` boot
probes. When a spec or task touches RISC-V/SoC hardware, the sanity anchors are
(both ≤ 10 min, offline):

- **RV64 privileged boot** — `SIMPLE_TIMEOUT_SECONDS=0
  SIMPLE_EXECUTION_MODE=interpreter bin/simple run
  test/01_unit/lib/hardware/soc_rtl/soc_top_64_probe.spl` → `SOC64 PROBE: ALL
  PASS` (S-mode/Sv39/trap-delegation/`sret`). Run under the **interpreter**: the
  JIT has a sim-only 61-bit boxed-int defect on full-64-bit array state (see
  `doc/08_tracking/bug/seed_jit_boxed_int_61bit_drops_high_bits_2026-07-22.md`).
- **RV32 FPGA load path** — `sh scripts/fpga/check_linux_loading_rv32.shs` →
  `CHECK_LINUX_LOADING_RV32: PASS` (core-vs-host checksum over a 64 KB payload).
- **RV32/64 4 GiB address space** — `bin/simple run
  test/01_unit/lib/hardware/soc_rtl/addr4g_probe.spl` → `ADDR4G_PROBE: ALL PASS`
  (rv32 sparse page-backed RAM addresses the full 32-bit space — 3 GiB / top-of-4
  GiB round-trips, no signed-i32 truncation or RAM_END-cap aliasing; rv64 dispatch
  ≥ 2^31). `src/lib/hardware/soc_rtl/ram_sparse.spl`.
- **RISC-V HW gate bundle** — `sh scripts/check/check-riscv-hardware-gates.shs`
  runs the JTAG debug testbenches + soc/core/mux/FPU probes together.
- Guide + full-Linux-boot reproduction: `doc/07_guide/os/rv64_soc_linux_boot.md`
  § "Sanity tests".

**Architecture map — DO NOT read one legacy `.vhd` and conclude "nothing exists"
(that mistake was made 2026-07-23).** The real layout:
- **Shared XLEN-parameterized logic** lives in `src/lib/hardware/riscv_common/`
  (`xlen.spl` `XlenConfig.rv32()/.rv64()` — mask/sign_bit/bytes_per_reg; plus
  shared `alu`/`decode`/`csr_defs`/`registers`/`memory`/`rtl_decode`). BOTH cores
  import it. Full single-core XLEN migration is planned/in-progress (research doc
  `doc/01_research/hardware/riscv/riscv32_riscv64_unification_realrtl_aop_jtag_2026-07-21.md`)
  — the generic-monomorphization path is deliberately NOT used yet (fail-closed
  hardware templates first). Do not build a second common layer.
- **rv32 core** = `src/lib/hardware/rv32i_rtl/` (**HAS `mmu_sv32.spl` + S-mode
  `csr_s.spl` + 4 GiB via ram_sparse**). The 64 KB / no-MMU thing is ONLY the
  legacy hand-written synthesizable `examples/.../rv32_exec_core.vhd` reference
  core — not the current `.spl` model.
- **rv64 core** = `src/lib/hardware/rv64gc_rtl/` (Sv39, S-mode, M/A/C + the F/D
  **FPU landed 2026-07-23** — `fpu.spl`, DI-toggle, wired into `core.spl`; so the
  old "GC profile is FALSE, no F/D hardware" note is now partially resolved for
  the model — verify the profile string against actual F/D wiring before claiming
  `gc`/`d`-ABI).
- **JTAG** = explicit RTL (`src/lib/hardware/debug/` jtag_tap/riscv_dtm/dmi_bus,
  Stages 1–3 of 5 landed) + **AOP hart hooks** (`src/lib/hardware/debug_hooks/
  hart_debug.spl`, the repo `on pc{…} use … before` weave via
  `driver_pipeline.weave_aop`/`mir_aop_injection`). AOP is ONLY the hart
  integration hooks; TAP/DTM/DMI/DM stay explicit RTL.

**What's missing to actually BOOT Linux (honest, 2026-07-23):**
- *rv64 on the `.spl` model:* Linux→/init is proven on QEMU's OWN cpu with
  Simple's `soc_virt.dtb` (`build/os/rv64_soc/transcripts/qemu_ourdtb_wired.log`).
  On the **Simple core**, `SOC64 PROBE: ALL PASS` proves the privileged sequence,
  and real OpenSBI executes reloc→bss→fw_platform_init→C-init but **stalls
  spinning ~0x800005F4 before the banner** (open: early SBI/timer or console
  bind). Full boot also needs the **JIT boxed-int defect fixed** (interp ≈540
  inst/s → billions of insns is infeasible; JIT mis-executes the core today).
- *rv32 on the `.spl` model:* MMU(Sv32)+S-mode+4 GiB exist, but there is **no
  bootable rv32 SoC-top** wired for OpenSBI/kernel handoff (only `soc_top_64.spl`
  boots) and no rv32 Linux kernel build — both are the gap, not the core.
- *Either on a real FPGA:* **no synthesizable rv64 core** (the `.spl` model is a
  simulator; the bundle generator emits `GENERATED_RTL_NOT_IMPLEMENTED`; no
  `.spl`→Verilog backend), and the synthesizable rv32 `.vhd` lacks the MMU/4 GiB.
  A board IS present (Xilinx ML Carrier Card, JTAG+UART via FT4232H, Vivado
  2025.2) — the blocker is the missing synthesizable core, not hardware access.

**Working-copy caveat:** these gates compile the hardware sources directly, so
leaked jj conflict markers / half-finished parallel-session edits fail them at
parse/analyse time (`TripleLt`, `AluResult32 not found`, VHDL `missing
entity/architecture`) — a WC-pollution symptom, not a code regression. Restore
the landed state first: `git checkout origin/main -- src/lib/hardware/
examples/09_embedded/fpga_riscv/`.


## Bootstrap readiness handoff contract

Bootstrap handoff plans use the canonical checker:

```bash
sh scripts/check/check-bootstrap-platform-handoff-readiness.shs
```

The named flow helper is `step_bootstrap_platform_handoff_readiness`. It runs
after Gate 5R and before the Gate 6 platform claim, verifies the exact source
and candidate lineage, and records the first missing gate. It is fail-closed:
seed/cross-build substitutions, stale artifacts, partial markers, missing logs,
and unavailable hosts are not PASS.

The exact sequence is Gate 1 Stage 3 admission, Gate 2 x86_64 Linux Stage 4,
Gate 3 candidate sanity/hash, Gate 4 all four essential-tool markers, Gate 5
deployment plus a manual rollback procedure (redeploy the prior
`bin/release/<canonical-triple>/simple` receipt and re-verify the
pre/post/restored hashes and arithmetic smoke output; no
`rollback-bootstrap-deploy.shs` script exists yet),
and Gate 6 native/QEMU/target acceptance. Rollback evidence must include the
reviewed command, exit status, receipt path, pre/post/restored hashes, and
arithmetic smoke output.

Another agent may own Stage 3 while Stage 4, receipt preparation, and native-host
coordination proceed independently. The later owner must consume the Stage 3
path/hash and admission receipt for the same lineage; preparation never waives a
gate. External native-host rows remain OPEN until their host-specific command,
identity, hashes, logs, sanity, and markers are returned.

Cap each live failure lane at three distinct fix/verify cycles. Do not repeat an
identical failed command or promote executable existence, static checks, or
frontier review to a false PASS.

### Bootstrap Hello execution evidence

The native Hello acceptance target has 16 individual cases: source, two-object,
static-library, and shared-library forms, each built with LLVM and Cranelift
and run by both the direct compiler path and BuildRunner. Keep one evidence
row per `(form, backend, path)` with command, exact compiler identity, artifact
hash, exit status, and observed `Hello, World!` output. Use `PASS`, `FAIL`,
`UNRUN`, or `UNSUPPORTED`; missing evidence is `UNRUN`, and neither
`UNSUPPORTED` nor a successful compile-only step is a pass.

Current `scripts/bootstrap/hello-sanity-matrix.py` coverage is four direct
cases for the selected backend per invocation. Optional one-source BuildRunner
execution requires a qualified manager, manifest writer, worker template, and
target, plus verified output and enforced-memory receipts. The other three
BuildRunner forms remain `UNRUN`; without providers all four remain `UNRUN`.
Pending required BuildRunner cells prevent overall `PASS`. Do not imply that
one report proves the second backend or all BuildRunner cases. See
[`bootstrap_parallel_handoff.md`](../../doc/07_guide/app/llm/bootstrap_parallel_handoff.md#hello-sanity-16-native-execution-cases-and-phase-interpreter-checks)
for the full matrix and receipts. Track interpreter evidence separately:
Phase 1 requires its own seed in interpreter mode; Phase 2 records
`SKIPPED` because the minimal compiler has no `run`; Phase 3 requires a full
CLI bound to that exact phase 3 producer, source, and runtime. An ambient CLI
cannot qualify a phase. Do not call the phase gate complete while any required
matrix or interpreter case is `UNRUN`, `UNSUPPORTED`, or `FAIL`.

## Host storage precondition (added 2026-08-11)

**Before starting any gate, bootstrap, or evidence run, check host storage.**
On a btrfs root, `df` is not sufficient — it reports hundreds of GB free while
the volume is unwritable:

```bash
btrfs filesystem usage / | grep -iE 'unallocated|Metadata,DUP'
```

If `Device unallocated` is under ~5 GiB, **stop and reclaim space first**. A run
started on a metadata-starved volume produces failures that are
indistinguishable from real product defects: guards that never emit a verdict
line, `git write-tree` timeouts, and native builds that blow their ceiling
(`wm-simple-web-build-timeout` on the SimpleOS WM gate came from exactly this,
not from a compiler regression).

Do not attempt `btrfs balance` as the first remedy — on a volume this full it
fails with ENOSPC itself. Delete or migrate real data first, then balance.

Worktrees, `TMPDIR`, QEMU images, and Docker `data-root` belong on `/mnt/data`
(4 TB ext4), never on `/`. Full detail, including the migration method and the
rule against deleting another session's live scratch:
`doc/07_guide/infra/host_storage_layout.md`.

## Post-bootstrap Stage 4 acceptance

The exact candidate runs
`test/03_system/check/post_bootstrap_stage4_acceptance_spec.spl` once with its
absolute path and adjacent provenance. Missing or symlinked inputs fail closed.
Retained smoke is hash-verified without rerun; platform gates remain downstream.

## Multi-TAP JTAG evidence

Treat TAP identity and target identity as separate evidence. Declare the full
ordered JTAG chain even when multiple TAPs share an ID, then explicitly select
the required architecture and hart. A RAM-access PASS requires a bounded,
reversible probe: save the original word at a reviewed scratch address,
write/read a distinctive pattern, restore the original word, resume the hart,
and restore the host USB driver. A successful scan alone is not evidence that
target memory is readable or writable.

Keep `jtag_load_status` distinct from boot-marker and shell status. Firmware-
managed RISC-V boards require a proven privilege/interrupt/hart/DTB handoff;
writing PC through debug is diagnostic unless it reproduces that contract.
UART evidence includes MMIO access width and register shift as well as base and
baud: equal base addresses do not make QEMU byte-wide 16550 operations valid
for a 32-bit DesignWare 8250 implementation.

U-Boot `bootelf` uses an application ABI, not necessarily the OpenSBI kernel
`a0=hart/a1=FDT` contract. A board shim may use a firmware-known FDT address
only after checking its magic and must report that fallback. Track `bootelf
-p` and `bootelf -s` separately for the exact U-Boot version; an exception in
the loader is not guest-entry evidence even if the ELF was staged correctly.

Where hart-only OpenOCD reset cannot restore firmware, a fixed, allowlisted RAM
trampoline may invoke SBI SRST cold reboot. PASS requires UART evidence that
BootROM, OpenSBI, peripherals, and U-Boot restarted plus restored probe-driver
state; issuing the `ecall` alone is insufficient. For the proven StarFive
JH7110/Tigard lane, the canonical command is
`scripts/os/starfive-jtag-sbi-reset.shs`; generic OpenOCD `reset run` is not a
full-SoC reset oracle. The helper must keep its instruction sequence and RAM
scratch address allowlisted, reject arbitrary payloads/addresses, and preserve
the UART reset-burst transcript. An immutable packaged-root
manifest remains real VFS evidence when CLI `ls` calls public `readdir`; never
hardcode the listing in the shell command handler.

JH7110 exposes five harts through the U74 Debug Module. Declare the full
topology but do not form an SMP halt group for automation: boot hart 1 may
reject halt while parked hart 2 remains examinable. Use hart 2 for the fixed
SBI trampoline and RAM staging, set debug resume privilege to supervisor before
the `ecall`, and verify a fresh session observes OpenSBI machine-mode re-entry.
This proves the software-reset phase; UART remains mandatory for the later
physical boot verdict. U-Boot on hart 1 still owns the final ELF handoff.
Tigard/JH7110 scan integrity can be clock-sensitive. Automation may lower the
validated `STARFIVE_JTAG_KHZ` value (1..1000), but it must require both exact
`0x07110cfd` TAP IDs in the same session before any reset or RAM operation.
Random or bit-shifted IDs are electrical/signal-integrity evidence, not a target
identity; stop without writing and inspect VTref, ground, TDO, and cable contact.

## 2026-08-17 — run-to-end phases, silent green, reserved words

**Per-phase run-to-end loop.** Each bootstrap phase runs to completion and
produces a FULL error census — never stop at the first error where the tooling
can continue. When a phase binary lands, snapshot it immutably with lineage
naming, then run the COMPLETE verification for that phase in a parallel niced
lane: all tool builds attempted even when some fail, plus the test suites run
with that snapshot. The next phase starts on the NEWEST available binary,
waiting if a rebuild is in flight. Repeat per generation.

**Memory priority.** The phase compiler build owns CPU/memory; test lanes
throttle to 1 concurrent process when free RAM is low. 2026-08-17
(session-measured, unfiled): earlyoom killed `jobs=8` stage workers and the
build was forced to `jobs=2` while ~14 test lanes ran.

**Silent green (HIGH).** `bin/simple test <spec>` can emit ~1897 warning lines,
ZERO pass/fail lines, and exit 0 —
`doc/08_tracking/bug/test_runner_emits_no_result_summary_silent_exit0_2026-08-17.md`.
Never accept exit 0 as proof of pass: require an explicit results/count line,
else mark INCONCLUSIVE and verify with a direct `bin/simple run` repro. Also
recorded in `.claude/rules/testing.md`.

**A lane state file is a hypothesis, not a record.** `.spipe/<lane>/state.md`
is written by sessions that could not run everything they claimed, and it
drifts in BOTH directions. Measured 2026-08-17/18 in one lane: a slice marked
`TODO` had in fact landed long ago (the module was ~9,846 lines with 60+
specs), and a separate item recorded as "pure perf change, no observable value
delta" was actually a wrong-number correctness bug (27 of 59 cells in a
dependency chain silently read `33`). Both were found only by reading the
source. Before acting on any state-file claim — especially before implementing
something it calls TODO, or skipping something it calls DONE — verify it by
content: grep the symbol, read the module, check the commit. When you correct
one, mark the old claim SUPERSEDED with the disproving evidence rather than
deleting it; a state file that silently rewrites itself teaches the next
session nothing. And when a slice's status genuinely cannot be determined,
write UNKNOWN — never infer progress from an adjacent green.

**`bin/simple check` must never gate anything.** It is BLIND to parse errors:
it exits `0` on files the parser cannot read. A log entry of the form
"`bin/simple check <file>` exited 0" is therefore not evidence that the file is
well-formed, let alone correct, and any gate or acceptance criterion resting on
it is fail-open. Use a spec run that prints `Results:`, or `bin/simple lint`
(seed-only), for that claim.

**Record binary identity before AND after every run.** `bin/simple` is a
symlink that other lanes replace mid-session — measured 2026-08-17: **three**
redeploys in one day (12:58, 20:10, 20:28). A result attributed to the wrong
artifact is worse than no result, and "the compiler was rebuilt" is never by
itself evidence that a toolchain blocker cleared. Bracket each run with:

```bash
readlink -f bin/simple && stat -c '%s %y' "$(readlink -f bin/simple)"
```

If the two brackets disagree, the run is INCONCLUSIVE — rerun it, do not
reconcile it. Seed-vs-self-hosted is decidable without executing anything
risky: the Rust seed is ~59.6 MB and prints a seed warning, the pure-Simple
artifact is ~3.46 MB, and a working `lint` subcommand is positive proof of a
SEED (pure-Simple binaries answer `unknown command`), not of progress.

**The box saturates around 20-30 concurrent `simple` processes**, and past that
it manufactures false timeouts — runs that would pass are killed or time out
with no `Results:` line, which is an environment verdict, not a test failure
(see "Running specs on a loaded box" above for the full four-verdict triage).
Check load before launching a batch, and treat a timeout observed under high
concurrency as unverified rather than red.

**Reserved words.** `doc/07_guide/quick_reference/syntax_quick_reference.md`
now lists all 124 lexer keywords, extracted from
`src/compiler_rust/parser/src/lexer/identifiers.rs`. The `pub` / `move` /
`examples` family is ONE defect class — a reserved token rejected at the USE
site. Its documentation half is closed
(`doc/08_tracking/bug/pub_reserved_identifier_undocumented_2026-08-10.md`); the
behavioural half (make the tokens contextual) stays OPEN. The previously-linked
generated `keyword_reference.md` never existed — do not cite it as a source.

## Binary SSpec (stacked reference) — planned surface (2026-08-18)

For binary/protocol/crypto/compression specs, the frozen design adds two
macro-level forms (no grammar change):

- `reference SomeType` — emits the default **vertically stacked multi-word**
  layout figure for a fixed-layout struct into the generated manual (global at
  file scope, local inside `describe`/`it`; deduped by resolved type identity;
  never a quoted string).
- `expect(actual).to_binary(expected)` — typed comparison reusing that exact
  layout; matching words stay compact, a mismatching bitfield word expands to
  the bit-level figure with the failing field named.

Semantics: `delta = (actual XOR expected) AND compare_mask`. Gray/don't-care
means `compare_mask = 0` under the current context; **reserved is NOT gray** —
`reserved_zero`/`reserved_one` fields are actively checked. One shared
comparator/evidence pipeline (`std.spec.binary` + `spipe_docgen.reference`);
do not write ad-hoc hex/bit diff helpers in specs.

Design/plan: `doc/05_design/infra/sspec/binary_reference_stacked_design.md`,
`doc/03_plan/infra/binary_runtime_hardening/plan.md`, feature wiki
`doc/00_llm_process/feature_expert/binary_runtime_hardening/skill.md`.

**What is implemented TODAY (use this, not the planned macros above):**
`src/lib/common/spec/evidence/format/binary_layout.spl` — `BinaryLayout`,
`compare_word` (mask-aware, exact reserved-overrides-dont_care precedence),
`stacked_rows`/`stacked_compare_rows`. Practical usage guide with verified
line-cited semantics, domain recipes (protocol/cipher/checksum/register), and
pitfalls (fixed 64-bit hex rendering, no endianness conversion in
`field_extract`): `doc/07_guide/infra/sspec/binary_sspec_usage.md`.

## Running spipe through a local LLM (caret + slang)

A local GGUF model can drive the spipe flow through caret's TUI agent loop
(bash/read/write tools). Two lanes:

- **In-process:** `--provider slang_local` with `SLANG_MODEL_ROOT=<model root>`; no server.
- **Server:** run `src/app/slang_server/main.spl -- --plaintext-development
  --models=<root> --port=8721 --n-ctx=32768`, then point caret at it with a
  config (`defaults: provider: slang`, `slang: base_url`, `model`).

Launch agents through the caret suite (`bin/cs`, inside tmux), one isolated
worktree per agent:

```
/launch caret:slang/<model> --config <agent>.sdn --workspace <worktree> --dangerously-allow-all
```

Rules for local models: give a SHORT brief (file:line, repro spec, expected
result, landing steps), for example `build/TASK.md` in the worktree. A 30B
model cannot digest this skill file, so do not tell it to read it. Never
`--dangerously-allow-all` without an isolated `--workspace`. Needs a current
seed (HTTP and the memory gate are broken on seeds older than 2026-11-12).

Full setup, caret suite commands and troubleshooting:
`doc/07_guide/app/llm/local_llm_slang_caret_setup.md`.

## Spec-writing rules that cost a session (2026-09-27)

Five process rules, each learned the expensive way during one day of Stage-2
admission work. They extend § "Reading the verdict", § "Source-text assertions
are not evidence" and § "Reproduce-first for bug-fix specs" — read those too.

1. **`outcome=ERROR ... executed=0` is a BROKEN spec, not a passing one.** Read
   `executed=N` and require N > 0 before believing any verdict. It happened
   three times in one day, once to a spec that "passed" review while asserting
   nothing: its `use core.lexer` import is unresolvable under `simple run`, so
   no example ever executed. Every `use core.lexer` spec under
   `test/01_unit/compiler/frontend/` (3 today:
   `lexer_dead_stream_forward_progress_spec.spl`,
   `lexer_indentation_eof_emits_token_spec.spl`,
   `lexer_if_condition_leading_and_continuation_spec.spl`) is vacuous under
   `simple run` for the same reason — the self-hosted lexer is
   `compiler.frontend.core.lexer`.
2. **A spec that shells out to a compiler must honour `SIMPLE_SPEC_COMPILER`
   (and `SIMPLE_SPEC_RUNTIME_PATH` for the runtime capsule).** `bin/simple` on
   this host is a stale 2026-09-19 seed; two correct fixes looked broken purely
   because their specs exercised `bin/simple` instead of the freshly built
   seed. `SIMPLE_BINARY` cannot carry the override: the runner pins it to the
   invoking candidate's own identity (`test_runner_single.spl` ~:305-327) and
   refuses a foreign value, which is why the spec-side selector is a separate
   allowlisted variable (`test_runner_client.spl` `_binary_override_vars`).
   Pattern: `compiler_binary()` in
   `test/01_unit/compiler/backend/text_predicate_argument_shapes_native_spec.spl`.
3. **A source-guard spec is legitimate — narrowly.** § "Source-text assertions
   are not evidence" still holds for system specs. The exception: when the
   behaviour lives on module-private functions a spec cannot import (a lexer
   accessor, a parser decorator subset), assert on the source text so the
   regression cannot come back silently, and say WHY in the spec header (which
   private function, why it is not importable). A source guard with no stated
   reason is the anti-pattern; one with the reason is a ratchet.
4. **Prove red-then-green, and report both.** Revert the fix (or stash it), run
   the spec, quote the failing values; re-apply, run, quote the pass. A spec
   never observed failing is not known to discriminate.
5. **Never read an exit status through a pipe.** `cmd | tail -5; echo $?`
   yields `tail`'s status — a documented false-green source in this repo (see
   § "Silent defaults" and the `check-c-runtime-compiles-push.shs` header).
   Redirect verbose output to a file, capture `rc=$?` on the very next line,
   then filter the file.

## Tracking DBs (`doc/08_tracking/`) & split-repo ownership

- **Bug DB (`doc/08_tracking/bug/`):** `bug_db.sdn` is **frozen legacy forever** (never append, edit, or prune rows there). Canonical mutable records are per-bug shards `doc/08_tracking/bug/db/<bug_id>.sdn`, each sealed with **exactly one** `*.xxh3_*.csm` sidecar (overrides matching legacy `id` on load per `src/lib/nogc_sync_mut/database/bug.spl`; canonical totals load `bug_db.sdn` + shard overrides so unsharded mono-only legacy rows are included). Always reseal edited shards via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<bug_id>.sdn`. Split-repo closures use `status=closed` + `bug_disposition=superseded` + immutable 40-hex GitHub blob URL (`https://github.com/ormastes/<dest_repo>/blob/<40-hex-sha>/doc/08_tracking/bug/db/<id>.sdn`), enforced fail-closed by `scripts/check/check-bug-close-evidence.shs`.
- **TODO DB (`doc/08_tracking/todo/todo_db.sdn`):** single `.xxh3_*.csm` sidecar (`sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn`). **Never renumber or delete numeric IDs** (preserves commit-log and `plan12` integrity); transferred items become `closed` tombstones with `todo_disposition=superseded` pointing to the destination repo's 40-hex blob URL.
- **Feature DB (`doc/08_tracking/feature/feature_db.sdn`):** frozen 27-col `features` table + 8 `feature_*` v2 side tables (`feature_classification`, `feature_scope_selectors`, `feature_affected_components`, `feature_acceptance`, `feature_effort`, `feature_acceptance_receipts`, `feature_disposition`, `feature_blockers`); currently **no** `.csm` sidecar. **Never renumber or delete feature IDs**; transferred features become `status=closed` with `external_system=github`, `external_id=<dest_repo>:<id>`, `external_url` + `feature_disposition=superseded` pointing to the destination repo's 40-hex blob URL.
- **Root-cause ownership (§6) & satellite repos:** compiler, toolchain, bootstrap seed, runtime, shared `src/lib/` stdlib, and `ormastes/simple`-owned P5 CI bugs/TODOs/features **stay in `ormastes/simple`** (cross-linked to product repos). Product-only records belong in their canonical satellite repo's `doc/08_tracking/` (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`).
- **Migration tool & gates:** `simple tracking migrate-repo --mode=<plan|export|supersede> --donor=<dir> --dest=<dir> --dest-repo=<owner/repo> [--dest-sha=<40-hex>] [--bugs=...] [--todos=...] [--features=...] [--date=YYYY-MM-DD] [--dry-run]`. Workflow: `plan` -> `export` -> review/merge satellite PR -> capture 40-hex SHA -> `supersede` in `ormastes/simple` -> `reseal-sdn-crc32.shs` -> record receipt (e.g. `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`) -> run `scripts/check/{check-sdn-crc32-sealed.shs,check-sdn-row-shape.shs,check-tracking-db-unique-ids.shs,check-bug-close-evidence.shs,check-bug-status-consistency.shs}` and `scripts/check/bug-db-shard.shs check`. Full guide: `doc/07_guide/infra/tracking/repo_split_db_migration.md`.
