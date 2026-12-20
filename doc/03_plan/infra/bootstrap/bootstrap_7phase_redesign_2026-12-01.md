# Bootstrap 7-phase redesign — plan (2026-12-01)

Status: PLAN ONLY (no script edits in this change). Branch `work/bootstrap-phase-split-20261201`.
Owner spec: one main entry + `phase1.shs..phase7.shs`; full bootstrap = P1→P5; default = P4→P5.
Receipt + admission semantics are kept unchanged (`src/app/build/targets/bootstrap_policy.spl`
`_bootstrap_stage_reason_allowed_v2`, `src/app/build/bootstrap_receipt_main.spl`,
`scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs`).

## 1. Findings (what exists today)

- `scripts/bootstrap/bootstrap-from-scratch.sh` (8061 lines) owns Stage 1 (seed) → Stage 2 (trust root,
  `--stop-after-stage2`, sole receipt-free lane) → Stage 3 (provenance-bound self-host, receipt
  `//bootstrap:stage3`, `--stop-after-stage3` / `--resume-stage3-from-admitted`) → Stage 4 (full CLI relink,
  `--full-cli`, `--resume-stage4-from-admitted`, managed `//bootstrap:stage4` receipt, `--stage4-dual-mode`,
  Stage 4c dynSMF opt-in) → deploy (`--deploy`, `--no-deploy-mcp`). 144 files in `scripts/` (154 including
  `.github/` and `config/`) reference it (`scripts/bootstrap/tests/*`, lib helpers). Its `bootstrap_native_build_main`
  (L3470-3499, call sites L7088-7089, L7145-7146) always passes `--mode one-binary` with every backend root:
  **no backend dynlib is built or loaded**.
- `scripts/bootstrap/build-phase3-phase4.shs` (+ `.sh`, `.bat` wrappers; PROTECTED by
  `scripts/check/check-protected-bootstrap-user-permission.shs`, label `allow-protected-bootstrap-change`)
  already describes P3 = host-static CPU backend only (`src/compositions/backends_host_only`, spy-debug when
  supported, L426-466), P4a = `simple-debug` + debug dynlibs + sanity gate, P4b = release + Stage-5 tools +
  release dynlibs; has `--compile-mode=shard|file`, `--needed-backends`, `--backend=llvm|cranelift`,
  `--with/--no-internal-linker-gate`. Today it is exercised only as a dry run. Reuse, do not rewrite.
- Backend contract: `scripts/bootstrap/phase-c-backend-commands.shs` (`bootstrap_phase_c_backend_valid`:
  `llvm|cranelift`; tool rows `compiler_cli_build`, `test_runner_build`, `mcp_build`, `lsp_build`).
  `scripts/bootstrap/lib/product-frontend-policy.shs` covers frontend worker fan-out + memory only.
- Cranelift lane: `--backend=cranelift` in both scripts; checks `scripts/check/check-cranelift-aot-aggregates.shs`,
  `check-cranelift-aot-aggregate-cross.shs`, `check-seed-stage2-differential.shs`, `check-native-interp-differential.shs`.
- Pure-Simple linker: only referenced as the **internal linker** mode (`SIMPLE_LINKER=internal`; identity keys
  `SIMPLE_LINKER{,_FLAVOR,_SCRIPT}` in `src/compiler/80.driver/cache/native_build_environment_identity.spl`,
  `src/app/cli/bootstrap_focused_native_build.spl`; gate flags `build-phase3-phase4.shs:45,85,498-504,702`).
  No implementation file was located under `src/compiler/80.driver` and no `slink`/`simple_linker` name exists;
  P7 is gated on confirming a pure-Simple link path (§7 Q5) and SKIPs until then.
- Host abstraction lib: `scripts/lib/host-executable.shs` (`simple_host_family`, `simple_exe_suffix`) exists;
  `scripts/lib/host.shs` is not yet on `release/1.0.0`. Coordination target for Batch 0 — phases consume
  `scripts/lib/host.shs` once Batch 0 lands, never duplicate it (§7 Q6).
- `scripts/check/check-gpu-provider-dynload-registry.shs` has no callers (P4 will own it).
- Essentials sources: Stage-5 tools `simple_test_runner, simple_build_runner, simple_mcp_server,
  simple_lsp_mcp_server` (`build-phase3-phase4.shs:737-740`, `doc/07_guide/tooling/phase3_phase4_shared_build.md:106`);
  essential apps devhub, caret suite, `postgres_mimic_server`, `simple_web_server`
  (`doc/07_guide/tooling/bootstrap_options.md` § "Essential applications after Stage 4",
  `scripts/check/check-bootstrap-essential-apps.shs:88-117`); `.mcp.json` + `.claude/rules/code-style.md`
  additionally list `t32_mcp_server`, `t32_lsp_mcp_server`, `spipe-mcp`, obsidian-lsp-mcp (separate package).

## 2. Phase table

| Phase | Script | Inputs | Outputs | Receipt / admission | Flags |
|---|---|---|---|---|---|
| main | `scripts/bootstrap/bootstrap.shs` (+ `.sh`/`.ps1`/`.cmd` thin launchers) | args, `config/bootstrap.sdn`, `config/host/<host>.sdn` | runs phase chain; `summary.sdn` | validates `--bootstrap-receipt` once (unchanged `bootstrap_planner_v2_reason_allowed`) and forwards | `--full` (P1→P5), default (P4→P5), `--from=N --to=N`, `--debug-only`, `--with-p6 --with-p7`, `--backend=`, `--build-mode=file|phased` (default file), `--jobs`, `--output`, `--dry-run`, `--path-check` |
| P1 seed | `phase1.shs` (+ `.sh`/`.ps1`/`.cmd` variants allowed) | cargo, LLVM 23 pin (`scripts/setup/llvm-toolchain-env.shs`), `src/compiler_rust`, `src/runtime` | `phase1-seed.env`, seed binary + runtime archive | receipt-free; same stop semantics as `--stop-after-seed` | `--cargo-features`, `--msvc|--mingw`, `--seed-dir`, `--fresh-cache` |
| P2 stage2 | `phase2.shs` | P1 seed, frozen source packet (`materialize-source-packet.shs`) | admitted Stage-2 trust root + Stage-2 compiler tests (`lib/verify-stage2-compiler-tests.shs`) + P2-tail provenance-bound Stage-3 self-host check (§7 Q1) | receipt-free for Stage 2 (today's "sole receipt-free lane"); publishes parent receipts (`publish-stage2-parent-receipts.shs`), optional `--produce-receipt=<typed-reason>` → `//bootstrap:stage3` at P2 tail | `--jobs`, `--refresh-source-cache=<dir>`, `--produce-receipt=` |
| P3 debug | `phase3.shs` (near-empty) | admitted P2 (or deployed compiler) | `simple-debug` (spy/xray where supported) via P4 | inherits P4's (Stage-3 provenance self-host check settled at P2 tail per §7 Q1) | passes `--debug-only` to P4; nothing else |
| P4 release compiler | `phase4.shs` | P2/P3 compiler, `src/compositions/backends_host_only`, backend roots | static `simple` (frontend + host CPU backend), `simple_test_runner`, lint (in-CLI, `lint_entry.spl`); backend dynlibs (§4); `check-gpu-provider-dynload-registry.shs` PASS; debug build when not from P3 **unless** a content-keyed debug build of the same source already exists (`native_build_cache_scope_key` identity) | typed receipt `//bootstrap:stage4` (today's managed receipt); P4a sanity gate `G-P4A-DYN-SPY-SANITY` moves inside P4 | `--debug-only`, `--release-only`, `--needed-backends=auto|all|none|csv`, `--backend=llvm|cranelift`, `--build-mode=file|phased`, `--link-mode=one-binary` (fixed for the CLI), `--jobs` |
| P5 essentials | `phase5.shs` | P4 release `simple` + dynlibs | executables of §3 into `<out>/essentials/`, `STATUS` (`ok|failed|not-built: <reason>`, per `phase-ladder-step.shs:18-24`); holds the authoritative backend-dynlib list (§4) with the common interface comment | `check-bootstrap-essential-apps.shs` + `check-bootstrap-essential-tools-smoke.shs`; no opt-out for the 4 Stage-5 tools; apps SKIP-with-reason only on missing external deps | `--only=<csv>`, `--skip-apps` (NOT allowed under `--full`) |
| P6 optional | `phase6.shs` | P4 inputs + `--backend=cranelift` | second `simple` built with cranelift; byte/behaviour comparison report (`check-seed-stage2-differential.shs`, `check-native-interp-differential.shs`) | advisory; SKIP reasons: cranelift backend not built/not admitted, no `check-cranelift-aot-aggregates.shs` prerequisite, host arch unsupported | `--with-p6` |
| P7 optional | `phase7.shs` | P4 objects | relink of `simple` with `SIMPLE_LINKER=internal`; compare with lld link (`--with-internal-linker-gate` logic from `build-phase3-phase4.shs:498-702`) | advisory; SKIP reasons: internal linker not supported for target format (COFF/Mach-O), lld missing, objects not retained (`--keep-artifacts` off) | `--with-p7` |

Rules for every phase: `.shs` only (P1 and main may add `.sh/.ps1/.cmd`); source `scripts/lib/host-executable.shs`
now and migrate to `scripts/lib/host.shs` once Batch 0 lands (§7 Q6); missing tool ⇒ `SKIP: <reason>` line +
non-zero-but-distinct exit (never PASS); one process per file is the default build (`--compile-mode=file`);
HIR/MIR phased only with `--build-mode=phased`.

## 3. Essentials list (P5)

Authoritative = union of the two cited lists (§7 Q3 settled: base list only); extra MCP servers in `.mcp.json` are excluded.

| Executable | Source | Entry / builder |
|---|---|---|
| `simple_test_runner` | Stage-5 tools (`build-phase3-phase4.shs:737`) | `src/app/test_runner_new` |
| `simple_build_runner` | Stage-5 tools (`:738`) | `src/app/build` |
| `simple_mcp_server` | Stage-5 tools (`:739`), `.mcp.json`, `code-style.md` | `scripts/bootstrap/bootstrap-mcp-build-deploy.shs` |
| `simple_lsp_mcp_server` | Stage-5 tools (`:740`), `.mcp.json` | LSP via MCP bridge |
| `devhub` | essential apps (`check-bootstrap-essential-apps.shs:88`) | `src/app/devhub/main.spl` |
| caret native closure + suite | essential apps (`:95-103`) | `scripts/check/check-llm-caret-native-closure.shs`, `scripts/check/check-caret-suite-bootstrap.shs` |
| `postgres_mimic_server` | essential apps (`:107`) | `scripts/check/build-postgres-mimic-server-native.shs` |
| `simple_web_server` | essential apps (`:115`) | `scripts/check/build-simple-web-server-native.shs` |

## 4. Backend dynlibs (list lives in `phase5.shs`, built in P4)

Static in the CLI: frontend + host CPU backend (`backends_host_only`). Dynlibs per host (from
`phase3_phase4_shared_build.md:148`): darwin `c,wasm,vulkan,opencl,metal,lean,lua,vhdl`; linux/windows
`c,wasm,vulkan,cuda,hip,opencl,lean,lua,vhdl`; bsd `c,wasm,vulkan,opencl,lean,lua,vhdl`; simpleos
`c,wasm,vulkan,lean,lua,vhdl`. `--needed-backends=auto` selects by host and excludes the static one.
Common interface (comment block in `phase5.shs`): one plugin ABI as loaded by `--backend-plugin=<file>`
and registered through the dynload registry (`check-gpu-provider-dynload-registry.shs`); every entry is
`name, host set, source root, artifact name <libsimple-backend-<name>-<os>-<cpu>.{so,dylib,dll}>`.
Design refs: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` §§9-10,
`doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` §§20-21.

## 5. Old → new mapping (compact)

| Old | New |
|---|---|
| `bootstrap-from-scratch.sh` | thin alias → `bootstrap.shs` while callers exist (144 in `scripts/`, 154 including `.github/` + `config/`); delete in the last PR after a zero-caller grep |
| `--full-bootstrap` / `--from-seed` / `--cold-bootstrap` | `--full` |
| `--stop-after-seed` / `--stop-after-stage2` / `--stop-after-stage3` | `--to=1` / `--to=2` / `--to=3` |
| `--skip-seed`, `--pure-simple` | default (P4→P5) |
| `--resume-stage3-from-admitted=` / `--resume-stage4-from-admitted=` / `--resume-managed-from-admitted=` | `--from=3 --output=` / `--from=4 --output=` / `--from=4 --output= --bootstrap-receipt=` |
| `--full-cli` | kept as alias of default `--to=5` during migration; deleted last |
| `--deploy`, `--no-deploy-mcp`, `--force-deploy-mcp`, `--no-mcp` | main `--deploy`; MCP deploy owned by P5 (`bootstrap-deploy-transaction.shs` unchanged) |
| `--bootstrap-receipt`, `--validate-bootstrap-receipt`, `--produce-stage3-receipt`, `--produce-managed-receipt` | unchanged names on main / P2 (`--produce-receipt=`) / P4 |
| `--backend`, `--jobs`, `--threads`, `--output`, `--keep-artifacts`, `--fail-fast`, `--strategy`, `--diagnostics*`, `--progress*`, `--max-rss-kib`, `--rss-cap-mode`, `--jobs-memory-policy` | pass-through to phases unchanged |
| `--stage4-dual-mode` / `--no-stage4-dual-mode` | P4 default (debug+release) / `--release-only` |
| `--arch --target --profile --release --clean-release --p2-bin --source-root --work-root --cache-root --cache-dir --build-root --hash-policy --identity-parent --cap-bound --cap-source --session-mode --timeout-seconds --event-file --evidence-dir --compiler --compiler-jobs --compiler-sha256 --diagnostic-child-compiler --incremental-unlimited --interval-ms --pid --phase --bindings-out --print-file-name --verbose --help --keep-going --seed --cargo-bin` | pass-through to the owning phase, no rename (exact owner enumerated in PR-B; `--phase` is subsumed by `--from/--to`) |
| `--mode=dynload|one-binary` | delete: CLI is always `one-binary`; backends are dynlibs |
| `--compile-mode=shard|file` | `--build-mode=phased|file`, default file |
| `--invalidate-cache=<phase>`, `--clean-rebuild`, `--fresh-cache`, `--refresh-stage2-source-cache` | `--invalidate=<N>`, `--clean`, (alias), P2 `--refresh-source-cache` |
| `--diagnostic-sweep`, `--diagnostic-root`, `--path-check`, `--simulate-host`, `progress-watch` | main (unchanged) |
| `--mingw`/`--msvc`/`--win-config` | P1 and P4 pass-through |
| `build-phase3-phase4.{shs,sh,bat}` | body becomes `phase4.shs` (+`phase3.shs` wrapper); old names = aliases until deleted |
| `stage4-tools-only.sh`, `stage4-tooling-matrix.shs`, `promote-stage4-local.shs` | `phase5.shs` |
| `bootstrap-windows.{sh,cmd}`, `publish-windows-stable-entrypoint.ps1` | `bootstrap.ps1`/`.cmd` launchers + `phase1.ps1` |
| `run-phase1-local.shs`, `bootstrap-phase1-authority.shs`, `bootstrap-seed-*.shs` | P1 helpers (keep, sourced) |
| `resume-stage2-from-cache.sh`, `requalify-stage2-*`, `bootstrap-qualify-stage2.shs`, `admit-*stage2*`, `publish-stage2-parent-receipts.shs`, `lib/verify-stage2-compiler-tests.shs` | P2 helpers (keep) |
| `resume-stage3-from-admitted.sh`, `p3-*.shs`, `check-stage3-*`, `stage3-native-host-link-policy.*`, `lib/stage3-*` | P2-tail / P4 helpers or delete per §7 Q1 (already deprecated in guide §6) |
| `resume-stage4-from-admitted.sh`, `bootstrap-phase4-grouped.shs`, `prepare-phase4-native-groups.shs`, `build-phase4-direct-product.shs`, `phase-c-*.shs` | P4 helpers (keep) |
| `*managed*`, `*provisional*`, `run-managed-from-admitted.shs`, `bootstrap-managed-phases.shs` | P4 scheduling helpers; delete those whose only caller was `bootstrap-from-scratch.sh` (per-file grep in the deletion PR) |
| `hello-sanity-*`, `run-native-sanity.shs`, `run-reviewed-*-sanity.shs`, `sanity-oracles/` | P4 sanity gate helpers (keep) |
| `bootstrap-mcp-build-deploy.shs`, `check-bootstrap-essential-apps.shs`, `check-bootstrap-essential-tools-smoke.shs` | P5 (keep) |
| `phase-ladder-*`, `cross-arch-bootstrap.shs`, `continue-macos-self-host-chain.shs`, `prepare-simpleos-ci-host.shs`, `run-{linux,freebsd}-phase2-tests.shs` | CI lanes; retarget to main entry, keep |
| `*.py`, `*.pl`, `*.pm`, `*.awk` under `scripts/bootstrap/` | out of scope here; already covered by the ".py only before p2" rule — list in deletion PR only if orphaned |
| `scripts/bootstrap/tests/*` | rewrite the receipt/preflight tests against `bootstrap.shs`; delete the `bootstrap-from-scratch.sh`-only ones with it |
| `lib/*` | keep; `host-bootstrap-settings.shs`, `tree-rss-policy.shs`, `product-frontend-policy.shs`, `admit-stage2-toolchain-env.shs` sourced by the phases |

## 6. Migration order and PR breakdown

1. PR-A: this plan. 2. PR-B: `bootstrap.shs` + `phase1.shs` + `phase2.shs` wrapping existing bodies (no
behaviour change; receipts untouched); `bootstrap-from-scratch.sh` untouched. 3. PR-C: `phase4.shs` from
`build-phase3-phase4.shs` (dynlib build real, dynload registry check wired, content-keyed debug skip,
`--build-mode`), `phase3.shs` wrapper; needs `allow-protected-bootstrap-change` and adds `phase3/4/5.shs` to the
protected set. 4. PR-D: `phase5.shs` (essentials + dynlib list + STATUS). 5. PR-E: `phase6.shs`, `phase7.shs`
(SKIP-with-reason first, real comparison second). 6. PR-F: `bootstrap-from-scratch.sh` → alias; retarget the
144 `scripts/` callers (154 including `.github/` + `config/`) and CI lanes; `--full-cli` alias. 7. PR-G: prove new path end to end on linux + windows (receipt
chain, essentials STATUS all ok) — only then PR-H: delete aliases/old scripts/flags after per-file zero-caller
grep, update `scripts/check/check-bootstrap-unified-scripts-contract.shs` and `fast-verify-bootstrap-scripts.shs`.

Docs to update (PR-F/H): `doc/07_guide/tooling/bootstrap_options.md`, `phase3_phase4_shared_build.md`,
`bootstrap_phase_verification.md`, `.claude/rules/bootstrap.md`, `CLAUDE.md`, `.claude/rules/commands.md`,
`.codex/skills/bootstrap/SKILL.md` (no `.claude/skills/bootstrap` exists — create or point to codex one),
`doc/00_llm_process/feature_expert/{minimal_bootstrap_configuration_composed_dynamic_architecture,
freebsd_qemu_bootstrap,linux_riscv64_qemu_bootstrap}/skill.md`, `layer_expert/{bootstrap,compiler_driver,
driver_cache}/skill.md`, `doc/glossary.md` (Stage N → Phase N), `doc/07_guide/infra/release_full_bootstrap.md`.

## 7. Settled decisions and remaining open questions

### Settled (owner answers, 2026-12-01)

1. **Q1 — Stage 3 placement (settled: P2 tail, keeping `//bootstrap:stage3`).** The provenance-bound Stage-3
   self-host compile goes at the **P2 tail** (Option A: P2 admits Stage 2, then rebuilds itself once), keeping
   the `//bootstrap:stage3` receipt target name and `_bootstrap_stage_reason_allowed_v2` /
   `bootstrap_planner_v2_reason_allowed` allow-list.
2. **Q3 — P5 essentials scope (settled: §3 base list only).** P5 essentials = the base list in §3 only (the 4
   Stage-5 tools + `devhub`, `caret`, `postgres_mimic_server`, `simple_web_server`). `t32_mcp_server`,
   `t32_lsp_mcp_server`, `spipe-mcp`, and `obsidian-lsp-mcp` are excluded.
3. **Q5 — P7 internal linker (settled: SKIP + todo).** `phase7.shs` reports `SKIP` until an internal pure-Simple
   linker exists; file a todo row to locate or build it (no `slink`/`simple_linker` implementation was found under
   `src/compiler/80.driver`, and P7 SKIPs on COFF/Mach-O if ELF-only).
4. **Q6 — Host lib (settled: `scripts/lib/host.shs` once Batch 0 lands).** Phases use
   `scripts/lib/host-executable.shs` now and switch to consuming `scripts/lib/host.shs` once Batch 0 lands
   (never duplicate host detection).

### Open (conservative defaults in effect until answered)

- **Q2 — Protected-script policy:** Do `phase3/4/5.shs` join the protected set (recommended), or is only
  `build-phase3-phase4.shs` protected until deleted? *Conservative default:* `phase3/4/5.shs` carry the same
  `PROTECTED BOOTSTRAP SCRIPT` banner and `allow-protected-bootstrap-change` guard as the existing bootstrap
  scripts.
- **Q4 — Content-keyed debug-skip key:** Reuse `native_build_cache_scope_key` producer identity, or source-tree
  digest only? *Conservative default:* the debug-skip key uses the source-tree content digest plus the compiler
  identity (`native_build_cache_scope_key` producer identity).
