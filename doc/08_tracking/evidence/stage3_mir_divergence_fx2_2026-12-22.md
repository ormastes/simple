# stage-3 MIR divergence — fx1 leads refuted, true trigger isolated (2026-12-22, lane fx2)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_repro_2026-12-22.md` (fx1).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Both fx1 leads are refuted by direct experiment

### 1a. "P3a's parser-stage HIR omits the authored locator strings" — FALSE

Byte inspection of the two cache artifacts named in the fx1 doc
(`C:/Users/User/.cache/simple/v1/projects/7dcf7beb…/native-build/v1/default/hir/`):

- `16800220…d22.parser-v5.hir` (7812 B, self-labelled `frontend-exe=9361e103…` = P3a)
  contains **8** `repro.spl#…` locator tokens, a **superset** of S2's six:
  all six S2 strings (`…#Sock`, `…#Sock::is_valid`, `…#Sock::set_fd`, `…#main`,
  `…#repro.Sock::is_valid`, `…#repro.Sock::set_fd`) plus two extra
  `D:/wb/build/fx1-repro/build/scv/snapshots/…/src/repro.spl#is_valid` / `#set_fd`.
- `08b5bef9…297.parser-v5.hir` (7018 B, `frontend-exe=5adc779e…` = S2) contains the
  same six. `comm` on the sorted string pools: nothing is S2-only; the two bare
  `#is_valid`/`#set_fd` rows are P3a-only.

The size delta (7812 vs 7018) is P3a repeating bare display names more often
(21×`Sock` vs 11×, 10×`is_valid` vs 6×), not a missing locator table.

### 1b. "P3a linked with a stale generated CLI surface" — environmental red herring

The gate is a *runtime workspace check* (`cli_surface_generated_sources_current_v1`,
src/app/cli/help_surface_inventory.spl:91-129): it hashes the four CLI source files
**relative to the current working directory** and compares them to constants baked
into `help_surface_generated_data.spl`. Reproduced 2026-12-22 ~15:20 KST:

- `phase3-a/simple.exe --help` from an empty dir → normal help (source-free
  installed binary admits by payload hash; `present==0 → true`).
- `phase3-a/simple.exe --help` from `/d/wb` (full checkout whose CLI sources match
  the baked constants) → normal help.

The fx1 observation happened because P3a was invoked from a checkout whose
`src/app/cli/**` bytes differ from the snapshot's (the October `/d/dev/simple`
worktree). The gate fired exactly as designed; it is not link-hygiene evidence and
the locator emission does not ride the CLI surface.

## 2. True minimal trigger (controlled toggle)

P3a binary (`/d/wb/build/phased-selfhost/phase3-a/simple.exe`, sha256 9361e103…),
env per diagnosis_06 (`/c/msys64/clang64/bin` first on PATH,
`SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64`).

| setup | result |
|---|---|
| fx1's 14-line repro, **non-git** scratch dir | MIR **passes** (fails only at final native link: no `src/runtime/runtime.c` — environmental, post-MIR) |
| byte-identical repro, **git-initialized** scratch dir (fresh `git init` + commit, e.g. `/d/wb/build/fx2-git`, `/d/wb/build/gitsimple`) | **2× `field 'fd' on erased generic value 'Sock'`** at repro.spl:6:9 and :9:9 |
| absolute `--source D:/…` in a non-git dir | passes |
| git dir, `SIMPLE_HIR_CACHE=0` (cache fully bypassed) | still fails → not a cache artifact |

Mechanism of the toggle: with a git-admitted root the SCV inventory admits the
sources and native-build compiles from the **SCV snapshot materialization**
(`build/scv/snapshots/scv-revision-v2-<digest>/src/repro.spl`); without admission
(`SCV-E-ADMISSION: source-inventory-root-not-git`) it compiles from the source
tree directly. `diff src/repro.spl build/scv/snapshots/*/src/repro.spl` = identical.
So the defect is triggered by the **snapshot-path module identity**, i.e. it fires
for every real bootstrap build (all of /d/wb's P3a/P3b compiles go through SCV
snapshots), matching the P3b failure set.

Corollary that explains fx1's confusion: the project cache namespace
(`…/projects/7dcf7beb…`) is shared across scratch dirs, and an adopted artifact can
carry another directory's snapshot paths in its spans (`[hir-cache] adopted=1`,
spans pointing at `D:/wb/build/fx1-repro/…` while running in another dir). Cosmetic
for diagnosis; the failure reproduces with the cache fully off.

## 3. What actually diverges

Under P3a + snapshot path, method `self` is typed `HirTypeKind.TypeParam("Sock")`
instead of `Named(Sock)` — the MIR fail-closed guard at
src/compiler/50.mir/_MirLowering/function_lowering.spl:3066-3069 then fires
correctly. This is NOT a missing registry: `SIMPLE_MIR_INVENTORY_DUMP` under the
failing run shows **all three** `struct_field_order` / `class_type_names` tiers
present (`<abs-snapshot-path>::Sock`, `Sock`, `repro.Sock`); resolution never
reaches them because `expr_type_symbol` (function_lowering.spl:3113-3127) only
accepts `Named`.

Corroborating artifact signature: P3a's parser-stage pool has extra rows
`<abs-snapshot-path>#is_valid` / `#set_fd` (bare method names) that S2's pool lacks.
A bare-name method row appears when `lower_function` never applied the
owner-qualified name — that branch
(src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl:124-129) requires
`current_method_self_type` to match `Named(owner, _)`. So at method-define time
P3a's `current_method_self_type` is already not `Named`: the divergence originates
in the impl-header/self-typing path (`lower_impl`,
src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl:336-455 →
`lower_type(impl_.type_)`), executed differently by the stage-2-compiled binary
only when the module identity is an SCV snapshot path. `lower_type`'s own
unresolved/forward-declare arms were ruled out: `SIMPLE_HIR_UNRESOLVED_TYPE_TRACE=1`
prints nothing and no `unresolved type` error is emitted; relocation
(`nominal_type_relocation.spl`) never synthesizes `TypeParam`; the five frontend
files in this path are byte-identical between pinned stage-2 commit `0c4426e055c0`
and current `release/1.0.0` HEAD (`git diff` empty) — the defect is still live in
the source tree.

Working hypothesis for the next lane: a stage-2 codegen/self-host execution
divergence in the impl-owner resolution keyed on the snapshot module identity
(candidate region: `lookup_qualified_type_raw(self.module_filename, owner)` /
`hir_symbol_owner_module` on the long `scv-revision-v2-<64hex>` path, whose
numeric/digest segments the owner normalizer strips — the artifact shows three
coexisting owner spellings: `repro`, `repro.spl`, and the absolute snapshot path).

## 4. Fix status / rebuild recipe

No source fix landed in this lane: the mis-executing construct is inside the
stage-2-produced P3a binary and could not be pinpointed to a single source line
within budget (no rebuild of P3a possible in-lane). Next lane:

1. Instrument the impl-header path (lower_impl / lower_type Named resolution) with
   an env-gated eprint of `impl_.type_.kind` + `current_method_self_type.kind`,
   rebuild P2+P3a (~5 h), rerun the 14-line repro from a git-init'd scratch dir
   (toggle recipe in §2) — expect `TypeParam` where S2 printed `Named`.
2. Alternatively bisect the trigger first (cheaper): vary the snapshot path shape
   (digest length, numeric segments, `/scv/` presence) and the impl form
   (methods inside `class` body vs separate `impl`) under the existing P3a binary.
3. Then rebuild P3a from the fixed stage-2 and re-run P3b per row 919/wb8
   (do NOT clean /d/wb; keep diagnosis_05/06 env exports).

Repro artifacts: `/d/wb/build/fx2-git` (git-init'd, fails),
`/d/wb/build/fx2-probe/h` (same bytes, non-git, passes),
`/d/wb/build/fx2-mir-inventory-p3a.txt` (registry dump), P3a trace
`/d/wb/build/fx2-p3a-trace.log`. Original fx1-repro artifacts (both parser-v5
HIR caches) backed up at `/d/wb/build/fx2-cache-backup/`.
