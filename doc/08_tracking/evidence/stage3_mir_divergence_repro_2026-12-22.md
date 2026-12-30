# stage-3 MIR divergence — minimal repro + frontend-localization (2026-12-22, lane fx1)

> **2026-12-22 fx2 annotation (append-only correction):** the locator-string
> localization in §4-§6 of this doc is refuted by byte-level re-inspection —
> P3a's 7812-byte parser-v5 artifact contains ALL six locator strings (it is a
> superset of S2's pool), and the "stale generated CLI surface" is the runtime
> CWD workspace-hash gate, not link hygiene. The true trigger is the SCV
> snapshot compile path. See
> `doc/08_tracking/evidence/stage3_mir_divergence_fx2_2026-12-22.md` before
> using this doc's fix-lane recipe.

Extends `doc/08_tracking/evidence/win_bootstrap_2026-12-22g/diagnosis_09_p3b_mir_erased_generic_record_identity.md`
(merged diagnosis_09, PR #19526). Bug record:
`doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Minimal repro (14 lines)

```spl
pub class Sock:
    fd: i64

impl Sock:
    pub fn is_valid() -> bool:
        self.fd >= 0

    pub fn set_fd(v: i64):
        self.fd = v

fn main():
    val s = Sock(fd: 3)
    if s.is_valid():
        s.set_fd(-1)
```

Any class with a field accessed via `self` in a method triggers it under P3a.
The live 67-error/7-file set (cancellation.spl, tcp_socket.spl,
observation_v4.spl, task.spl, sffi/io.spl, external_text.spl,
process_ops.spl) is the same construct at scale; the other ~1740
"failed" modules are the cascade from unsealed MIR shard ledgers
(diagnosis_09 §"Exact failure").

## 2. Repro method (exact commands)

Scratch repo: `/d/wb/build/fx1-repro` (own git repo, LF-normalized,
`scripts/check/check-repo-hygiene.shs` stub exiting 0 — the hygiene gate is
`simple check`-only and irrelevant to native-build). Required env:

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
export PYTHONUTF8=1 LC_ALL=C.UTF-8
```

(`stage2-admitted/simple.exe` exits silent 127 without the msys64 clang64
dir on PATH — needs `libLLVM-23.dll`; this is the diagnosis_06 finding and
matches the stage2-command.transcript PATH.)

Command (both binaries, byte-identical source, fresh caches
`SIMPLE_HIR_CACHE=0` also tried — not a cache artifact):

```sh
simple.exe native-build --source src --entry src/repro.spl -o build/repro.exe --no-progress
```

## 3. Before/after contrast (the evidence)

| binary | role | result |
|---|---|---|
| `phase3-a/simple.exe` (sha256 `9361e103…251e0`, P3a) | stage-3, produced by stage-2 | **MIR lowering fails**: `field 'fd' on erased generic value 'Sock': no record identity could be inferred at this call site` at repro.spl:6:9 and :9:9 (2 errors) |
| `…/stage2-admitted/simple.exe` (sha256 `5adc779e…fcbc`, S2) | stage-2 admitted (producer lineage) | MIR lowering **passes** (`[mir] 1/1`, `[codegen] 1/1`); fails only at final native link because the scratch repo has no `src/runtime/runtime.c` — environmental, post-MIR |

`SIMPLE_MIR_FIELD_TRACE=1` under P3a prints
`[field-idx-fallback0] field=fd base_local=… in_svs=false` for both `self`
locals — every resolution tier missed. Under S2 the fallback trace is absent
(an earlier tier resolved the field).

## 4. Localisation — the divergence is UPSTREAM of MIR, in the frontend

Both runs store a parser-stage HIR cache artifact (content-addressed,
self-labelled with the producing `frontend-exe` hash):

| artifact | producer | size |
|---|---|---|
| `…/hir/16800220…d22.parser-v5.hir` | P3a (`frontend-exe=9361e103…`) | 7812 B |
| `…/hir/08b5bef9…297.parser-v5.hir` | S2 (`frontend-exe=5adc779e…`) | 7018 B |

Same 14-line source, same SCV snapshot, same env → **two different HIR
artifacts**. S2's flat-pool contains six authored locator-identity strings
(`<source-path>#Sock`, `…#Sock::is_valid`, `…#Sock::set_fd`, `…#main`,
`…#repro.Sock::is_valid`, `…#repro.Sock::set_fd`); P3a's pool contains **none**
of them (it repeats bare display names instead). Everything else in the pool
(matches on `class:Sock`, `function:main`, `repro.Sock::is_valid`, spans) is
shared.

So the P3a binary, executing the compiler frontend on identical input, drops
the authored per-symbol locator-identity strings that the stage-2-admitted
binary emits. That missing identity is what starves the MIR field-resolution
tiers downstream:

- `resolve_field_index` (src/compiler/50.mir/_MirLowering/function_lowering.spl)
  resolves `self.fd` via, in order: `struct_value_syms` value provenance →
  module-qualified layout key (`composite_layout_key` / `mir_class_identity_raw`)
  → bare-name `struct_field_order` tier → fail-closed guards.
- `expr_type_symbol` only matches `Named(symbol, _)`; an erased/TypeParam-typed
  receiver never reaches the type tiers, so resolution hinges on the
  name/identity-keyed maps above.
- With the authored identity absent from the frontend output, every tier
  misses and the last guard fires:
  `find_local_hir_type(base)` is `TypeParam("Sock")` →
  `error_fatal("field 'fd' on erased generic value 'Sock': no record identity could be inferred at this call site")`.

The 7 failing files are exactly those whose erased-generic (class-receiver)
field accesses depend on that authored identity; the fail-closed guard is
doing its job — the input identity is genuinely missing.

## 5. Source-revision control (rules out "different source" as the cause)

- S2 was built from pinned commit `0c4426e055c0` (2026-12-22 03:15, PR
  #19272); snapshot `scv-revision-v2-40902a…` is the tree P3a was built from
  and recompiles.
- Frontend sources are **byte-identical** between the two trees: all of
  `src/compiler/10.frontend/**` and `src/compiler/20.hir/**` compare equal
  (only 43 compiler files differ overall, and those are `50.mir` lowering
  internals, `80.driver/scv/pack_v2.spl`, docs/linker scripts/.sdn schemas —
  none in the frontend/HIR-emitter path).
- PR #19301 ("authored locator ids") is **not** an ancestor of the pinned
  commit, so the locator strings are pre-existing behavior of this source,
  not a new feature only S2 knows about.

Conclusion: same frontend source, same input, two binaries from the same
lineage → different emitted identity. This is a stage-2 codegen/self-host
execution divergence in the frontend's locator-authorship path (or a
frontend path whose behavior depends on self-hosted execution state), not a
MIR-lowering source bug and not the diagnosis_07 tool-probe transient.

Corroborating anomaly of the P3a binary: `phase3-a/simple.exe --help` prints
`Core commands unavailable: generated CLI surface is stale.` — P3a was
linked with a stale generated-code surface; if the locator authorship rides
a generated table, that staleness is the likely mechanical root, and the
stage-2 build hygiene (generated-surface freshness at link time) is where to
fix.

## 6. Fix status

Not fixed in this lane (bug is not evident as a source-level one-liner; the
mis-executing code is in the stage-2-produced binary). Next steps for the
fix lane:

1. In the stage-2 (0c4426e0) tree, find the locator-string emitter: the
   strings are `<hir-module-source-path>#<qualified-symbol-name>` and live in
   the parser-stage HIR flat pool (candidates: symbol identity authorship in
   `20.hir` surface/codec code — frontend sources are identical between the
   trees, so any genuine source bug would have to reproduce under S2 too,
   which it does not).
2. Check the generated-surface freshness gate that allowed P3a to link with a
   stale CLI surface; the same staleness plausibly dropped the locator table.
3. Rebuild P3a from the fixed/hygienic stage-2, re-run P3b (do NOT clean
   /d/wb; keep diagnosis_05/06 env exports).

## 7. Repro artifacts

- Scratch repo with the 14-line repro: `/d/wb/build/fx1-repro` (git init'd,
  LF, hygiene stub). Re-run command in §2.
- HIR artifacts: `C:/Users/User/.cache/simple/v1/projects/7dcf7beb22f3…5941/native-build/v1/default/hir/{16800220…d22,08b5bef9…297}.parser-v5.hir`
  (producers self-labelled in the header line: `frontend-exe=9361e103…` /
  `frontend-exe=5adc779e…`).
