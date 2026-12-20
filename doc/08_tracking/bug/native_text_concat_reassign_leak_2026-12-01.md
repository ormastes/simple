# Native `out = out + x` keeps every intermediate text resident (quadratic builder memory)

**Status (2026-12-04):** class fix in default MIR lowering (source, MIR-verified; native RSS pending rebuild):
`text_accum_release_v1` frees the replaced value of a proven-unique text accumulator at each
self-append; see `native_text_concat_reassign_leak_2026-12-04.md`. The "drop-on-reassign is
unsound" analysis below still holds for the general case; the 12-04 fix is the proven-unique subset.
**Earlier status:** MITIGATED IN COMPILER PASS (OPT-IN / PENDING NATIVE REBUILD). `StringBuilderOpt`
(`src/compiler/60.mir_opt/mir_opt/string_builder_opt.spl`) is extended to rewrite
left-associative `rt_strcat_tagged` chains (`out = out + row + "\n"`,
`out = out + a + b + c`) in addition to 2-instruction append pairs, gated behind
`SIMPLE_MIR_STRING_BUILDER_OPT=1` until native bootstrap rebuild and native RSS
acceptance are completed. Two hot instances on the test path are also converted
to push+join; see "Mitigation landed".
**Filed:** 2026-12-01
**Tracking:** TODO 510 (P4 test child memory). PR #13323 fixed the compiler-side instance
in `ast_coverage_inventory.spl`.
**Area:** MIR text `+` lowering (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`,
`bin_is_str_concat` -> `rt_strcat_tagged`), and the C runtime string model
(`src/runtime/runtime_native.c`).

## Symptom

In natively compiled Simple, a loop of the form

```simple
var out = ""
while i < n:
    out = out + row + "\n"
```

never frees the replaced value of `out`. Each iteration allocates a new
`len(out)+len(row)` string, and the old one stays live until process exit (or
until the end of the enclosing driver transient scope). Memory is the sum of all
prefixes, so it is O(n^2) in output bytes.

## Evidence (2026-12-01)

Stage 2 compiler `/home/yoon/dev/p3p3-lane-20261128/s2/simple`
(sha256 `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0`,
`SIMPLE_BOOTSTRAP=1 native-build`, aarch64). Each run was capped with
`systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0`, and peak RSS
was taken from `/usr/bin/time -f %M`.

Repro: `build()` appends 8,000 rows of ~107 bytes with `out = out + row + "\n"`.

| Binary | Output | Peak RSS | Wall |
|---|---|---|---|
| concat repro (sha256 `e6ae58bfc0a55911…`) | `len=862890` | 6,765,080 KB (6.45 GiB) | 5.17 s |

Disassembly of the compiled `build` function (`objdump -d`, `bl` targets):
4 x `rt_strcat_tagged`, 4 x `rt_string_new_literal`, 1 x
`rt_raw_i64_to_string`, 1 x `rt_interp_cstr`, and **no free/release call of
any kind**.

## Why the intermediates are not freed (root cause)

1. **Lowering.** Text `+` becomes `Call rt_strcat_tagged(left, right)` in MIR
   (`expr_dispatch.spl`, the `bin_is_str_concat` branch). `out = ...` then
   becomes a plain `Copy`/`Move` into the local. Nothing is emitted for the
   value being overwritten.
2. **Runtime.** `rt_strcat_tagged` calls `rt_core_concat_bytes_v1`, which
   allocates a fresh `RtCoreString` every time and registers it
   (`rt_core_register_string`). It never reuses or frees an operand.
3. **No ownership signal.** `RtCoreString` is `kind / reserved / len / data`.
   It has no refcount and no capacity, and a `RuntimeValue` is a Copy `i64`.
   The only reclamation paths are:
   - `rt_string_free`, which is registry-checked but trusts the caller to own
     the only reference (see its comment in `runtime_native.c`);
   - transient-scope teardown. Only the compiler driver
     (`src/compiler/80.driver/*`) and `src/runtime/simple_core/core_memory.spl`
     reference transient scopes (unbounded grep, 2026-12-01);
   - `rt_array_free_deep`.

   User code and stdlib code compiled natively never call any of these on
   reassignment.
4. **`Drop` is a no-op.** MIR has `Drop(local)`, but the self-hosted MIR emits
   it only for resource-owned (`iso`) locals (`emit_pending_resource_drops`,
   `mir_lowering_stmts.spl`). Both backends then lower it to nothing:
   `core_codegen.spl` `case Drop(_): ()`, and
   `native/isel_x86_64.spl` `case Drop(_)`, also a deliberate no-op. A
   `var text` is not resource-owned, so it is not even marked.

Under the owner's no-GC rule (unique owner plus short borrow by default: `&T`
unique owning, `*T` refcounted shared), `out` would be a unique owner, and
reassigning it would drop the old value.
That model is not implemented for `text` locals in the native lane. Values are
copied freely, so the compiler cannot tell `out` from an alias of it.

## Why drop-on-reassign is not the smallest *correct* fix

Freeing the old value at `out = <new>` is a use-after-free whenever another
binding still holds it. Two examples:

```simple
val a = out
out = out + x
print a
```

```simple
list.push(out)
out = out + x
```

`rt_string_free`'s registry check stops a double free, not a live alias. So a
drop needs a proof that the old value of `out` was never copied out. That proof
needs the same no-escape analysis as a builder rewrite, and once it exists the
builder rewrite is strictly better: O(n) bytes copied instead of O(n^2), with
no free at all. A general drop-on-reassign is a compiler-wide ownership change
(liveness plus alias tracking for Copy text values) and is out of scope for a
targeted fix.

## Proposed change (exact)

Port the Rust seed's MIR pass `src/compiler_rust/compiler/src/mir/string_accum.rs`
to a pure-Simple twin, `src/compiler/60.mir_opt/mir_opt/string_accum.spl`.
Invoke it at the end of module MIR lowering, the way the seed does from inside
lowering (`lowering_core.rs:2594`) rather than from the optional opt pipeline. It
runs on every function and is and disabled by
`SIMPLE_NO_STRING_BUILDER=1` like the seed. It must run at the default
bootstrap opt level, or it fixes nothing.

Expected shape. This is inferred from the self-hosted MIR instruction set
(`Copy`/`Move` locals, no `LocalAddr`); no MIR was dumped for this record.
Match, inside a natural loop (back edge to a dominating header, a single
preheader ending in `Jump`):

```text
t0 = Copy L                          # read of the accumulator
c1 = Call rt_strcat_tagged(t0, x1)   # accumulator is args[0]
c2 = Call rt_strcat_tagged(c1, x2)   # optional left-assoc chain, ck used only by c(k+1)
L  = Copy/Move ck                    # single write of L in the loop
```

Bail (leave the loop unchanged) unless **every** one of these holds:

- exactly one such site exists, and `L` has exactly one read and one write in
  the loop, both belonging to it;
- `t0` and every `ck` have exactly one use;
- no `ClosureCreate`, interpreter call, `InlineAsm`, indirect call, `Return` or
  address-of `L` appears in the loop;
- `L` is not a captured, global or parameter-by-reference slot.

Inferred from its rule 5 (the concat result may be used only by the store),
the seed's pass does not match chains, so `out = out + row + "\n"`, the
exact shape in #13323, is not rewritten even by the seed. The twin must accept
the left-assoc chain: push `x1..xk` in order.

Rewrite:

- In the preheader: `h = rt_string_builder_new()`, then
  `rt_string_builder_push(h, L)`.
- Replace the site with `rt_string_builder_push(h, x1) .. (h, xk)`.
- Split every exit edge and add `L = rt_string_builder_finish(h)`.

The externs already exist in both runtimes: `rt_string_builder_*` is defined in
`runtime_native.c` (36 references) and in the Rust
`runtime/src/value/string_builder.rs`, so the rt dual-implementation ratchet is not touched.

Negative cases the pass must leave alone. Each needs a native red/green
fixture:

1. `val a = out` in the loop body, with `print a` after the loop. This is a
   second read, so the pass bails.
2. `out = x + out` (prepend). The accumulator is not `args[0]`, so the pass
   bails.
3. `list.push(out)` in the loop. This is a second read, so the pass bails.
4. A closure in the loop that captures `out`. The pass bails.
5. An early `return out` inside the loop. The pass bails.
6. A loop that runs zero times. The seed push must make the result equal the
   initial `out`.

Acceptance:

- the 8,000-row repro above drops from 6.45 GiB to under 50 MB;
- output is byte-identical (`len=862890`);
- all six negative fixtures print the same bytes as with
  `SIMPLE_NO_STRING_BUILDER=1`.

**Why not in this change:** the pass changes `src/compiler/**`, so it only takes
effect in a compiler rebuilt from that tree. The only Stage 2 binary available
is the 2026-11-28 hand-lane `s2/simple`. A Stage 2 rebuild is a multi-hour,
host-heavy bootstrap run on this shared box. Pushing an unverified MIR pass
would trade a memory bug for a possible miscompile.

## Chain-rewrite fix landed (2026-12-02)

`src/compiler/60.mir_opt/mir_opt/string_builder_opt.spl` (`StringBuilderOpt`)
already handled 2-instruction pairs (`tmp = rt_strcat_tagged(s, x); s = tmp`)
under `SIMPLE_MIR_STRING_BUILDER_OPT=1`. It is now extended to match and
rewrite arbitrary single-block left-associative `rt_strcat_tagged` chains
rooted at `s`:

- `sb_match_concat_chain` matches `c1 = rt_strcat_tagged(Copy/Move(s), x1);
  [c2 = rt_strcat_tagged(Copy/Move(c1), x2); ...] s = Copy/Move(ck)` within a
  single basic block, allowing interleaved suffix evaluation instructions (such
  as `Const "\n"` or sub-expression concats `(a + b)`) and lowering-emitted
  `rt_string_free(cj)` drops of already-consumed intermediate chain temps.
- `chain_is_safe` / `chain_is_private` enforce that every `c1..ck` is written
  only once at its concat step, read only once by the next concat step or final
  copy-back, optionally freed once after consumption with an unused free dest,
  and mentioned nowhere else in the function or terminators; no suffix `x1..xk`
  may mention `s` or any `c1..ck`; and all existing loop safety checks
  (`sb_local_is_str`, unique single-Goto preheader, exit dominance, no other
  refs to `s` in loop, safe terminators) remain enforced.
- `apply` rewrites each matched chain step in-place to
  `rt_string_builder_push(sb, xj)` in exact left-to-right order, drops the
  eliminated `rt_string_free(cj)` calls and final copy-back, and keeps
  intervening suffix computations and suffix `rt_string_free(xj)` drops intact.
- Verified in `--mode=interpreter` on seed `f43f68c218e`:
  - `test/01_unit/compiler/60.mir_opt/string_builder_opt_spec.spl`: 18/18 passed
    (including hand-built 2-op/3-op chains, `MirLowering`-lowered
    `out = out + row + "\n"`, `out = out + row + (a + b)`, `out = out + a + b + c`,
    and negative bailout cases for intermediate escapes, suffix references to
    `s`/`c1`, non-chain `s` mutations, unsafe frees, prepends, and cross-block chains).
  - `test/01_unit/compiler/60.mir_opt/string_builder_append_behavior_spec.spl`: 3/3 passed.
  - `test/01_unit/compiler/hir/string_builder_owner_collision_spec.spl`: 2/2 passed.
- Remaining follow-up: `SIMPLE_MIR_STRING_BUILDER_OPT=1` remains opt-in in
  `string_builder_opt.spl` (`60.mir_opt` pipeline); native bootstrap rebuild and
  native RSS measurement on the 8,000-row repro remain required before
  enabling by default.

## Mitigation landed with this record

These test-runner parent builders had the same shape. They are reached only on
these lanes:

- the MC/DC extractor (`test_runner_execute.spl:1637`, `mcdc_enabled`) runs
  whenever MC/DC is on, and the runner exports `SIMPLE_MCDC_MODE=on` (see
  #13323);
- the coverage extractors and strippers run when `options.coverage` is set.

The default lane's `make_result_from_output`,
`test_runner_extract_mcdc_evidence_v1` and `strip_ansi` were checked and have
no self-concat builder. `strip_ansi` returns ESC-free lines unchanged. They now
push lines and join once, byte-identically. Blank lines before the first kept
line are still dropped, and every later line is kept.

- `src/lib/nogc_sync_mut/test_runner/test_executor_parsing.spl`:
  - `extract_compiler_coverage_manifest_sdn`;
  - `extract_compiler_mcdc_obligation_manifest`. This is the parent-side
    reader of the ~1 MB MC/DC manifest that #13323 made linear on the
    compiler side.
  - `extract_coverage_sdn`;
  - `strip_coverage_blocks`, which runs over every child's whole stdout and
    stderr when coverage is on.
- `src/app/test_runner_new/test_executor_parsing.spl`: `extract_coverage_sdn`
  and `strip_coverage_blocks`.

Pinned by "extracts and strips marker blocks byte-exactly" in
`test/01_unit/app/test_runner_mcdc_transport_spec.spl`. It passed 11/11 before
and after on the Rust seed `bin/local/simple` (sha256 `db800f2d82523104…`),
which is diagnostic. A mutation that keeps leading blank lines fails it (10/11).

Native red/green for the MC/DC extraction shape (8,000 obligation rows, same
`s2/simple`):

| Form | Output | Peak RSS | Wall |
|---|---|---|---|
| old concat (bin sha256 `4e5e1f45c25806db…`) | `len=814889` | 6,391,832 KB (6.10 GiB) | 4.19 s |
| push+join (bin sha256 `1fde4abf8725b1ee…`) | `len=814889` | 8,824 KB | 0.01 s |

## Remaining instances

A loop-scoped scan for `X = X + <text>` over `src/compiler/{10..80}`,
`src/lib/nogc_sync_mut/{test_runner,spec}` and `src/app/test_runner_new` finds
about 716 sites. They were not triaged one by one. A per-character builder over
file-sized text is also quadratic, so the class should be fixed by the MIR pass
above, not site by site. No `x += <text>` builders were found in the test
runner trees.

Candidates on the plain `run` startup path. These are listed only and not
edited, because another lane owns baseline run memory:

- `src/compiler/10.frontend/core/interpreter/module_loader_lazy.spl:543-558` (plus
  `lazy_scan_probe` at `:219-222`): **fixed (Wave 2 Lane B)** — replaced
  quadratic loop string concatenation with `.join("\n")` / `.join(" ")`, plus
  `call_method_eval.spl` `Array.join` using `parts.join(separator)`.
- `src/compiler/10.frontend/core/source_facts.spl:150-153`: **fixed (Wave 2 Lane B)**
  — replaced per-token `current = current + " "` and `lines[index] = current + piece`
  with O(log pad) `_source_facts_spaces` chunking, per-line `[text]` parts +
  tracked `line_lens`, and a single `.join("")` per line.
- `src/compiler/10.frontend/core/parser_use_path.spl:99-103`: `module_path`
  segments. These are bounded and small.
- `src/compiler/10.frontend/core/interpreter/cli_eval.spl:104-145`: CLI help
  text. This is bounded.
