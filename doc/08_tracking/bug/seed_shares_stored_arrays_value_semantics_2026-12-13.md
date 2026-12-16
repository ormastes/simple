# Seed JIT lane shares arrays stored into containers

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review)
**Status:** CLOSED (verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12`, 2026-12-16; `stored_array_values_spec` 01_unit 1/1 & 03_system 1/1, `stored_array_value_semantics_spec` 2/2 JIT+interpreter, `cargo test --test stored_array_values` 20/20). Source fixed 2026-12-13 on work/sub4-seed-arrays-20261213 (one mechanism: stored_array_copy.rs, #16705 snapshots removed). Still open: the JIT never frees a holder's replaced copy (separate bug), h_tempdead leak, returned/written parameters, enum/tuple payloads (see "Open after this fix").
**Area:** Rust seed MIR lowering, JIT lane (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`).
The original "seed interpreter" attribution was wrong, see the correction below.

The seed keeps one shared array object when an array is stored into any of the
following, so later writes through the original binding show up in the stored
copy:
- a struct field
- an array element
- a dict value
- `Some(..)`
- a rebinding assignment (`last = a`)
- an element store (`w[j] = r`)

Stage 2 keeps value semantics in every one of these cases.

Reproducer:

```
struct P:
    arr: [i64]

fn wrap(a: [i64]) -> [i64]?:
    Some(a)

fn main() -> i64:
    var a = [1, 2, 3]
    a[0] = 10
    val p = P(arr: a)
    val outer = [a]
    val d = {"k": a}
    val o = wrap(a)
    var last = [0]
    last = a
    a[1] = 20
    var w = [[0, 0]]
    var r = w[0]
    r[0] = 5
    w[0] = r
    r[1] = 99
    var shown = [0]
    if val q = o:
        shown = q
    print "a={a} p={p.arr} outer={outer[0]} d={d["k"]} some={shown} last={last} w={w}"
    0
```

Outputs (2026-12-13; Stage 2 run under `systemd-run --user --scope -p MemoryMax=10G`):

```
seed bin/local/simple:
a=[10, 20, 3] p=[10, 20, 3] outer=[10, 20, 3] d=[10, 20, 3] some=[10, 20, 3] last=[10, 20, 3] w=[[5, 99]]
Stage 2 83e5326c1d9ba6ca:
a=[10, 20, 3] p=[10, 2, 3] outer=[10, 2, 3] d=[10, 2, 3] some=[10, 2, 3] last=[10, 2, 3] w=[[5, 0]]
```

Every container value was captured before `a[1] = 20` (and `w[0] = r` before
`r[1] = 99`), so the correct value is `[10, 2, 3]` (and `[[5, 0]]`), which is
what Stage 2 prints.

The same sharing explains the seed's `[7, 7, 7]` for `g[bump()] = 1` where
`bump` rebinds `g`: new Stage 2 gives `[1, 7, 7]`. See the evaluation-order
section of `stage2_interp_copyout_spec_segv_over_8g_2026-12-13.md`.
`interpreter_array_index_store_alias_direct_spec` pins only the part every
engine agrees on.

## Correction: the defect is in the JIT lane, not the tree-walk interpreter (2026-12-13, lane sub4-seedarr)

`bin/local/simple run` uses the JIT by default. With the tree-walk
interpreter forced, the deployed seed (sha256 `54d7f96f51a6733b`) already
prints the Stage 2 line:

```
SIMPLE_EXECUTION_MODE=interpreter: a=[10, 20, 3] p=[10, 2, 3] outer=[10, 2, 3] d=[10, 2, 3] some=[10, 2, 3] last=[10, 2, 3] w=[[5, 0]]
SIMPLE_EXECUTION_MODE=jit (default): a=[10, 20, 3] p=[10, 20, 3] outer=[10, 20, 3] d=[10, 20, 3] some=[10, 20, 3] last=[10, 20, 3] w=[[5, 99]]
```

Runtime arrays on the JIT and native lanes are pointer handles. The Rust
`lower_to_mir` copied (`rt_array_copy`) only at a `Let` from a place. Struct
literals and assignment deliberately never copied, because the JIT never
frees a copy. A blanket copy was measured and rejected for that reason; see
`array_move::struct_arg_gets_private_buffer` (`S(buf: b, n: i)` in a loop:
39 MB -> 2.46 GB).

## Fix (2026-12-13, verification_pending)

`mir/lower/stored_array_copy.rs` is a pre-pass in the style of
`plan_struct_copy_elided_lets`. It plans an `rt_array_copy` for a bare array
LOCAL stored into a struct literal, an array literal, a dict value,
`Some`/`Ok`/`Err`, a local rebinding (`last = a`) or an index store
(`w[j] = r`), but only when one of these holds:

- the source may be written in place afterwards (an index or field store, a
  mutating method, a hand-off to a callee that does not only read it, or a
  capture);
- the new holder may be written in place afterwards while the source is
  still mentioned.

"Afterwards" means the rest of the statement list, the rest of every
enclosing list, and the whole body of every enclosing loop. A top-level
rebinding ends the scan. `lower_expr` emits the copy by expression address.

Evidence, using the private seed `~/.claude/handover/sub4-20261213/seed_arrfix`
(sha256 `e18952041ac44eda`) and a same-source unpatched build
`seed_base_samesrc`:

- **New spec.** `test/01_unit/compiler/backend/stored_array_value_semantics_spec.spl`
  shells out to `test/fixtures/engine_differential_probe/stored_array_value_semantics.spl`
  on both engines. It goes from 1/2 on the base to 2/2 with the fix.
- **JIT probe lines.** All 14 lines match the interpreter except `some=`
  (see Open). That includes a store inside `if` with the source mutated
  after it, a source mutated in the next loop iteration, and holder writes
  `holder.arr[1] = ..` and `outer[0][1] = ..`.
- **Regression sample.** These 24 specs are unchanged (pass counts identical):
  - `interpreter_*direct_spec` 9/9 and 2/2;
  - the macho specs: xray 8/8, coff_macho 2/2, item4 11/11;
  - 18 array, struct and dict language/lib specs.
- **Engine-differential fixtures.** All 46 engine-differential and probe
  fixtures give byte-identical stdout on both lanes, except the new probe.
- **Macho spec wall time and RSS, base vs fix.**
  - xray: 1.89 s / 342580 KB vs 1.92 s / 342264 KB
  - coff: 1.43 s / 342440 KB vs 1.41 s / 341548 KB
  - item4: 1.53 s / 342364 KB vs 1.49 s / 342424 KB
- **Build and MIR tests.** `cargo check --release --bin simple` is clean. `cargo test --release -p simple-compiler --lib -- mir::lower::tests` passes 968/968, including 7 new `stored_array_copy_tests`. Two `array_move_tests` pins that encoded the aliasing (`struct_literal_from_live_local_keeps_base_aliasing`, 0 copies; `alias_probe_keeps_only_the_let_copy`, 1 copy) now expect 1 and 2 copies. In both, the stored local is pushed afterwards.
- **Leak gates** (`/usr/bin/time %M`, JIT, base vs fix):

| probe | base | fix |
|---|---|---|
| `st = S(data: st.data, n: i)`, 128K elements, x3000 | 33396 KB | 33100 KB |
| `st = S(buf: b, n: i)`, b unwritten, x65536 | 36132 KB | 35780 KB |
| double buffer `cur = next`, `next` redeclared, x3000 | 224088 KB | 223796 KB |
| `Some(a)`, `{"k": a}`, `[a]` in a loop, x20000 | 42076 KB | 41604 KB |
| rows build with `w = w` self-assignment | 64476 KB | 64180 KB |
| `fn mk(buf) -> S(buf: buf)`, x65536 | 36188 KB | 35784 KB |

The first draft copied on `w = w` (56 MB -> 196 MB). The fix skips
self-assignment.

## Second round (2026-12-13, built and verified)

The second build is `~/.claude/handover/sub4-20261213/seed_arrfix`, sha256
`be71df2f5558e279`, from this branch's head. It was built directly with a
private target, which was deleted afterwards; up to 3 other builds ran on
the host at the same time, so timings are indicative.

It adds four things on top of the first round:

1. **Loop guard.** A store inside a loop is not planned when its source is
   declared outside that loop, because the copy would be made once per
   iteration and never freed.
2. **Call-site copy (`wrap(a)`).** An array local, or a place rooted at
   one, passed to a non-`mut` parameter of an in-module function is copied
   when two things hold:
   - the caller writes the source in place afterwards;
   - the callee body does not write that parameter in place.

   A callee that does write it keeps sharing, which matches the tree-walk
   interpreter (`fn set_at(data, i, v): data[i] = v` is seen by the caller).
   A first draft without the callee-writes check broke
   `engine_differential/packed_array_hardening.spl` (`write u64=1,9` against
   the interpreter's `56,9`); that check fixed it. `mut` parameters,
   duplicate overloads and callees from other modules are never copied.
3. **Field and index sources** (`[st.data]`, `[w[0]]`) are checked against
   their root local. Only a write through an index counts. A field-only
   target such as `st.data = [7]` replaces the buffer and does not count,
   so the take idiom stays copy-free.
4. **Key before container** in an index store (`lowering_stmt.rs`), so
   `g[bump()] = 1` gives `[1, 7, 7]` on the JIT, the Stage 2 reference.

Results:

- **Reproducer**, with `run` on both the JIT and the interpreter:
  `a=[10, 20, 3] p=[10, 2, 3] outer=[10, 2, 3] d=[10, 2, 3] some=[10, 2, 3] last=[10, 2, 3] w=[[5, 0]]`,
  which is the Stage 2 line on both.
- **Probe** (16 lines): the JIT matches the interpreter on every line except
  `loop_seen=` (open, below). `key_order=[1, 7, 7]` matches on both.
- **Build and tests.** `cargo check --release --bin simple` is clean.
  `mir::lower::tests` passes 972/972, including 11 `stored_array_copy_tests`.
- **Specs.** The new spec passes 2/2. The macho specs are unchanged:
  - xray 8/8, 2.30 s / 341924 KB (base 1.89 s / 342580 KB);
  - coff 2/2, 1.38 s / 341992 KB (base 1.43 s / 342440 KB);
  - item4 11/11, 1.45 s / 342492 KB (base 1.53 s / 342364 KB).

  The other 20 specs in the sample are unchanged too. The xray difference
  is within the concurrent-build noise, and spec bodies run on the
  interpreter, so these specs do not exercise the MIR change.
- **Engine-differential fixtures.** All 46, on both lanes, are
  byte-identical to the same-source base; only the probe changed.
- **Leak gates**, `/usr/bin/time %M`:

| probe | same-source base | first build `aa9b9ab6224` | head |
|---|---|---|---|
| `S(data: st.data)` round trip, x3000 | 33396 KB | 33100 KB | 32928 KB |
| `S(buf: b)` with `b` unwritten, x65536 | 36132 KB | 35780 KB | 35676 KB |
| double buffer `cur = next` | 224088 KB | 223796 KB | 223776 KB |
| `Some`/dict/array of `a` in a loop | 42076 KB | 41604 KB | 41984 KB |
| rows build with `w = w` | 64476 KB | 64180 KB | 64128 KB |
| `fn mk(buf) -> S(buf: buf)`, x65536 | 36188 KB | 35784 KB | 35752 KB |
| `b[0] = i; st = S(buf: b)`, x65536 | 36280 KB | 2140200 KB | 35768 KB |
| `S(buf: b)` then `b.sum()`, x65536 | 36136 KB | 2140240 KB | 35644 KB |
| `b` captured by a closure, x65536 | 36288 KB | 2140332 KB | 36124 KB |

## Review round (2026-12-13): Fable NO-GO at 552ee16693d, fixed

Fable's review measured a helper called 65,536 times from a loop, with a
4,096-element array. A helper that stores its parameter and then only
reads it planned a copy on every call:

| probe | deployed seed | 552ee16693d |
|---|---|---|
| rss1: `S(buf: b)`, then `b.sum()` | 23.7 MB | 2.14 GB |
| rss2: `S(buf: b)`, then `if b == st.buf` | 23.7 MB, 0.07 s | 2.14 GB, 1.42 s |

There were two causes:

- `Changes` counted every bare read, and every method outside a short
  read-only list, as an in-place write.
- The loop guard only sees loops in the same function.

The fix is in two parts:

- **`Changes` is precise.** Plain reads never count: comparisons,
  arithmetic, conditions, `return b`, interpolation, and array methods
  outside the new `MUTATING_METHODS` list. What counts:
  - an index store;
  - a `MUTATING_METHODS` call on the array, or any user method on a struct
    root;
  - a hand-off to a callee that may keep or write the array
    (`STORING_METHODS` for builtins);
  - a tuple or a reference;
  - a capture.
- **New holders are checked separately** with `HolderChanges`. A struct
  holder that is bare-copied into a binding or a container
  (`var q = p`, `[p]`) shares the array it holds, so a write through that
  copy counts. `return p` does not count.

A rebinding holder that is written later now copies when another container
already holds the source. Example:
`val p2 = P(arr: a2); b2 = a2; b2[0] = 9` keeps `p2.arr == [1, 2, 3]`.

The branch is rebased onto `origin/release/1.0.0` at `b7797c238ce`.

Evidence for seed sha256 `8d624c6e896601b7`, from the rebased head. The
target dir was private and deleted afterwards, and up to 3 builds ran
concurrently:

- `cargo check --release --bin simple` is clean.
- `mir::lower::tests` passes 976/976, including 14 `stored_array_copy_tests`:
  - the rss1 and rss2 shapes pin 0 copies;
  - the rebinding chain pins 1 copy;
  - struct holders copied into a binding or a container pin 1 copy each.
- On the JIT:
  - rss1 32.6 MB / 0.50 s;
  - rss1b 32.6 MB;
  - rss2 32.8 MB / 0.18 s;
  - rss3 56.4 MB, still correct.

  This binary's baseline is about 6 MB above the deployed seed's, because
  `hello` is 29.5 vs 23.6 MB.
- Fable's `sem.spl` on the JIT:
  - t1, t2, t5, t6, t7 and t8 match the interpreter;
  - t3, t4 and t9 are open (below).
- The reproducer prints the Stage 2 line on the JIT and the interpreter.
- All 46 engine-differential fixtures are identical to the base.
- The macho specs pass 8/8 (1.97 s), 2/2 (1.44 s) and 11/11 (1.47 s),
  each about 342 MB.
- The 9 leak probes are all within 1 MB of the same-source base.

**Required before the seed is REDEPLOYED** (not before landing): a
native-build Stage 2 A/B on peak RSS and wall time, comparing the deployed
seed with this seed. The native lane shares this lowering and was never
measured.

## Re-review round (2026-12-13): Fable NO-GO at 7346be60884, analysis inverted

Fable's re-review found three more read-only shapes that each planned a
never-freed copy per call, with nothing writing `b`:

| probe | deployed seed | 7346be60884 |
|---|---|---|
| `var r2 = [b, b]; r2[0] = b` | 30 MB | 4.24 GB |
| `S(buf: b)`, then a read-only closure capturing `b` | 24 MB | 2.14 GB |
| `S(buf: b)`, then `rd(st.buf)` | 24 MB | 2.14 GB |

The analysis now plans copies on POSITIVE mutation only. After the store,
the source, or the new holder below its store slot, must be written in
place syntactically, in this function, in one of these ways:

- an index store through it;
- a `MUTATING_METHODS` call on it;
- passing it to a `mut` parameter of an in-module function.

These are never writes: reads, comparisons, captures, returns, stores into
other holders, and non-`mut` hand-offs. A container holder's own slot write
(`r2[0] = x`, `rows.push(x)`) does not write the stored buffer; only a deeper
write does (`r2[0][1] = 9`, `p.arr[0] = 9`). `rows.push(a)` is now a planned
store, which fixes sem2 u3. The loop guard is kept.

Provenance: `~/.claude/handover/sub4-20261213/seed_arrfix` has sha256
`797d4870a3406888` and was built from source `03fe93463d1`
(`seed_arrfix.provenance` sits next to it). Up to 3 builds ran
concurrently. Results:

- `cargo check --release --bin simple` is clean.
- `mir::lower::tests` passes 980/980, with 0-copy pins for `w_lit_store`,
  `w_s_clo`, `x_s_rd_rdf`, rss1 and rss2, and a 1-copy pin for
  `rows.push(a3); a3[0] = 9`.
- RSS on the JIT, deployed `54d7f96f51a6733b` vs fix. The fix binary's
  baseline is about 7-9 MB higher (`hello` 23.8 vs 29.9 MB; probes about 8.5 MB).

| probe | deployed | fix |
|---|---|---|
| rss1, rss1b, rss2 | 24.4–24.5 MB | 32.5–32.9 MB |
| rss3 (copy required, `b` written after the store) | 36.6 MB | 56.6 MB |
| la, lc, ld, w_for, w_s_clo, w_s_for, w_s_while, x_s_* | 24.4–24.6 MB | 32.3–32.9 MB |
| la2, lb2, w_push2 | 33.4–36.3 MB | 41.0–44.3 MB |
| lb, w_push_lit, w_lit_store | 30.1–42.1 MB | 37.9–50.4 MB |
| w1, w2, w3 (loop of an outer source) | — | 36.2–36.3 MB |

- **Semantics on the JIT.** In `sem`, t1, t2, t5, t6 and t7 match the
  interpreter. In `sem2`, u1–u5 and u7–u9 match. The reproducer prints
  the Stage 2 line, and the spec passes 2/2.
- **Fixtures and specs.** All 46 engine-differential fixtures are
  identical to the base. The macho specs pass 8/8 (1.96 s), 2/2 (1.41 s)
  and 11/11 (1.44 s).

## Re-review round 3 (2026-12-13): Fable NO-GO at 85f0206f453, writes made field-sensitive

Write detection was keyed on the root local, so a write to a DIFFERENT
field planned a never-freed copy in helpers called from a loop:

| probe | deployed | 85f0206f453 |
|---|---|---|
| h_otherfield: `S(buf: a, log: [])`, then `st.log.push(i)` | 27 MB | 678 MB |
| h_srcfield: `Row(data: st.data)`, then `st.log.push(i)` | 24 MB | 674 MB |

A dead temporary holder (`peek(S(buf: a, n: i)); a[0] = n`) also copied
needlessly: 40 MB deployed vs 60 MB.

Three changes:

- **Writes are matched by place path.** A write must go through the stored
  place on the source side, or strictly below the store slot on the holder
  side. Steps are field index, index, or "any"; a struct literal that is
  the direct `Let` value has exact field slots.
- **Dead temporaries.** A literal passed to an in-module callee whose
  parameter is only ever projected (`s.n`, `s.buf[0]`) plans no copy.
- **Baseline correction.** The fix binary's baseline offset is about
  7–9 MB (`hello` 22.8 vs 29.9 MB; probes about 8.5 MB), not the 6 MB
  stated earlier.

Provenance: seed sha256 `173be0bc85f842b1` from source `f7e197dac05`, with
`seed_arrfix.provenance` beside the binary. Up to 3 builds ran concurrently.

- `cargo check` is clean.
- `mir::lower::tests` passes 983/983, including 0-copy pins for the
  h_otherfield, h_srcfield and h_tempdead shapes and a 1-copy pin for
  `st.buf.push(i)`.

RSS, deployed vs fix:

| probe | deployed | fix |
|---|---|---|
| h_otherfield | 26.7 MB | 35.4 MB |
| h_srcfield | 23.9 MB | 32.6 MB |
| h_tempdead | 39.6 MB | 48.2 MB |
| h_forrow, h_holder_push, h_mutpass, h_otherfield_q | 24.1–34.4 MB | 32.8–43.0 MB |
| rss1, rss1b, rss2 | 23.3–23.5 MB | 31.9–32.3 MB |
| rss3 (copy required) | 35.4 MB | 56.1 MB |
| rr/* | 23.3–41.2 MB | 31.7–49.8 MB |

Everything except rss3 is within the baseline offset.

Unchanged from the previous round:

- the reproducer prints the Stage 2 line;
- the spec passes 2/2;
- all 46 engine-differential fixtures are identical to the base;
- the macho specs pass 8/8, 2/2 and 11/11;
- in `sem` and `sem2`, the same cases match as in the previous round.

## Re-review round 4 (2026-12-13): Fable NO-GO at cf15c03a09f

Two must-fixes:

- **Dead-temp elision was unsound, so it is REVERTED.** `only_projected`
  accepted callees whose projections escape: `get(S(buf: c))` returning
  `s.buf`, `keep()` pushing `s.buf`, and `first([f])`. h_tempdead
  therefore keeps its copy. It is an open LEAK (see "Open after this fix"), not bounded: 39.9 MB deployed
  vs 60.5 MB at 65536 small calls, and it grows with array size and calls.
- **Nested literal slots now carry their real path.** A struct literal
  nested in another one (`Out(inner: In(buf: a, log: []))`) was given the
  slot `[Any]`, which matched every write. Its slot is now
  `st.inner.buf`, so `st.inner.log.push(i)` no longer counts as a write
  of it. n_nested_other: 28.3 MB deployed vs 36.8 MB.

Provenance: seed sha256 `91b60a1eb18c173a` from source `02e2e57477d`,
recorded in `seed_arrfix.provenance`. Up to 3 builds ran concurrently.

- `cargo check` is clean.
- `mir::lower::tests` passes 985/985. New pins:
  - 1 copy each for the `get`, `keep` and `first` escape shapes;
  - 1 copy for h_tempdead;
  - 0 copies for the nested other-field write and 1 for the nested
    same-field write.
- **rv3 `n_dead` / `n_dead2` on the JIT:** d2, d4, d5, e2 and e4 print the
  unaliased value, matching the interpreter. d1 and d3 are open (below).
- **RSS.** Every rv2, rv3, rr and rss probe is within the ~7–9 MB binary
  baseline offset of the deployed seed, except two:
  - rss3: 36.0 vs 56.3 MB (copy required);
  - h_tempdead: 39.9 vs 60.5 MB (open leak: one never-freed copy per call).
- **Unchanged:** the reproducer prints the Stage 2 line, the spec passes
  2/2, all 46 fixtures match the base, and the macho specs pass 8/8, 2/2
  and 11/11.

## Superseded: #16705 "Engine isolation and repair" (36070c45cdf, release)

Kept for history. The release text follows; its mechanism is replaced below.

>
> The original fixture preserves all six values in direct interpreter evaluation.
> Direct Cranelift execution reproduced the shared values above. MIR now snapshots
> array values when storing them into mutable containers, and tracks source writes
> and proven ownership transfers for struct construction. The assignment path
> also checks destination writes. A caller passing a written array to a typed
> by-value struct factory protects the borrowed argument.
>
> The regressions cover the reported stores, repeated rows, push, writes through
> a rebound destination, a field projection, a nested destination and a returned
> struct. The snapshots are shallow. This change does not claim deep-copy
> semantics for arbitrary nested aggregates or address the separate global
> index evaluation order issue. Read-only struct updates and proven transfers
> retain zero-copy regression checks. Allocations for escaping snapshots still
> depend on the runtime allocation lifetime tracked by TODO 1001.

## Reconciliation with #16705 (2026-12-13)

#16705 (`36070c45cdf`, `snapshot_stored_array`) landed on release
independently. It copies every place-valued array stored into an array
literal, a dict, `Some`, a `push` argument or an index store, with no write
analysis. Struct literals and rebinds copy only when the binding is
"written" somewhere in the function. That is the shape earlier reviews
rejected as a leak.

The comparison was measured on the JIT (MemoryMax 10G) with three seeds:

- deployed `54d7f96f51a6733b`;
- `seed_rel16705`, sha256 `69c3ee55046b8ddd`, from release `82093feab04`;
- `seed_arrfix`, sha256 `cbfd823be6365830`, from the rebased head
  `44a93af197d`.

Full log: `~/.claude/handover/sub4-20261213/seedarr_vs_16705.txt`.

| probe | deployed | #16705 | this branch |
|---|---|---|---|
| rr/w_lit_store (`[b, b]; r2[0] = b`, x65536) | 30.2 MB | **6.35 GB** | 37.7 MB |
| leak/l4 (`Some(a)`, `{"k": a}`, `[a]` in a loop) | 34.6 MB | **3.89 GB** | 42.1 MB |
| rss1, rss2, w_s_clo, x_s_rd_rdf, h_otherfield, n_nested_other | 24–29 MB | 32–36 MB | 32–37 MB |
| rv4/h_tempdead_big (4096 elements x 20000 calls) | 667 MB | 1317 MB | 1317 MB |

Both mechanisms print the Stage 2 reproducer line. #16705 is additionally
correct on t9 (loop stores of an outer source), because it copies every
iteration, which is the leaking path. This branch is additionally correct
on sem2 u7, rv3 n1, rv4 t3_sem t2/t3/t4 and xs_sem x2/x4. #16705 copies
the source but not the holder side.

**One mechanism is kept.** The rebased branch removes `snapshot_stored_array`,
`snapshot_written_array`, `written_arrays` and `struct_moves`, and keeps
`stored_array_copy.rs`.

#16705's tests are kept where they hold:

- `compiler/tests/stored_array_values.rs`: 6/6 under this mechanism.
- `test/01_unit/compiler/stored_array_values_spec.spl`: 1/1.
- `repeated_store_keeps_distinct_rows` and its system-spec line are kept
  UNCHANGED, and both pass.

**Ruling (2026-12-13).** The owner asked for the real fix, and Fable ruled
(c): the leak wins on w_lit_store and l4 come from the write analysis, not
from the loop exclusion. That exclusion only suppressed copies where the
source IS written, which is exactly where sharing gives a wrong value.

- The blanket loop early-return is deleted. A loop store of an outer
  source now copies when the write probe hits; the probe already scans
  enclosing loop bodies and conditions.
- A holder that is later bound to another name (`rows2 = rows`,
  `var q3 = p3`) is tracked through that name. A write below the slot
  through the alias counts.
- Each copy is live data. The one a holder REPLACES on the next iteration
  is never freed by the JIT, which is the residual leak filed as
  `jit_replaced_holder_array_copy_never_freed_2026-12-13`.

Rerun, from seed `e4cb2ff16c657aab` built from `ad6012d0409`
(`seedarr_vs_16705.txt`):

| probe | deployed | #16705 | this branch |
|---|---|---|---|
| w_lit_store | 30.2 MB | 6.35 GB | 37.1 MB |
| l4 | 34.5 MB | 3.89 GB | 41.6 MB |
| w1 (`b[0] = i; st = S(buf: b)`, x65536) | 29.2 MB | 2140.4 MB | 2140.1 MB |

- **Semantics.** On every probe line where #16705 matches the interpreter,
  this branch matches too (0 regressions). This branch is additionally
  right on 12 tokens. t9 now prints `[1, 2, 3]`, and rv3 n7 now prints
  `g=[1, 2, 3]`.
- **Tests.**
  - `cargo check` is clean.
  - `mir::lower::tests` passes 987/987.
  - `stored_array_values` passes 7/7, including
    `repeated_store_keeps_distinct_rows`.
  - `stored_array_value_semantics_spec` passes 2/2, with `loop_seen=` and
    `rebound_holder=` asserted on the JIT.
  - The engine-differential probe output is byte-identical between the
    JIT and the interpreter, and the other 45 fixtures match the base.
  - The macho specs pass 8/8, 2/2 and 11/11.

Rebased evidence:

- `cargo check` is clean.
- `mir::lower::tests` passes 986/986, including #16705's
  `repeated_read_only_struct_stores_do_not_copy` (0 copies).
- `stored_array_value_semantics_spec` passes 2/2.
- All 46 engine-differential fixtures match the base.
- The macho specs pass 8/8 (1.95 s), 2/2 (1.41 s) and 11/11 (1.52 s).

Release had set this bug to "fixed". It is reset to `verification_pending`:
the seed is not redeployed, and the open list below stands.

## Fable final review (2026-12-13): transitive holder aliases

At `2d0b8a68a41` the holder-alias tracking was one level deep. That left
five shapes where #16705 was right and this branch was wrong, all from
review7 p2:

- `r2 = rows; r3 = r2; r3[0][0] = 9` changed `c`;
- the same with `r3[0].push(4)`;
- the reassignment form;
- `r2 = first(rows)`;
- `rows.push(c)` followed by a two-level alias.

`holder_names` is now a fixpoint over rebinding chains. It also treats the
non-scalar result of a call that takes a tracked holder as an alias. A
holder probe is no longer ended by rebinding statements.

Rebased onto release. Seed sha256 `0cd1278d7ee76ac4`, from `2dbbfe23492`.

- `cargo check` is clean.
- `mir::lower::tests` passes 988/988, including pins for the 5 repros and
  a struct alias chain.
- `stored_array_values` passes 7/7.
- `stored_array_value_semantics_spec` passes 2/2, with `alias_chain=`
  asserted on the JIT.
- The probe output is byte-identical between the JIT and the interpreter.

review7 `run.sh` over p2 and p: 0 lines where #16705 is right and this
branch is wrong. The lines that are wrong on both seeds are holder-alias
sharing; see the open list.

RSS:

| probe | deployed | this branch | notes |
|---|---|---|---|
| l4 | 34.4 MB | 41.8 MB | |
| n_alias_other | 29.9 MB | 37.8 MB | |
| w_lit_store | 30.3 MB | 37.7 MB | |
| q3_rss_rows_alias | 35.4 MB | 43.0–43.6 MB | no copy planned; within the ~7–9 MB binary baseline offset (#16705: 2095 MB) |
| w1 | — | 2139.9–2140.5 MB | #16705 2139.4–2139.6 MB: same copy count, 0.04% binary noise |

## Fable review of e5039159500: holders inside struct fields

At `e5039159500`, a named holder stored into a struct field and then
written through that struct corrupted the source (`a=[9, 2, 3]`; #16705 and
the interpreter keep `[1, 2, 3]`). Three shapes:

- review8 n1: `h = H(rows: rows); h.rows[0][0] = 9`;
- n4: `r3 = h.rows; r3[0][0] = 9`;
- n5: `h = mk(rows)`, where `mk` returns the struct.

`holder_names` now tracks `(local, path to the stored slot)` pairs,
transitively:

- a field or element step for struct, array, dict and `Some` literals;
- the path suffix for a projection (`h.rows`);
- both `slot` and `[Any] ++ slot` for the non-scalar result of a call that
  takes a tracked holder.

Path growth is capped at 8 steps.

Rebased onto release. Seed sha256 `f095f11ba7d72ba4`, from `a3382e8eeae`.
Results:

- `mir::lower::tests` passes 989/989, including n1/n4/n5 and an
  other-field write that plans 0 copies.
- `stored_array_values` passes 7/7.
- The spec passes 2/2. `field_holder=`, `field_then_alias=` and
  `fn_struct_holder=` are asserted on both engines, and the probe output is
  byte-identical between the JIT and the interpreter.
- review7 `run.sh` over review7/p, review7/p2 and review8/n: 0 BAD lines
  (#16705 right, ours wrong).
- cmp3 semantics: 0 tokens where #16705 is right and ours wrong; ours is
  right on 16 more.
- RSS:
  - l4 42.2 MB, n_alias_other 37.9 MB, w_lit_store 37.8 MB;
  - q3 42.5 MB (deployed 34.8, the constant binary offset);
  - w1 2140.5 MB vs #16705's 2140.4 MB.

## Open after this fix

These are not paid for with never-freed copies:

- **Residual leak.** The JIT never frees a holder's replaced copy (w1:
  2.14 GB, the same as #16705). It is filed as
  `doc/08_tracking/bug/jit_replaced_holder_array_copy_never_freed_2026-12-13.md`.
- **h_tempdead, an open LEAK, not bounded.** `peek(S(buf: a, n: i)); a[0] = n`
  makes a never-freed copy on every call: 4096 elements x 20000 calls is
  651 MB deployed vs 1286 MB with the fix (Fable's rv4), and 667 vs 1317 MB
  above. Eliding it soundly needs escape analysis of the callee, because
  `get` / `keep` / `first` can return or keep `s.buf`.
- **Holder aliases that still alias.** Struct and container copies are
  shallow. The source is now protected for t3, rv3 n3 and n7, and xs_sem
  x5, but the holder and its alias still share:
  - t3: `var q3 = p3` -> `p3.arr` changes;
  - rv3 n3: `s3.buf` changes;
  - n7: `rows`;
  - x5: `vs0`.

  These still alias with the source too:
  - t8: `[p]`, ruled acceptable as open;
  - rv3 n5: `In` bound to a local, then nested;
  - rv3 n8: `i8 = s8.inner`;
  - rv4 t5: `bb = s5.b`;
  - xs_sem x3: `zs.push(S(buf: c, log: [])); zs[1].buf.push(4)`.
- **Holder-to-holder sharing, named shapes.** The source is safe in every
  shape below; the holder and its alias still share one buffer, as on #16705:
  - review8 n1, n4, n5, n6: `rows` and `h` share with the holder;
  - Fable's nested shapes `g.h.rows[0][0] = 9` and `xs[0].rows[0][0] = 9`;
  - review7 p1, p2, p4, p5, p6, p7, p8, and r1 (`rows=[9, 2, 3]`).
- **q1_rss_alias_read** (2094 MB, the same as #16705) belongs to the
  replaced-copy leak, `jit_replaced_holder_array_copy_never_freed_2026-12-13`.
- **Closure captures of a holder** (review8 n2 / n3 / n7: a closure that
  captures `rows` or an alias of it and writes through it). These are wrong
  on both #16705 and this branch; Fable ruled them not required.
- **Returned or written parameters:**
  - t4: `keep(a) -> a`;
  - rv3 d1: `get(S(buf: a))` result written;
  - sem2 u6 and rv3 d3: a callee writes its non-`mut` parameter.
- **sem3 v2 (enum payload `Shape.Poly(c)`) and v3 (tuple `(d, 1)`).**
- **Field-assign store** (`st.buf = a; a[0] = 9`). It was reported by
  review, but `sem3` v1 prints the correct value on both engines.
- **Not planned:**
  - global sources;
  - index stores rooted at a field, global or `self`;
  - stores inside block, if-expression or lambda bodies;
  - helpers called from a loop that store and then WRITE the stored place.
- **Required before the seed is REDEPLOYED** (not before landing): a
  native-build Stage 2 A/B on peak RSS and wall time.

### PR #16816 follow-up on caller-visible writes

The earlier rule for non-`mut` hand-offs was too broad. The planner now
follows in-module calls to check whether the callee writes through a
parameter. It conservatively treats recursion and the depth limit as
possible writes. A write through a stored parameter also needs a snapshot
when only the caller can observe the original. Methods on the enclosing
object may change a stored field, and self-assignment keeps the scan alive.

The direct index-write example requires lenient HIR lowering because
strict mode rejects it with W1006. The strict MIR case uses a forwarded
`push`. These examples do not qualify the other open shapes above or
the Stage 2 performance comparison.
