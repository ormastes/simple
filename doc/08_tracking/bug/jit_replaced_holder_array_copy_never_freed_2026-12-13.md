# JIT never frees a holder's replaced array copy

**Filed:** 2026-12-13 (lane sub4-seedarr, Fable ruling (c) on seed_shares_stored_arrays_value_semantics_2026-12-13)
**Status:** fixed for the two reported JIT cases; nested / class / plain-local holder shapes fixed in source, verification_pending (seed not redeployed)
**Area:** Rust seed MIR lowering / JIT runtime (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`, array release)

When a stored array source is written in place after the store, the store
makes a private `rt_array_copy` (`stored_array_copy.rs`), which value
semantics require. A holder that is overwritten on the next loop iteration
drops its previous copy. On the JIT lane nothing frees that copy, so the
memory grows with the number of iterations:

```
struct S:
    buf: [i64]
    n: i64

fn main() -> i64:
    var b = [0; 4096]
    var st = S(buf: [0], n: 0)
    for i in 0..65536:
        b[0] = i
        st = S(buf: b, n: i)
    print "n={st.n} b0={st.buf[0]}"
    0
```

Measured 2026-12-13 on the JIT, `/usr/bin/time %M`:

| seed | RSS |
|---|---|
| deployed (shares, so `st.buf` follows later writes to `b`) | 29.2 MB |
| #16705 (copy every store) | 2140.4 MB |
| sub4 write-analysed copies | 2140.1 MB |

The fix needs the lowering to free the replaced holder copy when the holder
is overwritten and the copy has no other holder. For example, extend
`array_move::field_release_structs` or block release to copies planned by
`stored_array_copy.rs`.

The `h_tempdead` shape is part of the same class: a literal passed to a
callee, then the source written, makes one copy per call. Measured
651 MB deployed vs 1286 MB at 4096 elements x 20000 calls.

## 2026-12-13 — Replacing a private holder

The JIT now records literal field sites that receive a planned scalar array
snapshot. The existing escape analysis must establish private buffers for
every write to a single value-struct binding. The new path excludes direct
array field writes. After evaluating the replacement, the JIT checks the
previous object's creation token before reading and releasing its fields.

In the Linux x86_64 compiler-library JIT, 2,048 replacements of 4,096-element
buffers retained 67,141,664 auxiliary bytes before the fix. The initial fix
retained 65,536 bytes. A 65,536-iteration probe retained the same 65,536
bytes and reached 38,672 KiB peak RSS. The regression suite is
`src/compiler_rust/compiler/tests/jit_replaced_array_holder.rs`.

## Temporary holder

For h_tempdead the callee only projects an independent i64 field. MIR
can share the source buffer for that single call when the literal builds
a known value struct without an injected constructor. Returning a buffer,
forwarding the holder and injected construction still require copies.

Before this change 2,048 calls retained 67,141,632 auxiliary bytes.
The Linux x86_64 Cranelift JIT probe at 3390cd8314dc used the test above
with the scalar projection loop extended to 20,000 calls and the expected
sum adjusted to 199,990,000. It retained 32,768 bytes and peaked at
59,704 KiB RSS. Four focused MIR checks and two Simple examples passed.
The probe linked the compiler library directly with exported runtime
symbols. The separate shared-library link exceeded the disk quota.

## 2026-12-14 — Real-binary check and residual holder shapes

Re-measured through the seed CLI (`simple run --mode=jit`), not the
compiler-library harness. Seed built from `87a02954c01` (release/1.0.0, no
local change), sha256 prefix `4d35634bf19c3b95`; "before" is `seed_arrfix`
(`a3382e8eeae`, sha256 prefix `f095f11ba7d72ba4`). `/usr/bin/time %M`, 4,096
elements:

| probe (holder shape) | iterations | before JIT | after JIT | interpreter | output |
|---|---|---|---|---|---|
| w1: `st = S(buf: b, n: i)` local value struct | 65,536 | 2,140,352 KB | 35,428 KB | 34,356 KB | equal |
| h_tempdead_big: `proj(S(buf: b, n: i))` | 20,000 | 674,892 KB | 32,756 KB | 30,132 KB | equal |
| `st.buf = b` direct field store | 65,536 | 31,856 KB | 31,656 KB | 34,708 KB | equal |
| `o = O(s: S(buf: b, n: i), k: i)` nested struct | 65,536 | 2,144,412 KB | 2,143,896 KB | 34,772 KB | equal |
| `c = C(buf: b, n: i)` class holder | 65,536 | 2,140,536 KB | 2,140,112 KB | 34,420 KB | equal |
| `h = b` plain array local | 65,536 | 2,136,008 KB | 2,135,540 KB | 34,388 KB | equal |

The two reported shapes stay fixed. The release covers only a single
value-struct local whose literal directly holds a scalar-array snapshot. The
last three rows still leak one buffer per iteration. Freeing them needs an
ownership decision that the snapshot guard does not cover:

- A nested value struct requires recursive owned-field release through the
  outer literal.
- A class requires refcount or uniqueness proof for the object.
- A plain local requires block-release-style escape proof for a reassigned
  array local.

Use-after-free probes matched the interpreter: an alias taken before
replacement (`t = st`), `keep.push(st.buf)`, `hs.push(st)`, a closure over
`st`, and a callee returning `s.buf`. `rv2`-`rv5`, `n_sem` and `n_dead`
produce byte-identical JIT output before and after. Their known interpreter
differences predate this fix. The `stored_array_values`, `holder_snapshot_escape`
and `holder_scalar_projection` specs pass. `backend/stored_array_value_semantics_spec`
fails identically on both seeds, because its subprocess output is missing in a
worktree without `bin/simple`. `cargo test` was not rerun here because the
shared disk dropped below 15 GB. The seed is not redeployed.

## 2026-12-14 — Residual shapes fixed statically (verification_pending)

Ruling: fix all three without a runtime refcount (no struct header ABI). Each
write to the holder is either a fresh buffer or a planned snapshot in
`copies`. No read can create a second holder, and only scalar-element payloads
are freed. Object shells are not touched.

- **Nested value struct** (`o = O(s: S(buf: b, n: i), k: i)`).
  `Analysis::inline_owned` (`array_move.rs`) records the buffers inside an
  inline nested value-struct literal that has no `@inject` constructor:
  private scalar-array fields, and recursively their own inline literals. The
  result is met across every write (`nested_owned`) and joins the holder's
  `replaced_snapshots` plan. The new `OwnedKind::Inline` (`object_borrow.rs`)
  frees those fields through the nested field path and never frees the shell.
  It is the field path in tree form. The `let_counts == 1` and
  `field_mutations` gates still apply, so `o.s = ..` and `o.s.buf = ..` both
  poison the root (MIR-asserted). A nested non-primitive place read in a
  holder-creating context (`[o.s.buf]`, `f(o.s.buf)`) adds the root to
  `nested_read_roots`, and that root's nested buffers stay unreleased.
- **Class** (`c = C(buf: b, n: i)`). The `is_value_struct` filter on
  `replaced_snapshots` is dropped, and `has_inject_ctor` is kept. Rule (3) of
  `release_bad` already disqualifies plain-assign aliases, call and struct
  arguments, method receivers and captures. A surviving class local is
  therefore the only reference to its object.
- **Plain array local** (`h = b`). `ReleaseScan::fresh_array_overwrite`
  admits an `Assign` whose RHS is another array local in `copies` (not
  `h = h`). This extends the todo 878 overwrite path, which is equivalent to
  the separate `array_overwrite_locals` set that was proposed. The local must
  still be a `block_release_locals` member with a fresh `Let`. Lowering
  confirms that the stored register is that `rt_array_copy` (otherwise it is a
  hard internal error, never an alias free). It frees the old buffer after the
  RHS is evaluated and stored.

Seed built from this branch (base `c13c44e7faf`; no `src/compiler_rust`
change since `87a02954c01`), sha256 prefix `9af3909e2ff49e94` (source: the follow-up commit on `work/sub4-jit-holder-shapes-20261214`; the table below was measured on an earlier build of the first commit and re-checked on the final one: 39,900 / 35,444 / 30,996 KB), kept at
`~/.claude/handover/sub4-20261213/seed_jitfree2`. "Before" is `seed_jitfree`
(`4d35634bf19c3b95`). `simple run --mode=jit`, 65,536 iterations, 4,096
elements, `/usr/bin/time %M`:

| probe | before | after | output |
|---|---|---|---|
| r_nested | 2,143,448 KB / 0.98 s | 39,780 KB / 0.10 s | equal |
| r_class | 2,139,764 KB / 0.75 s | 35,340 KB / 0.09 s | equal |
| r_plain | 2,135,556 KB / 0.94 s | 30,916 KB / 0.07 s | equal |
| w1 (already fixed) | 35,368 KB | 35,368 KB | equal |
| r_field | 31,396 KB | 31,188 KB | equal |

Negatives: 25 CLI probes at first (31 with the follow-up below) (`jitfree2_probes/`), and their JIT output equals
`SIMPLE_EXECUTION_MODE=interpreter` on both seeds. Per shape they cover:
`val x = <holder place>` (copied `Let`), `[holder.buf]`, `keep.push(..)`,
`hs.push(c)`, an alias before replacement, a by-value closure capture, a
callee returning the buffer, a class method returning `self`, a
self-referential rebuild (`O(s: S(buf: o.s.buf, ..))`), an RHS reading the
old buffer, `o.s.buf.push(i)` growth between replacements, `o.s.buf = ..` and
`o.s = ..` stores, `h = b` under an `if`, `h = h`, and `h = id(b)`.

Results:

- `tests/jit_replaced_array_holder.rs`: 16/16 pass at first (8 new: three retained-byte
  positives, each under 4 MiB against 64 MiB unreleased, plus negatives).
- `mir::lower::tests`: 1007/1007 pass. A10 in `array_release_tests.rs` now
  pins both forms. With no later write, `b = a` is an alias and is kept. With
  `b[0] = 9` after it, `b` holds a snapshot and is freed twice: on overwrite
  and at the block end.
- The `stored_array_values` specs (unit and system),
  `holder_snapshot_escape`, and `holder_scalar_projection` pass.
  `backend/stored_array_value_semantics` passes 2/2 with
  `SIMPLE_BIN=<seed>`.
- The three macho specs pass (8, 2 and 11 tests).
- The 34 engine-differential programs give byte-identical JIT output before
  and after, apart from nondeterministic type-warning lines. The 12
  `.expected` files match 6/12 on both seeds.
- Compile-heavy A/B (`item4_linker_macho_dylib_spec`, alternating order):
  1.44 to 1.98 s and about 343 MB after, against 1.53 to 2.01 s and about
  343 MB before.

Regression found in review and fixed in a follow-up commit. At first, a
holder whose only snapshot was nested joined `snapshot_holders`. That removed
it from `field_release_structs`, so its direct field stores stopped freeing.
Measured with `O(arr: [0], s: S(buf: b, n: 0))` and 65,536 runs of
`o.arr = [i; 4096]`: 28,872 KB before the change, 2,136,424 KB after it.
Nested evidence now lives in `nested_snapshot_holders`. Only the
`replaced_snapshots` loop reads it, and the probe measures 32,252 KB. The
regression is pinned by `mixed_nested_snapshot_keeps_direct_field_store_release`
(17/17 now).

Sentinel negatives replace the holder twice and then allocate 64 `[777, 777]`
arrays before reading the earlier binding, so a dangling alias would show the
reused block. These probes are `s_nn_place`, `s_c_place`, `s_p_place` and
`s_c_alias`. Two class stash probes cover a method that pushes `self` into a
returned list and one that pushes it into a global (`c_stash_list`,
`c_stash_global`). All 31 negatives equal the interpreter. The specs, macho
specs and the 34 fixture programs were rerun on the final binary with the
same results.

The seed is not redeployed. These three shapes stay `verification_pending`
until a redeployed seed reproduces the numbers above. The `bugs` row stays
`closed`, because its closure covers the two reported shapes.
