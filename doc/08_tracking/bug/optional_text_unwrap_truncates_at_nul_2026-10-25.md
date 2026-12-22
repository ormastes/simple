# Native `text?` unwrap truncates at the first NUL byte

- **Status:** open (compiler). Workaround on the Stage 3 hello-world path:
  `src/app/compiler_entrypoint/inventory_scratch.spl` uses `content ?? ""`.
  Tagged `@workaround bug=optional_text_unwrap_truncates_at_nul_2026-10-25`.
- **Found:** on the Phase 3 Stage 3 hello world. This was the next failure
  after `transient_promote_struct_param_copy_dangles_2026-10-25.md` was fixed.

## Symptom

```
SCV-E-ADMISSION: snapshot-index-drift:src/lib/scv/identity_corrections.spl
```

That file contains 6 literal NUL bytes; the first is at offset 4158. The
inventory recorded `byte_count=4158` and the sha256 of the first 4158 bytes.
The snapshot reads the same file as `[u8]` and gets 11465 bytes, so the two
disagree. Of 18,303 src rows, this was the only mismatch.

## Root cause

In `HirExprKind.Unwrap` (`50.mir/_MirLoweringExpr/expr_dispatch.spl`,
`case Unwrap`), a `text` payload sets `uw_is_text` and calls
`option_text_value` (`50.mir/_MirLoweringExpr/method_calls_literals.spl:772`).
That emits `rt_interp_cstr` on the payload. The runtime string
(`rt_file_read_text_at_checked` builds it with `rt_string_new(buffer, n)`,
full length) is turned into a C string, and any later `len` or digest stops
at the first NUL.

Stage 2 (`S/r27/stage2-simple`) native probe:

| form | len (file is 11465 bytes) |
|---|---|
| `t!` | 4158 |
| `match t: case Some(s)` | 4158 |
| `if val s = t` | 4158 |
| `t.unwrap()` | 4158 |
| `t ?? ""` | 11465 |

## Fix direction

Decode the `text` payload of an Option without a C-string round trip: keep
the runtime string handle, as `??` already does. The fix belongs in
`option_text_value` and its callers. Search the tree for `text?` unwraps on
binary-capable content after the fix.

Spec: `test/01_unit/compiler/50.mir/optional_text_unwrap_nul_spec.spl`. It is
red only natively.

## mirp2-G 2026-11-05: runtime root fix (pending native verification)

Native probe (s3_fable44, Windows): file `ab\0cd` read via
`rt_file_read_text_at_checked` and unwrapped; a NUL literal probe
(`"ab" + "\x00" + "cd"`) gave `4` for **all five** forms including `??`, so `??`
is not immune either: every text decode in this lane ends at `rt_interp_cstr`
(RtCoreString.data), and length is then recomputed with `rt_strlen`/`strlen`.

Root cause is the length recovery, not the unwrap: `rt_strlen` and the raw
fallback of `rt_string_len` called `strlen` even when the raw pointer is exactly
the `data` member of a live registered heap string. Fix
(`src/runtime/runtime_native.c`): `rt_core_string_from_data_pointer` (same
validation order as `rt_core_transient_text_data_pointer`: alignment/low-address
rejects, registry membership before any header read) and both functions return
the owner's `len`. This covers `.len()`, the `rt_strlen + rt_string_new` re-tag
(`tag_str_local_if_raw`) and the text extern ABI pair. Rust runtime has no raw
`char*` fallback (returns -1), so no twin divergence.

Spec: `src/runtime/test/rt_string_len_data_pointer_nul_selfcheck.c` (links the
real runtime_native.c; red on the old code: `rt_string_len(raw) == 5` failed,
green after). Existing `test/01_unit/compiler/50.mir/optional_text_unwrap_nul_spec.spl`
stays the native gate.

Separate, unfixed: a NUL inside a string *literal* (`"\x00"`) is a `.rodata`
C string, so its length is lost at the literal itself.

Next step: rebuild a native probe against this runtime (needs >12 GB free on C:,
it had 6.3 GB) and run the spec natively; then drop the
`inventory_scratch.spl` `?? ""` workaround and close.


## Addendum 2026-11-23: byte-at must recover the counted owner too

The C `rt_string_len` owner recovery was not applied to `rt_string_byte_at`.
An owned raw data borrow therefore lost bytes after embedded NUL and repeated
`strlen` for every scanned byte. The byte-at owner now uses the existing
registry-validated counted data owner; foreign C buffers retain their uncached
NUL-terminated fallback. The pure-Simple twin performs registry admission before
reading a candidate header. No representation or ABI signature changed.

Reproducer/prevention: `src/runtime/test/rt_string_byte_at_owner_selfcheck.c`
calls the actual ABI wrapper and checks counted/raw UTF-8 around NUL, bounds,
mutable foreign buffers, an unreadable candidate-header guard page and registry
retirement. Its `--bench` mode measures scaling; the canonical core-C capsule
builder gates correctness. The pure-Simple native smoke is
`test/04_smoke/native_simple_core_string_byte_at_owner.spl`; its execution is
still unverified because the existing producer crashed in MIR cast lowering
before emitting an executable. That compiler-owner repair is a separate lane.
Reproducible commands and measured benchmark results are retained in PR #11035.

Open follow-up: parse workers repeat entry-closure discovery after the parent
has resolved it. This byte-at repair reduces each scan but does not remove
those duplicate walks. Reuse needs a read-only resolved-closure receipt bound
to SCV/content identity, ordered roots/entry, target/backend, configured variant,
producer/runtime and compiler options. Tests must reject modified/deleted
sources, stale epochs and changed options/ABI rather than trusting an old path
list. No elimination-of-duplicate-work claim is made by the byte-at fix.

The smoke owns its raw input and counted string separately and releases both
before every post-allocation return. The public C `rt_string_free` accepts
only a registered, uniquely caller-owned counted handle; it refuses borrowed,
shared-cache and retired values. The pure lane has no shared short/literal
cache, and now implements that existing free primitive using its own string
registry rather than incorrectly passing a pure-lane header to the C owner.
The smoke also checks borrowed/nil refusal and a second free returning zero.

## 2026-12-22 verification (linux_x86_64)

Still `verification_pending`. Native LLVM probe on a 5-byte file ab NUL cd read into text?: the unwrap operator, match Some, if val, unwrap() and ?? all give length 5; optional_text_unwrap_nul_spec.spl 3/3 PASS and no @workaround naming this bug remains. Only a distinct second spec blocks closure.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
