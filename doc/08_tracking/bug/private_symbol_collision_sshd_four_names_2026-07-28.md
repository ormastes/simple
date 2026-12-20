# private-symbol collision: sshd's four names — enumeration + mis-dispatch verdict

## 2026-11-10 verified component repair — primitive return-only refusal

**General C1 remains OPEN.** The Rust MIR signature collector now rejects
co-compiled bare free functions whose identical parameter TypeIds have proven
distinct canonical primitive returns, before either body can silently replace
the other. This applies to public/private bare functions; methods keep their
existing path. The diagnostic asks for unique definition names rather than
selecting an arbitrary body. Argument-distinct mangling and identical-signature
compatibility remain unchanged. C2's existing ambiguous-argument refusal is
unchanged by this repair.

Raw TypeId inequality does not prove that independently registered structural
returns differ. The new refusal therefore excludes structural, nominal,
refined, dynamic, bottom and unresolved return types. No shape-based nominal
equivalence or general private-symbol isolation is claimed. The historical
C1/C2 statements below describe earlier source, not completion of those gaps.

The real Rust owner integration target `return_only_collision` constructs HIR
fixtures and calls the production MIR lowerer. Its five unchanged tests cover
primitive return-only refusal, identical-signature compatibility,
parameter-distinct mangling and independently registered equivalent array and
tuple returns. They model the flattened-name boundary; they do not exercise a
complete cross-module import/JIT/native application pipeline.

Actual execution on source `aedc3c43d6f1f562a1bfb3cb7370b6ae0072850f`, target
`x86_64-pc-windows-gnullvm`, package `simple-compiler`, no default features:

| Observation | Executed | Passed | Failed | Rust test exit |
|---|---:|---:|---:|---:|
| Pristine owner | 5 | 4 | 1 expected | 101 |
| Reviewed primitive refusal | 5 | 5 | 0 | 0 |

Only `return_only_collision_is_rejected_before_last_write_wins` failed on the
baseline at its `return-only collision must fail` assertion. Both phases built
the actual integration binary, selected it from Cargo JSON and listed exactly
the five named tests; none were ignored/measured/filtered. The owned watchdog
reported complete/exit0, RSS enforcement at 8,000,000 KiB and quiescent=1 for
both phases. Sampled peak RSS was 3,156,604 KiB baseline and 3,145,612 KiB fixed.
No Rust-seed Simple CLI fallback or test rerun supplied these observations.

Exact public identities (SHA-256):

- Baseline owner: `ff2cd0323dbbe46273c3b7994ef0fc3092b88879c01647d88e2deb095be355a1`.
- Fixed raw LF owner: `8a3f5781b1ad5940445115c2be869a43250f6c631ea59622b72e5b6e1e8abdea`.
- Unchanged five-test fixture: `083fe506a8c9e63fc1df68e485b88b276879d292c910c5d8c943abe72ee6b727`.
- Preserved baseline executable: `38f41232aad75cc04777e99284db6f6153a6c1dd71c827ad576fbde396e8fe49`.
- Preserved fixed executable: `0a9c63bf23004bf6be5f50a070001609bb707206daea7052e7a5c802e1fc2fa3`.

Baseline/fixed inputs, actual executables, raw test logs and opaque linker
captures are retained locally; private environments/captures are not published.
Two prelaunch harness failures remain recorded and are not compiler test
failures or passes. Independent Astra source, baseline and terminal component
reviews passed. This is component evidence for the scoped refusal, not a
self-hosted CLI admission, MCP smoke, full-suite or complete C1 qualification.

- **ID:** private_symbol_collision_sshd_four_names_2026-07-28
- **Date:** 2026-07-28
- **Status:** closed (2026-12-14 rc-74 wave8-lane4: HIR 57ba882f8a8 + C1 b1ec3972d11 + C2 10e216d19f8c in da3618d33f/ffd2e4361888, 0 @workaround remain; LLVM native probes exit=0 + bin/simple JIT exit=0; private_glob_import_module_local_resolution_spec 6/6 PASS + private_symbol_collision_sshd_prevention_spec 2/2 PASS). Previously: wait-verify — C1 and C2 LANDED in the Rust seed source (verified by inspection
  2026-11-25 — see note at end); the "C1/C2 still OPEN" wording in the
  2026-08-09 entry below is stale. Behavioral re-verification is blocked on
  this host (no cargo/Rust build in this lane). Source-side renames landed
  2026-08-09; `_u8_at`, `_cswap_pair`, and `_ladder_step` are **no longer present** in
  `curve25519_smalllimb.spl` at all (superseded by unrelated refactoring —
  `_u8_at_i`, `fe_cswap`; no separate `_ladder_step` helper remains), so those
  3 of 4 collision groups are already gone. The 4th (`_hex_digit`, 11
  definitions) still had the encoder/decoder split from "Proposed remedy"
  below applied in this pass: the three `(text)->i64` decoders
  (`embedded_certs.spl`, `protocol.spl`, `wm_quality_contract.spl`) renamed to
  `_hex_digit_from_char`, and the odd `(u8)->u8` variant
  (`dual_backend.spl:89`, dead code — no in-file callers) renamed to
  `_hex_digit_byte`. Verified via targeted `bin/simple compile --emit-mir` on
  each touched file: no `_hex_digit`-related
  `compiler_cross_module_private_symbol_collision` warning remains (other,
  unrelated collision warnings like `_css_var`/`compress_block`/`shell` in
  `wm_quality_contract.spl` are pre-existing and out of scope). The remaining
  7 `_hex_digit(i64|i32)->text` encoder definitions still share a name and
  will still warn if wildcard-imported together, but per the verdict below
  they agree on every in-range input, so this residual collision is the
  documented **benign** class, not the encoder/decoder cross-direction hazard
  this pass closed. C1 (include return type in the dedup key) and C2 (make
  `candidates.last()` a hard error) remain unapplied Rust-seed changes.
- **Parent:** `compiler_cross_module_private_symbol_collision_2026-06-16`
- **Severity:** HIGH for the general mechanism (silent wrong answer, exit 0, JIT only).
  LOW for these four specific names — see verdict.

## Verdict summary

1. The collision mechanism **is a real silent wrong-answer defect on the JIT**
   (default engine). Reproduced from scratch. The interpreter is **correct**.
2. For the four sshd names specifically, the collisions are **currently benign**:
   every colliding pair differs in *parameter* types, which is exactly what the
   `$dupN` mangling keys on, so call sites resolve by exact match. And all
   `_hex_digit` definitions **agree on every in-range input** within their
   direction.
3. Therefore symbol collision is **NOT** a second cause of the `f`-read-as-`e`
   hex bug. That attribution to the seed parser stands. These four warnings are
   advisory **today**, but they sit one edit away from the live hole (below).

## 1. Enumeration (owned `src/**`, vendor excluded)

### `_hex_digit` — 11 definitions, 4 distinct signatures

| Signature | Files | Returns |
|---|---|---|
| `(i64) -> text` | `src/os/apps/sshd/ssh_hex.spl:1`, `src/lib/common/crypto/types.spl:37`, `src/lib/common/crypto/typed/ctypes.spl:15`, `src/lib/common/privilege/store.spl:40` | nibble → lowercase hex char (if/elif chain) |
| `(text) -> i64` | `src/os/kernel/net/embedded_certs.spl:9`, `src/app/ui.ipc/protocol.spl:428`, `src/app/ui.web/wm_quality_contract.spl:627` | hex char → nibble value (case-insensitive) |
| `(i32) -> text` | `src/os/tools/shell/hexdump/hexdump_tool.spl:58` (`digits.char_at(n & 0xF)`), `src/lib/gc_async_mut/gpu/browser_engine/chrome_webgpu_draw_evidence.spl:85` (match arms) | nibble → hex char |
| `(u8) -> u8` | `src/os/crypto/dual_backend.spl:89` | nibble → ASCII **byte** (`0x30+n` / `0x61+n-10`) |
| `(i64) -> text` (variant) | `src/compiler/70.backend/linker/macho_parser.spl:80` | as above, but **fallthrough `return "f"`** — any `v > 15` also yields `"f"` |

**Do they disagree?** No, not on valid input. All four `(i64)->text` bodies map
14→`"e"`, 15→`"f"`; both `(i32)->text` bodies likewise; all three `(text)->i64`
bodies map `"e"/"E"`→14, `"f"/"F"`→15. Verified by reading each body's 14/15
arms. Only out-of-range differences exist: `hexdump_tool` masks (`n & 0xF`),
`macho_parser` returns `"f"` for anything ≥14 that isn't 14, others return
`"?"`/fall through. **No probe needed — they are input-equivalent in range.**

### `_u8_at` — 30+ definitions, 2 distinct signatures

- `([u8], u64) -> u8` — the overwhelming majority: all of `src/os/apps/sshd/*`
  (`ssh_mac`, `ssh_transport`, `ssh_packet`, `ssh_cipher`, `ssh_cipher_live`,
  `ssh_kex_primitives`, `ssh_session_helpers`), all of `src/os/crypto/*`
  (aes*, camellia, aria, zuc, sha256, whirlpool, ocb3, snow3g_sr, ed25519,
  rsa_fallback, …), `src/os/tls12/*`, `src/os/tls13/*`,
  `src/os/services/nvfs/core/crypto/aes128_gcm.spl:29`,
  `src/lib/common/crypto/aes_gcm.spl:19`. Returns `buf[idx]` bounds-guarded.
- `([u8], i64) -> u8` — **`src/os/crypto/curve25519_smalllimb.spl:15`** (sole
  outlier; `i64` index instead of `u64`).

The warning is caused entirely by that one outlier.

### `_cswap_pair` — 2 definitions

- `src/os/crypto/curve25519_smalllimb.spl:523` —
  `([u64],[u64],[u64],[u64], i64) -> X25519Swap4` (named struct)
- `src/os/crypto/curve25519.spl:409` —
  `(Fe25519,Fe25519,Fe25519,Fe25519, u64) -> (Fe25519,Fe25519,Fe25519,Fe25519)` (tuple)

Both conditional-swap the two projective point pairs; same arity (5).

### `_ladder_step` — 2 definitions

- `src/os/crypto/curve25519_smalllimb.spl:528` — `([u64] x5) -> X25519Step4`
- `src/os/crypto/curve25519.spl:446` — `(Fe25519 x5) -> (Fe25519 x4)`

Both are the Montgomery ladder differential-add-and-double step; same arity (5).

## 2. Mis-dispatch verdict — CONFIRMED on JIT, CLEAN on interpreter

Probe: `build/symcol_probe/` (`r_a.spl`, `r_b.spl`, `r_main.spl`). Two modules,
each with a private `_hex_digit`, **identical parameter types, differing return
types** (`(i64)->text` vs `(i64)->i64`), wildcard-imported (`use X.*`) so the
loader flattens them into one namespace.

```
$ bin/simple run r_main.spl          # JIT (default)
warning: private helper `_hex_digit` has 2 co-compiled definitions ... [compiler_cross_module_private_symbol_collision]
b_val(15) expect 1500 => 1500
EXIT=0
                                     # a_val(15) line SILENTLY DROPPED

$ SIMPLE_EXECUTION_MODE=interpreter bin/simple run r_main.spl
a_val(15) expect f    => f           # CORRECT
b_val(15) expect 1500 => 1500
```

| Engine | Result |
|---|---|
| **JIT (default)** | **MIS-DISPATCHES.** `a_val` binds to the `(i64)->i64` body; the text interpolation of the resulting i64 collapses and the whole `print` line vanishes. **Exit code 0. No error. Silent.** |
| **Interpreter** | Correct. Both calls hit their own module's helper. |

Note the inversion of the usual assumption: the interpreter's `func_table` is a
bare-name last-write-wins map (`src/compiler/10.frontend/core/interpreter/eval_tables.spl:172`)
and *should* be the fragile one, but in practice import scoping keeps it right;
the JIT's mangling scheme is what leaks.

### Root cause of the JIT hole

`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:1234-1260` builds
`private_dup_overloads` from **parameter types only** — the return type is not
part of the key:

```rust
let sig: Vec<TypeId> = func.params.iter().filter(|p| p.name != "self").map(|p| p.ty).collect();
...
if sigs.len() < 2 || sigs.iter().all(|s| s == &sigs[0]) {
    continue;   // "last-write-wins stays observably equivalent" — FALSE when returns differ
}
```

When two definitions share parameter types but differ in return type, no `$dupN`
variants are emitted at all and one body is silently overwritten. The comment
asserting observable equivalence is wrong.

Second, weaker hole at the call site
(`src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs:557-577`):
resolution is exact-param-type match, then `by_arity` (only if it singles out
**one** candidate), then an explicit `candidates.last()` fallback — i.e.
deliberate last-write-wins. Every one of the four names has **all candidates at
the same arity** (`_hex_digit` arity 1; `_u8_at` arity 2; `_cswap_pair` and
`_ladder_step` arity 5), so `by_arity` can never disambiguate any of them. They
are protected *solely* by exact param-type match. Any call site where an
argument infers as `Any`, or where an integer width is inferred differently than
declared, drops straight to `candidates.last()` and gets the wrong body.

## 3. Independence from the parser bug

**Independent mechanism, but NOT a second cause of the observed hex bug.** The
reported symptom (every `f` decoded as `e`) cannot be produced by any dispatch
choice among the enumerated definitions, because every `_hex_digit` body agrees
on `"e"`→14 and `"f"`→15. A cross-direction mis-dispatch (a `(text)->i64` call
landing on `(i64)->text` or `(u8)->u8`) would produce garbage or a crash, not a
consistent off-by-one. The seed-parser attribution stands unchallenged.

## 4. Proposed remedy — NOT applied

Compiler-side (file separately, do not touch while lanes are live):

- **C1 (real bug):** include the return type in the `private_dup_overloads`
  signature key in `lowering_core.rs`, so return-type-only collisions also get
  `$dupN` variants. This is the confirmed silent-wrong-answer hole.
- **C2:** make the `candidates.last()` fallback in `lowering_expr_call.rs` a hard
  compile error rather than a silent guess. A guess here is unrecoverable.

Source-side renames to defuse these four warnings (each is a one-file, one-symbol
change; **proposed, not done**):

| Rename | Where | Defuses |
|---|---|---|
| `_u8_at` → `_u8_at_i` | `src/os/crypto/curve25519_smalllimb.spl:15` (sole `i64`-index outlier; ~4 call sites in that file) | `_u8_at` entirely |
| `_cswap_pair` → `_cswap_pair_limb`, `_ladder_step` → `_ladder_step_limb` | `src/os/crypto/curve25519_smalllimb.spl:523,528` | both, entirely |
| `_hex_digit` → `_hex_digit_byte` | `src/os/crypto/dual_backend.spl:89` (the odd `(u8)->u8` one; already has a `_hex_digit_text` sibling, so the name is misleading anyway) | removes the most-divergent variant |
| `_hex_digit` → `_hex_from_char` | the three `(text)->i64` decoders (`embedded_certs.spl:9`, `protocol.spl:428`, `wm_quality_contract.spl:627`) | splits encoder/decoder namespaces — highest value, since the two directions sharing one name is what makes a fallback hit catastrophic |

Recommended order: the three `curve25519_smalllimb` renames first (fully removes
3 of the 4 warnings, single file, no cross-module churn).

## Reproduction

`build/symcol_probe/` — `r_a.spl` / `r_b.spl` / `r_main.spl` is the minimal
mis-dispatch case. `mod_a/b/c.spl` + `main.spl`/`main2.spl` and
`chain_a/b.spl` + `chain_main.spl` are negative controls: **selective (`use m.f`)
and plain (`use m`) imports do not flatten**, emit no warning, and dispatch
correctly on both engines. Only wildcard `use m.*` (and the spec harness's
equivalent) triggers the flattening that exposes the bug.

## Host-environment classification (2026-09-18)

Audited by the fix-pipeline classification review: **seed-owned** — seed-owned. This row is not executable on the macOS aarch64 host fix lane; it resumes when the blocking condition clears.

## Verification 2026-11-25 (p2w4-al lane, Windows host) — C1/C2 landed in source

Code inspection at release/1.0.0 HEAD shows both compiler-side remedies are
present in the Rust seed source, superseding the "C1/C2 still OPEN" wording
in the 2026-08-09 status entry:

- **C1 (return type in the dedup key):** `lowering_core.rs:2098-2164` builds
  `returns_by_signature` keyed on `(name, param TypeIds)` and computes a
  `canonical_return_type_key` (structural key covering primitives, text,
  char, int widths, arrays, tuples, pointers, and nominal struct/enum names;
  dynamic/unknown types stay exempt), so return-type-only collisions no
  longer fall through as "observably equivalent". The 2026-11-10 section
  above documents the executed 5-test owner-integration evidence for the
  primitive subset.
- **C2 (silent `candidates.last()` fallback removed):**
  `lowering_expr_call.rs:1016-1054` resolves a colliding call by exact
  param-type match, then unique-arity match, then an extern decl of the same
  name — and otherwise returns a hard `MirLowerError::Unsupported`
  "ambiguous call to `<name>`" compile error (citing owner decision
  2026-11-09), instead of the deliberate last-write-wins guess this record
  documents.

Behavioral verification is NOT claimed: this lane forbids cargo/Rust builds,
so the seed could not be rebuilt or its test suite run here. The residual
language-level items (general private-symbol isolation, structural-return
coverage limits noted in the 2026-11-10 section) remain as recorded there.

## 2026-12-08 ARM64 Linux verification (A2-V8)

- **Status:** `wait-verify`
- `test/01_unit/compiler/35.semantics/private_glob_import_module_local_resolution_spec.spl` (`--mode=interpreter`): timed out at 54–55s (`rc=124`, in-process HIR lowering).
- Rust seed C1/C2 rebuild, native JIT verification, and second distinct `.spl` spec remain pending.
