# Crypto functions wrote to plain array parameters: wrong SHA-512 and lost wipes under `simple run`

- **Status:** fixed in `src/lib/common/crypto` on 2026-12-29; see [Still open](#still-open)
- **Severity:** P1: under `simple run` every SHA-512-family result was wrong and one wipe cleared a copy
- **Found:** 2026-12-29, rc-1.0.0-rc.87 linux-x86_64, `simple run --mode=interpret` and `--mode=jit` (rc.87 may
  fall back to the interpreter in that mode, so the JIT engine itself is not proven either way). Native builds
  were right, which is why the native known-answer runs of the same day did not show it.

A function that writes elements of an array parameter changes its caller's array only when the parameter is declared
`mut`. Without `mut`, under `simple run` the write stays in the callee, while native code writes through to the caller
(`doc/07_guide/language/value_semantics_by_engine.md`, REQ-MC-002). Measured on rc.87, same result with both `--mode` values:

| callee | caller's array after the call |
|---|---|
| `a[0] = 9` on a plain `a: [u8]` or `[u64]` | unchanged |
| `a.push(9)` on a plain `[u8]` or `list` | unchanged |
| the same on `mut a` | changed |
| a plain parameter handed on to a `mut` parameter | unchanged |
| `mut a`, `mut b` given the same array; write `a[0]`, read `b[0]` | the new value: `mut` is a reference, not copy in and copy out |

The functions below relied on the native behaviour.

| function (before) | under `run` |
|---|---|
| `sha512_family_compress`, `_sha512_load_block`, `sha512_family_absorb` (`sha512.spl`) | the caller's state stays the IV: `sha512_bytes("abc")` starts 106 9 230 103, not 221 175 53 161. SHA-384, SHA-512/256, their HMACs, the streaming hasher, Ed25519 and PBKDF2-SHA-384/512 are built on these |
| `_pbkdf2_s5_pad_state`, `_pbkdf2_s5_fixed`, `_pbkdf2_s5_iterate`, `_pbkdf2_s5_block` (`pbkdf2.spl`) | pad states and T blocks do not reach the caller |
| `_raw_append_text`, `_raw_append_length`, `_raw_append_bytes_field` (`x25519_mlkem768/raw_workload_binding.spl`) | nothing is appended: the binding is the SHA-256 of an empty buffer for every input |
| `_raw_wipe` (same file) | clears a copy, the secret stays |
| `_lane_to_bytes_le` (`ml_dsa_sample.spl`) | appends to a copy of the list |
| `_put_le_u64` (`chacha20_poly1305.spl`), `_lane_to_bytes_le` (`sha3.spl`); neither has a caller | appends to a copy |

A wipe helper without `mut` is the quiet case: no known-answer test sees it.

## Origin

Not PR #21901 and not PR #22149. `sha512.spl` as it was before each of them, before `a99894a2c2d`, and in the oldest
commit of this repository (`7a26d97c111`, the squashed history before 2026-12-18) gives the same bare IV for "abc"
under rc.87 `run` (`--mode=interpret` for all four, also `--mode=jit` for the oldest and for the one before #22149). All four already wrote
`st[0] = st[0] + a` to a plain `st` parameter. The compiler says so on every run
(`[W-PARAM-WRITE-NO-MUT] ... parameter st of sha512_family_compress is changed without mut`), and
`scripts/check/plain_param_mutation_baseline.txt` listed these sites as grandfathered. The Rust seed still lets such a
write reach the caller (`seed_plain_list_param_write_reaches_caller_2026-12-25.md`), so the code was right on the
engines it was written on. `simple test` is not part of the rc.87 bootstrap package, so the SHA-512 specs were not run
on it.

## Fix 2026-12-29

Every function in `src/lib/common/crypto` that fills an array for its caller declares that parameter `mut`: the
functions in the table above. The list comes from the compiler's own `W-PARAM-WRITE-NO-MUT` warnings (kinds `element`,
`push` and `pass_on`) over a program that imports every module of the directory, not from a text search. Their rows
are removed from `scripts/check/plain_param_mutation_baseline.txt`.

`_raw_list_bytes` in the raw workload binding also read its list with `values.get(index)`, which under `run` stops
with `invalid operands for <`; it reads `values[index]` now. Without that the binding could not be run at all.

Left without `mut` on purpose, because they work on their own copy and return it, and the caller assigns the result:
`_put_le_u32` (`poly1305.spl`) and `xxhash64_update` (`xxhash.spl`).

Regression test: `test/01_unit/lib/crypto/sha2_nist_vectors_spec.spl`, "Writes to array parameters reach the caller".

## Still open

- `src/os/crypto/poly1305.spl`: `poly1305_mac` hands its plain `key` to a `mut` parameter of `poly1305_init`
  (compiler warning, kind `pass_mut`). `src/os` is frozen here.
- Under `run` a callee's write to a plain array parameter does not show in the caller (the first table), so the
  interpreter keeps a second value somewhere, at the latest from the first write. Library code cannot wipe it. When
  and how the copy is made was not measured; only native memory was searched for secrets.
