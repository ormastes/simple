# ROOT CAUSE FOUND: `u8.to_i64()` mis-dispatches to `VfsFileSize.to_i64()` (method-name collision)

**Status:** wait-verify (2026-12-17 ARM64: `u8_to_i64_vfs_collision_spec.spl` 2/2 PASS, `bf9_sshd_byte_pack_and_text_spec.spl` 3/3 PASS, Stage-2 LLVM `b4_probe` `RUN_RC=0`; awaiting x86_64 freestanding QEMU/baremetal `ssh_multi_cmd.shs` + `scp_retrieve_over_ssh_uefi.shs` and Stage3 disassembly verification)
**Reconciled:** 2026-11-09

## Corrective review of PR #8095

The shard closure in PR #8095 relied on the September 16 normalization banner
below. It missed the newer November 4 investigation and November 5 `mirp2-G`
report, which explicitly leave the frontend method-name collision open and
require an HIR method-resolution regression plus native evidence from the
full freestanding closure. The shard is reopened without changing its
severity or other bug-row fields. Historical entries are preserved; this
correction supplies no new runtime result and makes no fix claim.

## Closed 2026-09-16 — ...init.VfsFileSize`, so `.to_i64()` resolved to the primitive conversion. The full sshd/OS c

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

**Target:** `native-build --backend cranelift --target x86_64-unknown-none`
(SimpleOS freestanding). **Status:** ROOT-CAUSED via asm dump. NOT a backend
codegen bug and NOT "reassignment drops BYTE_PACKED" — it is a FRONTEND
method-resolution collision. Workaround (`.push`) landed and verified.

## Root cause (proven by disassembly)

`objdump` of `_build_channel_data_stable` in the miscompiled (reassignment) scp
kernel shows the data loop's `_u8_at(data,i).to_i64()` compiles to:
```
call _u8_at                      # -> u8 byte in rax   (0x1ba033)
call services__vfs__vfs_boot_init__VfsFileSize.to_i64   # (0x274902)  <-- WRONG
call rt_push_byte(payload, rax)  # (0x1277b0)
```
`_u8_at` returns `u8`; its `.to_i64()` should be the primitive u8→i64 conversion.
Instead it bound to `VfsFileSize.to_i64()` (`src/os/services/vfs/vfs_boot_init.spl:77`,
`me fn to_i64() -> i64: self.bytes`). That method treats the small byte value
(0-255) as a `VfsFileSize` pointer and returns `self.bytes` (a field load off a
tiny address) → garbage (the `0x53` fill). This is a `to_i64` method-NAME
collision: the resolver picked the user-class method over the primitive
conversion.

## Why every earlier observation fits

- `.push(_u8_at(data,i))` is correct because it takes the `u8` directly — there
  is no `.to_i64()` to mis-resolve. (Not because reassignment is unsafe.)
- The three standalone probes PASSED because their entry-closure did not pull in
  `services.vfs.vfs_boot_init.VfsFileSize`, so `.to_i64()` resolved to the
  primitive conversion. The full sshd/OS closure DOES include `VfsFileSize`,
  which is exactly why the bug is "context-dependent."
- Real-code revert reproduced the `0x53` garbage (sha `f496977c`); `.push`
  restores byte-exact (`d0c481d8`).

## The actual fix belongs in method resolution

Primitive `.to_i64()` (u8/i32/… → i64) must not be shadowed by a same-named
user-class method (`to_i64`) that happens to be in the module closure. Fix in the
HIR/type-check method resolver (receiver-type-strict dispatch), NOT the cranelift
backend. A same-name-collision hazard is already noted for the interpreter
(global method registry); this is the native-codegen analogue.

## Symptom (in the real code)

`_build_channel_data_stable` in `src/os/apps/sshd/ssh_session.spl` built the SSH
channel-data payload with `payload = rt_push_byte(payload, _u8_at(data,i).to_i64())`
in a loop. A 712-byte `getfile /hello.o` response was delivered as `0x53`-garbage
(`7c9a419a5353…`, sha `f496977c…`) while small handshake/exit packets from the
same builder delivered fine — which is why the SSH session worked and masked it.
Switching the data loop to `payload.push(_u8_at(data,i))` made the delivered object
BYTE-IDENTICAL to disk (sha256 `d0c481d8…90a8c39b`, host-links + runs == exit 7).
Landed `cd0418ee39cb`.

## Proof it is REAL (real-code revert)

Reverting ONLY the data loop back to the `rt_push_byte(..)` reassignment +
`.to_i64()` form (`.push` → reassignment), rebuilding the scp kernel, and rerunning
getfile reproduced the exact `0x53`-garbage (`f496977c…`). Restoring `.push`
restores byte-exact. So the `.push` fix is genuine and the reassignment form is the
trigger IN THIS CONTEXT — not a coincidence.

## …but NOT minimally reproducible — three probes all PASSED

Faithful freestanding probes (`pushbyte_probe_entry.spl`, booted under QEMU) could
NOT reproduce the corruption. All read back CORRECT content at 712 bytes:
1. reassignment build (small header + 712-byte data loop), content via native index;
2. same, reading via `_u8_at` (`rt_bytes_u8_at(..).to_u8()` extern) instead of index;
3. the EXACT real expression — `data` itself reassignment-built, read via
   `_u8_at(data,i).to_i64()` (the double-cast on the extern u8 return), reassign-built
   `payload`. All → correct.

So plain "reassignment drops BYTE_PACKED for large arrays" is NOT the mechanism
(that form works in isolation). The corruption emerges only in the full sshd frame
— deep call stack, high register pressure, and interaction with live session/cipher
state — which a standalone entry does not reproduce. A cranelift-lowering fix needs
a repro that captures that context; it has not been found.

## What was ruled out this arc (all disproven by repro)

- chained `x.len().to_u32()` mis-lowering (retracted;
  `x64_freestanding_chained_len_cast_miscompile.md`);
- non-persisting nested-`me` mutation;
- the `do_version_exchange` chained-cast / rt_bytes_slice note
  (`x64_freestanding_do_version_exchange_note_not_a_bug.md`);
- plain `rt_push_byte` reassignment and the `_u8_at(..).to_i64()` extern double-cast
  in isolation (this doc).

The ONE confirmed-real defect is the context-dependent corruption above; the pragmatic,
verified fix is `.push` at the call site.

## Related

`_copy_bytes_stable` (`ssh_session_helpers.spl`) already documents this hazard
and uses `.push` deliberately — the general fix is to make the
extern-`[u8]`-return-into-`[u8]`-local reassignment preserve the packed
representation in the cranelift lowering, so `rt_push_byte`-style helpers are
safe again. The separately-retracted
`x64_freestanding_chained_len_cast_miscompile.md` was a mis-attribution of THIS
corruption to a chained cast.


## mirp2-G 2026-11-05: left open

Ledger row is `fixing`; doc banner says closed. The defect is a frontend
method-name collision (`u8.to_i64()` bound to `VfsFileSize.to_i64()`), not
extern ABI, and only reproduces in the full freestanding sshd closure. Not worked
this session (freestanding x86_64 QEMU lane, out of family G scope). Next step:
an HIR method-resolution spec where a user class defining `to_i64` is in scope and
`u8.to_i64()` must stay the primitive conversion.

## 2026-11-10: LLVM import resolver sibling repaired; native acceptance remains open

The current LLVM native import resolver had a directly reproducible owner-loss
path: `resolve_name_variants("u8.to_i64", ..., import_map)` discarded the
numeric qualifier and accepted a bare `to_i64` import belonging to
`VfsFileSize`. Its existing builtin-owner guard covered collections and text
but omitted all ten canonical numeric owner names emitted by MIR.

The guard now includes those numeric owners. Exact owner-qualified import
spellings still resolve, as do authored nonnumeric receiver imports. Four
unit tests in `pipeline/native_project/imports.rs` cover numeric collisions in
both import maps, a legitimate numeric-owner import, an authored custom-owner
import, and the existing collection-owner guard. HIR canonicalizes aliases
such as `int`/`float` before MIR emits the owner name.

On Windows, the exact production helper and resolver functions plus their
unit tests were compiled with `rustc --test --edition 2021`, without replacing
any helper dependency: before the guard change, 3 passed and the numeric
collision test failed; afterward, all 4 passed. This is direct owner-level
unit evidence. The full compiler crate and native freestanding closure were
not built for this check.

This patch repairs the LLVM sibling path, not proof of the original
Cranelift/full-sshd acceptance. The original `.push` workaround remains in
place. The record stays open for the rebuilt-producer HIR/native disassembly
and full SSH byte-equality evidence described above.

## BF-9 Update (2026-11-26) — OS-side `rt_push_byte` removal & verify waiting (`fix-implemented-verification-pending`)

- **OS-side fix**: Removed all remaining `rt_push_byte(...)` reassignments and colliding `extern fn rt_push_byte` / `export use ... rt_push_byte` declarations across `src/os/apps/sshd/sshd.spl` (`_sshd_tokenize_command`), `src/os/apps/sshd/ssh_session.spl` (`_live_openssh_client_version_bytes`), `src/os/apps/sshd/ssh_session_helpers.spl` (`_copy_prefix_stable`, `_build_plain_packet_header`, `_push_u32_be_stable`, `_build_channel_*_stable`), and `src/os/apps/sshd/ssh_session_channel.spl` (`_build_channel_data_stable`, `_scp_*`), replacing them with direct `.push(... as u8)` calls preserving `BYTE_PACKED` layout.
- **Host spec**: `SIMPLE_LIB=src bin/simple test test/01_unit/os/kernel_bf9/bf9_sshd_byte_pack_and_text_spec.spl --mode=interpreter` -> `3 examples, 0 failures`.
- **QEMU/baremetal verification pending**:
  ```sh
  sh scripts/os/ssh_multi_cmd.shs && sh scripts/os/scp_retrieve_over_ssh_uefi.shs
  ```

## 2026-12-17 — ARM64 HIR Regression Spec & Stage-2 LLVM Coexistence Check (`c9b05a404d3`)

- **HIR / type-inference inspection (`src/compiler/30.types/type_infer/inference_expr_calls.spl:273-450`):** `infer_method_call` scopes method lookup through `owner::sym_name::method_name` only when the receiver type resolves to `Named` (`VfsFileSize`), so `VfsFileSize.to_i64()` never shadows primitive `u8.to_i64()` in the frontend resolver.
- **Added HIR + runtime regression spec:** `test/01_unit/compiler/hir/u8_to_i64_vfs_collision_spec.spl` verifies `HirLowering` + `resolve_methods_quiet` (`0` errors, `VfsFileSize.to_i64()` -> `instance:*`, `u8` / `[u8]` -> `unresolved`), `resolve_methods` (`2` loud unresolved errors for untyped `u8` / `[u8]`, never mis-bound to `VfsFileSize.to_i64`), and runtime coexistence (`4096`, `0, 65, 173, 255`): **2 total, 2 passed, 0 failed** (`2162ms` via `simple-seed-tip --mode=interpreter`).
- **Existing specs verified on ARM64 seed:** `test/01_unit/os/kernel_bf9/bf9_sshd_byte_pack_and_text_spec.spl` (**3/3 PASS**) and `test/01_unit/compiler/unsigned_to_i64_spec.spl` (**2/2 PASS**).
- **Stage-2 ARM64 LLVM coexistence probe (`9320c88e`, `b4_probe`, sha256 `131cd323d5f9851a9705cb777e150a5063a7ea71dac7226e265ba2e3d4b19e83`):** `BUILD_RC=0` (`0:15.06` wall, `747952 KB` RSS), `RUN_RC=0` (`1100 KB` RSS), output `vfs=4096 p=0,65,255 a=0,90,173,255`.
- **Disposition:** Held honestly at `verification_pending`: `x86_64` baremetal QEMU (`scripts/os/ssh_multi_cmd.shs`, `scripts/os/scp_retrieve_over_ssh_uefi.shs`) and Stage-3 `_build_channel_data_stable` disassembly remain unrun on `linux_aarch64`.


## Verification Update (2026-12-18, `qsw-q2`, `wsl_ubuntu_p2_x86_64`, `CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6`)

- **Checks run (WSL `ubuntu-p2`):** Confirmed `scripts/os/ssh_multi_cmd.shs` and `scripts/os/scp_retrieve_over_ssh_uefi.shs` remain blocked by missing `src/compiler_rust/target/release/simple`, `sshpass`, and OVMF guest kernel.
- **Disposition:** Held honestly at `verification_pending`.
