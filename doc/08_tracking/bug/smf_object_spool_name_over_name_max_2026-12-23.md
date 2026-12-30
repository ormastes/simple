# The SMF object spool cannot store a module with a long name

- **Status:** VERIFICATION PENDING (fixed in source `f08f418f3b540968b6106afbbecef7a3af723681`; the Stage 2 compiler-test gate has not been rerun)
- **Severity:** P1 (stops the Stage 2 compiler-test gate)
- **Component:** `src/compiler/80.driver/driver_build/smf_object_spool_v1.spl`

## Symptom

`compiler_cli_build` of the Stage 2 compiler-test gate failed after 5 h 12 min
(about 1,600 of 4,506 units, macOS arm64, source 67a0e56aaf4):

```
SMF object spool: smf object spool write failed: build.bootstrap.pinned_src.pinned_67a0e56aaf43.build.scv.snapshots.scv_revision_v2_<64 hex>.src.compiler.common.structural_contracts.environment_variant_catalog_policy_bridge_v1 -> build/smf_object_spool/p60275/...
```

## Cause

The spool turns the whole module name into one file name. In the gate that name
starts with the pinned-source and snapshot path, and `_` and `.` become two
characters each. This one was 258 bytes; a file name can have 255 (APFS, ext4,
UFS, NTFS alike). Other modules of the same tree are longer, up to 286.

## Fix

A stem over 200 characters becomes its first 120 plus the SHA-256 of the module
name. Shorter names are unchanged.

## Evidence (2026-12-23, macOS arm64, Rust seed)

`test/01_unit/compiler/driver/smf_object_spool_spec.spl`: 9 of 10 without the
fix, 10 of 10 with it (macOS arm64, Rust seed).

## Evidence (2026-12-23, Lane A9, linux_aarch64, tip seed)

Verified `f08f418f3b540968b6106afbbecef7a3af723681` on `origin/release/1.0.0 @ 417b29c71408fb3fef606a573b895401d896037c`
(tip seed `471f3e48...`, `SIMPLE_LIB=src`, `--mode=interpreter`):
- `test/01_unit/compiler/driver/smf_object_spool_spec.spl`: 10/10 PASS (rc 0).
- Collision audit: `_h` is never emitted by the escaper (`__`, `_d`, `_s`, `_b`, `_c` only), so hashed stems
  (`stem[0:120] + "_h" + sha256(name)`, 186 bytes / 188 bytes with `.o` <= 255) are disjoint from unhashed stems.
- Remaining gate: rerun Stage 2 `compiler_cli_build`.
