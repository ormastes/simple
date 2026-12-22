# Comparing an imported enum fails native code generation

**Status:** open. Found 2026-12-22.

**Owner:** compiler, native enum lowering.

An ARM64 `native-build` whose import closure includes
`src/os/kernel/fs/fat32_capsule_mount_owner_v1.spl` fails with:

```text
enum construction: missing runtime identity for 'os.kernel.fs.fat32_atomic_replace.AtomicReplaceRecoveryLevel'
```

Line 544 of that file compares `caps.level` with
`AtomicReplaceRecoveryLevel.RecoverableReplaceV1`. The enum is declared in
`src/os/kernel/fs/fat32_atomic_replace.spl`. The compiler was the admitted
Stage 2 (sha256 `77ef6faed7fd5554...`), backend `llvm`, target
`aarch64-unknown-none`.

This has not been reduced to a small case. The power-cut probe avoids it by not
importing the module, so the capsule mount owner is not covered on ARM64.
