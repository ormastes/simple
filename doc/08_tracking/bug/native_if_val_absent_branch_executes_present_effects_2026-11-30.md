# Native `if val` executes present-branch effects for an absent key

Recorded 2026-11-30 on AArch64 with NVIDIA GB10. Reproduced with the retained self-hosted Stage 2 producer. The current compiler still needs a separate regression run.

The [strict mixed fixture](../../../test/fixtures/processing_strict_group_u32/main.spl) fed actual results through grouped count, a trailing window, Tile GEMM and a scan on one SOSIX ready scope. The scan correctly returned ordinals 1 and 2. The last group should classify their original keys as missing and present zero. Its first group instead contained a present key.

The failing source was `29ffbc775ce`, with fixture SHA-256 `6f5242031bffa3839031343251269d55ee628f53a84e9474e454292caf8f6a2e`. It included this source pattern.

```simple
val key = first.groups[ordinal].key
if val value = key:
    keys.push(value)
    key_present.push(true)
else:
    keys.push(0xffffffffu32)
    key_present.push(false)
```

The strict Vulkan executable compiled with producer SHA-256 `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0`. The original stripped executable `ccafbf1b842ab2e74c5fa7240ea0b2d84a03c93837eaedf0f22d58cf8ca8bf74` reached the final assertion and exited 1. A diagnostic relink used the same 179 retained user objects and the native runtime archive, with a reconstructed hosted entry wrapper and a retained symbol table. It reproduced the failure.

In the diagnostic disassembly of `check_composition`, `rt_is_some` at `0x6db648` returned false for ordinal 1 and true for ordinal 2. The false branch loaded tagged false at `0x6db650` and joined the same block as the present branch at `0x6db550`. Both branches pushed a numeric key and then tagged true at `0x6db568–0x6db570`. The code never pushed the absent-arm poison word or false mask. The CPU oracle for the last submission also saw that altered mask, so byte and device parity passed before the independent missing-key assertion failed.

The retained option trace has SHA-256 `833c2d6ef292f49d75f18ecdba789405ce74ad48081a30037aa4b2c74fee2cbc`. The disassembly has SHA-256 `fa2a7f2b5280d6ee73bc6d75e4795628f618eb30ace787cdcd9e6098c0c5d7d6`. Both are in `/tmp/vulkan-strict-mixed.9aCwbZ`.

The device fixture now derives the presence lane directly and checks the poison word, present zero and observation masks before submission. Keep a compiler-level fixture with the original `if val` spelling. Verify the rich AST retains both arms, each arm emits only its own effects, and the native executable agrees with scalar execution on absent, zero and nonzero keys.
