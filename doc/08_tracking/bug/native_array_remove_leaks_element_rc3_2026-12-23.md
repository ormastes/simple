# Native: the element that `xs.remove(i)` returns is never released with SIMPLE_NATIVE_TEXT_RC=3

**Status:** FIXED (P2, verified 2026-12-27 on rc.86 LLVM `SIMPLE_NATIVE_TEXT_RC=3`: 100k rounds flat at 1388 KB peak RSS; `native_array_remove_rc3_spec.spl` 4/4 PASS, `native_array_remove_rc3_prevention_spec.spl` 2/2 PASS)
**Date:** 2026-12-23

200,000 rounds of a loop that fills a `[text]`, takes one element out and drops it, `SIMPLE_NATIVE_TEXT_RC=3`, this tree's lowering
linked with the C runtime (linux aarch64):

| Element taken with | Growth of the process, pages |
| --- | --- |
| `remove(0)`, before `eb7b6cc9e8e` | 12,158 |
| `remove(0)`, after it | 12,159 |
| `pop()` | 27 |

The values and the array that stays are right, and nothing is freed twice, also with `MALLOC_PERTURB_`. So it is only a leak, it is
older than the repair of `native_array_remove_returns_tagged_word_2026-12-23`.
Wanted: the result of `rt_array_remove` is an owned word, as the result of `pop` is, and is released at the end of its owner.
