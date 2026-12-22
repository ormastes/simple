# Native code of rc-1.0.0-rc.82: generic `Result` payload and `Some([])`

- **Status:** open; seen in rc.82 only, not checked on a newer self-hosted compiler
- **Found:** 2026-12-23, linux-x86_64, media editor

| Program | Interpreter, JIT | Native rc.82 |
|---|---|---|
| `fn pass_on<T>(r: Result<T, text>) -> Result<T, text>` that matches and rebuilds `r`, given `Ok(576)` | `Ok(576)` | `Ok(72)` |
| a `[u8]?` function that returns `Some([])`, then `.?` or `.is_some()` | present | SIGSEGV at address 0x3 |

A third difference, truncated fractions, is the known
`llvm_float_truncated_across_blocks_2026-12-22`. Its fix (`2db85905710`) is newer than rc.82.

Recheck all three with the next release. The media editor tests its own arithmetic at start
(`src/media/self_check.spl`) and opens no project in a build that fails.
