# Native: `fold` with a list accumulator keeps more memory than a loop

Status: open. Severity: P3.
Found in review 157, native LLVM, linux aarch64: 200,000 folds that build a list
of three texts with `a + [x + "!"]` peak at 209 MB; the same loop written by hand
peaks at 80 MB. Before the fold repair the program crashed, so there is no older
value to compare with. Text accumulators: 68 MB, by hand 47 MB.
