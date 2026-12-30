# A self-hosted native build of 241 modules needs more than 8 GB (2026-12-30)

**Status:** open. The rule is that a whole build fits into 6 GB.

**Compiler:** self-hosted Stage 2, built 2026-12-30, sha256 d431057fd662.
**Program:** three lines that call one file-writing function of the SimpleOS file
layer; its closure is 241 modules. `native-build --backend llvm --entry-closure
--target riscv64gc-unknown-none-elf --emit-object`, one worker.
**Result:** ended at a limit of 8 GB after module 152 of 241, 1178 s.

| point | resident |
|---|---|
| all 241 modules through HIR, first batch of code | 4.9 GB |
| 24 modules of code | 5.4 GB |
| 88 modules | 5.9 GB |
| 96 modules | 7.0 GB |
| 152 modules | 7.4 GB |

- **Kept from the start:** two thirds (4.9 GB) are there before most of the code
  is made. That is about 20 MB for each module that is loaded.
- **Growth with each module:** nearly every batch of 8 adds 10 to 100 MB and
  nothing is ever given back; together about 1 GB up to module 152.
- **A few large steps:** the batch with `vfs_boot_state` adds 0.45 GB, the batch
  with `dbfs_driver.device_commit_owner` 1.1 GB. These stay as well.

So both are true: memory is kept, and a few modules take much of it. The largest
part is what the front end keeps. What it is made of has not been measured; the
numbers are the `resident_kib` lines of the build log.

## Measure it again

From a checkout of this repository, with `$OS` a checkout of ormastes/simple-os
and `$SIMPLE` the self-hosted compiler. The first line of output for each batch
is the memory, the second how many modules are done. It took 20 minutes on a
busy host.

```sh
T=$(mktemp -d) && E=examples/09_embedded/simple_os/arch/riscv64/memory_probe.spl &&
sh "$OS/test/03_system/os/stage2_tree.shs" . HEAD "$T/tree" && cd "$T/tree" &&
printf 'use os.services.vfs.vfs_write_ops.{g_vfs_write_file_text}\nfn spl_start():\n    g_vfs_write_file_text("/A.TXT", "one")\n' > $E &&
git add -f $E && git -c user.name=t -c user.email=t@localhost commit -qm probe &&
SIMPLE_LIB=$PWD/src SIMPLE_LINKER=lld "$SIMPLE" native-build --source src/os --source src/lib \
  --source examples/09_embedded/simple_os --backend llvm --entry-closure --cache-dir "$T/cache" \
  --entry $E --target riscv64gc-unknown-none-elf --emit-object -o "$T/probe.o" 2>&1 |
grep -aoE 'resident_kib=[0-9]+|phase=native_staged .*done=[0-9]+ total=[0-9]+'
```

Give it a memory limit (`systemd-run --user --scope -p MemoryMax=8G`), or it can
push other programs out. An empty `--cache-dir` matters: finished modules are
taken from there and need no memory.

## A hint: the older compiler needs less

The same day the published compiler 1.0.0-rc.87 went through nearly the same
closure (241 modules, other file-writing function) with at most 5.2 GB in the
`resident_kib` lines, where the Stage 2 above was at 7.4 GB after 152 modules.
It handed 209 modules to an external clang, which failed for want of a RISC-V
target, so the two runs are not a clean comparison: rc.87 made no object, and
memory of clang itself is not in these lines. If a finished run confirms it,
compare what changed between the two versions first.
