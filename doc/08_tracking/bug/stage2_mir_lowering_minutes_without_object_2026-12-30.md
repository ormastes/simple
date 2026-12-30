# Stage 2: minutes in MIR lowering without an object

Status: open. Hang or slow pass: not decided. P1 candidate.

Builder: a Stage 2 of 2026-12-30, 16:45 (sha256 `2b9086028a33...`), aarch64
Linux, 20 cores, load 50 to 67. Source: release/1.0.0 at aa500b8c2d6 with the
repair of `native_name_output_limit_reads_12000_2026-12-30`.

| Program | Modules | CPU of the worker | Wall | Memory | Result |
|---|---|---|---|---|---|
| one file with four functions | 1 | not read | 55 s for the build | 0.7 GB | built |
| `src/app/cli/electron_entry.spl` | 151 | over 6 min | about 14 min | 0.6 GB after 4 min | no object, stopped |
| a program with the whole MIR lowering | 783 | over 5 min | 16 min | 1.7 GB | no object, stopped |
| `lib.common.path_pure` in a build of another lane, its log says `dt_ms=883779` | one module, 246 lines | about 8 min | 884 s | not read | lowered |

The last line of the second was
`phase=mir done=0 total=151 ... current=mir_lower:first_module:lib.common.encoding.external_text`,
of the third `phase=mir done=681 total=783 ... current=lib.nogc_async_mut.io.env_ops`.
After it neither the log nor the cache folder changed. The worker used a quarter
of a core all the time, so it computes and does not wait.

```bash
export SIMPLE_LIB=$PWD/src SIMPLE_FILE_WORKERS=1 SIMPLE_BINARY=<stage2>
<stage2> native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap \
  --mode one-binary --threads 1 --entry-closure --entry src/app/cli/electron_entry.spl \
  --cache-dir <empty folder> -o <output>
```

The same compiler file took 23 s for `lib.common.fs.host_path` and 30 s for
`lib.common.string_core`. A release candidate rc.87 got through 241 modules.

The third ran once with one and once with four threads, with the same result.

Not known: what the worker does in that time, and whether an idle machine or an
older compiler builds the same program. Next step: sample its stack every few
seconds and see what repeats.
