# `simple run` of the release has no `rt_file_fsync`

- **Status:** fix in review on branch `work/interp-durable-file-externs`
- **Found:** 2026-12-23, release rc-1.0.0-rc.82, linux-x86_64

`simple run src/main.spl -- create ...` of `ormastes/simple-media-editor` prints, after 3.5 minutes
of loading:

```
Runtime error in src/main.spl: Interpret error in main: unbound extern function: rt_file_fsync (no runtime binding)
```

The seed compiler and native builds have the function. A program that saves durably therefore cannot
run with the released `simple run`. The 3.5 minutes are a second problem: the seed starts the same
program in about 5 seconds.
