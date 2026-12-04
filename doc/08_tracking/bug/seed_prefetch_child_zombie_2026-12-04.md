# Seed prefetch child left as zombie for table-dispatched commands (2026-12-04)

Status: fixed.

`simple_driver::prefetch_files` forks a child; only `handle_file_execution`
(default file path) called `wait_for_prefetch`. `run`, other table commands and
`-c` dropped the handle, so the exited child stayed `<defunct>` for the whole
life of the parent (seen as `Z [exe]` under `simple run x.spl`).

Fix: `PrefetchHandle::reap_in_background` (reaper thread), called from the
table-dispatch and `-c` arms in `src/compiler_rust/driver/src/main.rs`.
Test: `prefetch::tests::test_reap_in_background_leaves_no_zombie`.
