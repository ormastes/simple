# A native build started by a spec inherits the runner coverage mode

**Status:** open (repair in the same commit; close after landing)

Row: `db/spec_child_native_build_inherits_runner_coverage_2026-12-25.sdn`.

Spec files at 9f19047c445 that never name `SIMPLE_MCDC_MODE`, so a native build they start had the
runner's mode. Found by text, not by running them.

- 182 pass `"native-build"` as an argument (list 1).
- 49 import one of the 159 files under `test/` that name `native-build` (list 2).
- 443 more name it in another way: inside a shell line, a comment or an expected text (list 3).

The file lists are left out; list 1 is found again with:

```
git grep -l '"native-build"' -- 'test/**/*_spec.spl' | xargs grep -L SIMPLE_MCDC_MODE
```
