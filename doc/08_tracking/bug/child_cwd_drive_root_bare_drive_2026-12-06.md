# child_cwd: drive-root project resolves to the drive-relative bare `Q:`, not `Q:/`

- **Id:** child_cwd_drive_root_bare_drive_2026-12-06
- **Severity:** P3. Only a checkout at a drive root (`C:/`, `Q:/`, …) hits it:
  the test runner plans a spurious child `chdir` to the bare drive form, which
  is drive-relative ("current directory on drive Q"), not the root.
- **Status:** CLOSED 2026-12-06 (lane p3-k1) — fix + prevention spec in the
  same change; evidence below.
- **Found:** 2026-12-06, lane p3-k1, from the 2026-12-06 P3 sweep deferred
  list ("child_cwd_spec C:/ root bug").

## Symptom

With the project at a drive root (`subst Q:` fixture holding `src/` + `test/`),
seed `simple-local-20261202-carbon.exe`, before the fix:

```
root(abs spec, cwd Q:/)     = [Q:]
root(rel spec, cwd Q:/test) = [Q:]
plan(spec, cwd Q:/)     dir = [Q:] path = [Q:/test/01_unit/x_spec.spl]
plan(abs spec, cwd Q:/test) dir = [Q:] path = [Q:/test/01_unit/x_spec.spl]
```

Two defects in one: `spec_project_root` returns the bare `Q:` (a
drive-relative path — handing it to a child spawn's cwd resolves to the
process's current directory on that drive, not the root), and the
`root == cwd` compare misses when the runner already sits at `Q:/`, so a
chdir is planned at all.

## Root cause

`_child_cwd_parent("Q:/a")` cut at the last `/` (index 2) and returned
`substring(0, 2)` = `"Q:"`. The ancestor walk then visited `Q:`, matched
`is_dir("Q:/src")`/`is_dir("Q:/test")` through the separator-join, and
returned the bare form as the root.

## Fix

`src/lib/nogc_sync_mut/test_runner/child_cwd.spl`: when the cut lands at a
drive root (`slash == 2` with `X:` before it), the parent is `"X:/"`. The
walk then returns `Q:/`, the already-at-root compare holds, and no chdir is
planned. POSIX shapes are unchanged (`/a` -> `/`, `/` self-parents under the
existing caller guard, `Q:/` -> `""` terminates the walk). The parent walk is
exposed as `child_cwd_parent_path` (same wrapper convention as
`child_cwd_absolute`/`child_cwd_anchor_path`) so the string contract is
spec-pinned without needing a real drive-root fixture.

After the fix, same probe:

```
root(abs spec, cwd Q:/)     = [Q:/]
root(rel spec, cwd Q:/test) = [Q:/]
plan(spec, cwd Q:/)     dir = [] path = [test/01_unit/x_spec.spl]   (no chdir)
plan(abs spec, cwd Q:/test) dir = [Q:/] path = [Q:/test/01_unit/x_spec.spl]
```

## Specs

- Prevention: `test/01_unit/lib/nogc_sync_mut/test_runner/child_cwd_spec.spl`
  "walks a drive-root parent to the slashed root, never the drive-relative
  bare form" — pins `Q:/test` -> `Q:/`, `Q:/` -> `""`, `/a` -> `/`,
  drive-relative `Q:a/b` -> `Q:a` unchanged.
- End-to-end drive-root behavior verified with the `subst Q:` probe above
  (not portable into a unit spec; recorded here).
