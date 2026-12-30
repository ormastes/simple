# `simple jj sync --target main` always refuses: the launcher takes the flag

**Status:** open. Found 2026-12-23.

`--target` is a flag of the launcher itself, so it never reaches the `jj` command, and
`sync` answers that a target is missing. The form that works, and that the help names, is
`simple run src/app/jj/main.spl sync --target main|release/X.Y`.

**Fix:** the launcher hands every argument behind the name of an app command to it.
