# Cleanup Agent - Old Worktrees and Temp Files

**Use when:** Disk is filling up, a wave of agent worktrees has landed, or `/tmp` is full of test output.
**Tools:** `scripts/resource/agent-leftover-cleanup.shs` (worktrees, `/tmp`), `scripts/resource/disk-retention.shs` (`build/`).

## Workflow

```sh
git fetch origin --prune                                         # merged state must be current
sh scripts/resource/agent-leftover-cleanup.shs                   # 1. dry run, read every REMOVE line
sh scripts/resource/agent-leftover-cleanup.shs --apply           # 2. remove them
sh scripts/resource/disk-retention.shs                           # 3. build/ output, also a dry run
```

Options: `--min-age-hours=N` (default 24), `--worktrees-only`, `--tmp-only`,
`--include-generic` (also `tmp.*` and `.tmp*`, which other programs use too: look inside large ones first).

## Rules

- **Never pass `--force` to `git worktree remove`** and never `rm -rf` a worktree the script keeps. `dirty` or
  `unmerged` means work that exists nowhere else, often from another live session.
- An open PR keeps its worktree (`unmerged`). It becomes removable after the merge.
- `git worktree remove` also deletes ignored files. If an admitted compiler or receipt lives in a worktree's
  `build/`, run `git worktree lock` on that worktree first.
- Do not delete branches, stashes or `build/bootstrap` admission receipts.
- Works on Linux only: without `/proc` the script cannot see live use and stops with `ERROR`.

## ORPHAN lines

The worktree record is gone, so git cannot tell if the directory holds unsaved work. Prove that every file is
already in the object database before you remove it; keep the directory and ask the user if any line is printed:

```sh
cd <orphan> && find . -path ./build -prune -o -path ./.git -prune -o -type f -print | sed 's|^\./||' >/tmp/orphan.files
# run in the main checkout; --path applies the CRLF filters
while IFS= read -r f; do
  h=$(git hash-object --path="$f" "<orphan>/$f"); git cat-file -e "$h" 2>/dev/null || echo "UNIQUE $f"
done </tmp/orphan.files
```

Then read what is in its `build/` by hand.

## Report

State what was removed, the space freed, and every item kept with its reason.
