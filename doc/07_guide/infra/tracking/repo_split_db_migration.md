# Repository-Split Tracking DB Migration (`simple tracking migrate-repo`)

**Status:** Normative Operator Guide  
**Date:** 2026-12-22  
**Implementation:** [cli_repo_migrate.spl](../../../../src/app/tracking/cli_repo_migrate.spl), [main.spl](../../../../src/app/tracking/main.spl)  
**Split Policy (§6):** [two_phase_repository_split_plan_2026-12-16.md](../../../03_plan/infra/ecosystem_presentation/two_phase_repository_split_plan_2026-12-16.md)  
**Schema & Closure Policy:** [tracking_db.md](../../../05_design/infra/tracking/tracking_db.md), [tracking_acceptance_policy.md](tracking_acceptance_policy.md)

---

## 1. Purpose & §6 Root-Cause Ownership Rules

When a subsystem or application splits out of `ormastes/simple` into a standalone satellite repository (`ormastes/simple-*`), tracking records MUST be partitioned by **root-cause ownership** before moving any rows (§6 of the Two-Phase Repository Split Plan):

1. **Compiler, runtime, core stdlib, toolchain, and test-runner root causes STAY in `ormastes/simple`:**
   - Any record whose root `component_id` is in `compiler.*`, `interpreter.*`, `jit.*`, `loader.*`, `linker.*`, `runtime.*`, `core_lib.*`, `testing.*`, or `toolchain.*` remains open in `ormastes/simple` (add a cross-link if its reproducer moved).
2. **Product-only root causes TRANSFER to the destination repository:**
   - Records owned solely by the extracted product (`apps.*`, `simpleos.*`, etc.) are exported into `<dest>/doc/08_tracking/` first, committed and pushed to `<dest_repo>`, and only **after** an immutable 40-char lowercase Git commit SHA exists in `<dest_repo>` are the donor rows superseded in `ormastes/simple`.
3. **Immutable DB invariants:**
   - `doc/08_tracking/bug/bug_db.sdn` is **frozen forever** and MUST NEVER be modified (`migrate-repo` verifies byte-identity fail-closed on every run).
   - Live bug mutations touch only per-bug shards `doc/08_tracking/bug/db/<id>.sdn` (and matching `doc/08_tracking/bug/<id>.md` `Status:` lines).
   - Numeric IDs in `doc/08_tracking/todo/todo_db.sdn` and feature IDs in `doc/08_tracking/feature/feature_db.sdn` are **never deleted or renumbered** in either donor or destination.

---

## 2. Command Syntax & Flags

```bash
simple tracking migrate-repo \
  --mode=<plan|export|supersede> \
  --donor=<dir> \
  [--dest=<dir>] \
  [--dest-repo=<owner/repo>] \
  [--dest-sha=<40-hex>] \
  [--bugs=id1,id2] \
  [--todos=1,2] \
  [--features=F1,F2] \
  [--date=YYYY-MM-DD] \
  [--dry-run]
```

> **Worktree invocation note:** If invoking an external `bin/simple` wrapper from a different worktree where `bin/simple` resolves its own checkout's `src/app/tracking/main.spl`, run the worktree entrypoint directly:
> `SIMPLE_LIB=src bin/simple run src/app/tracking/main.spl -- migrate-repo ...`

| Flag | Required In | Description |
|---|---|---|
| `--mode=<plan\|export\|supersede>` | All modes | Phase to execute (`plan` = read-only validation, `export` = copy/append into `<dest>`, `supersede` = close & link donor records to `<dest-sha>`) |
| `--donor=<dir>` | All modes | Source repository root containing `doc/08_tracking/` |
| `--dest=<dir>` | `export` | Destination repository checkout root (`--donor` and `--dest` must differ) |
| `--dest-repo=<owner/repo>` | `supersede` (recommended in all) | GitHub slug (e.g. `ormastes/simple-os`). Note: `check-bug-close-evidence.shs` (`CU-015`) requires `ormastes/simple-<name>` for split-repo bug supersession |
| `--dest-sha=<40-hex>` | `supersede` | **Fail-closed** 40-char lowercase hexadecimal commit SHA in `<dest-repo>` where exported records landed. Empty values, branch names, short SHAs, uppercase hex, or non-hex abort with exit `1` and zero writes |
| `--bugs=<a,b>` | Optional* | Comma-separated bug shard stems (`doc/08_tracking/bug/db/<id>.sdn`) |
| `--todos=<1,2>` | Optional* | Comma-separated numeric TODO IDs (`doc/08_tracking/todo/todo_db.sdn`) |
| `--features=<F1,F2>` | Optional* | Comma-separated feature IDs (`doc/08_tracking/feature/feature_db.sdn`) |
| `--date=<YYYY-MM-DD>` | Optional | Override UTC date stamp used in `updated_at`, `last_synced_at`, and `decided_at` |
| `--dry-run` | Optional | Run all fail-closed validations and print the SDN report with zero filesystem writes |

*\*At least one item must be specified across `--bugs`, `--todos`, or `--features`.*

---

## 3. Three-Step Operator Workflow

### Step 1 — `plan` (Read-Only Pre-Flight)

Validate that every requested bug shard, numeric TODO row, and 27-column feature row exists in `--donor`, inspect matched v2 side-table row counts in SDN format, and verify `bug_db.sdn` is untouched:

```bash
simple tracking migrate-repo \
  --mode=plan \
  --donor=/path/to/simple \
  --dest=/path/to/simple-os \
  --dest-repo=ormastes/simple-os \
  --bugs=my_os_bug_2026-10-01 \
  --todos=42,108 \
  --features=FR-SIMPLEOS-ACPI-001
```

### Step 2 — `export` into Destination Repo & Merge Destination PR

Bootstrap `<dest>/doc/08_tracking/{README.md, bug/bug_db.sdn, bug/db/, todo/todo_db.sdn, feature/feature_db.sdn}` (if missing, preserving all pre-existing files and rows) and export the selected records idempotently:

- **Bugs:** Copies `<donor>/doc/08_tracking/bug/db/<id>.sdn` and optional `<donor>/doc/08_tracking/bug/<id>.md` (no `.csm` sidecars are created in `<dest>` unless `<dest>` has its own `config/check/sdn_seal_policy.sdn` or pre-existing `.csm` seals).
- **TODOs:** Appends non-duplicate `todos` primary rows (preserving original numeric IDs) plus matching v2 side-table rows (`todo_classification`, `todo_scope_selectors`, `todo_acceptance`, `todo_effort`, `todo_acceptance_receipts`, `todo_blockers`).
- **Features:** Appends non-duplicate 27-column `features` rows (preserving original IDs and CSV quote escaping) plus matching v2 side-table rows (`feature_classification`, `feature_effort`, `feature_intake`, `feature_scope_selectors`).

```bash
simple tracking migrate-repo \
  --mode=export \
  --donor=/path/to/simple \
  --dest=/path/to/simple-os \
  --dest-repo=ormastes/simple-os \
  --bugs=my_os_bug_2026-10-01 \
  --todos=42,108 \
  --features=FR-SIMPLEOS-ACPI-001
```

Commit, push, and merge the destination PR in `<dest-repo>`, then record the merged 40-hex commit SHA (`DEST_SHA=$(git -C /path/to/simple-os rev-parse HEAD)`).

### Step 3 — `supersede` in Donor Repo & Verify `.csm` Seals

Run `--mode=supersede` with the immutable 40-char lowercase `--dest-sha`:

```bash
simple tracking migrate-repo \
  --mode=supersede \
  --donor=/path/to/simple \
  --dest-repo=ormastes/simple-os \
  --dest-sha="$DEST_SHA" \
  --bugs=my_os_bug_2026-10-01 \
  --todos=42,108 \
  --features=FR-SIMPLEOS-ACPI-001 \
  --date=2026-12-22
```

What `supersede` updates in `--donor`:
- **Bugs:** Sets shard `doc/08_tracking/bug/db/<id>.sdn` primary `status` to `closed` (`updated_at=<date>`), upserts `bug_disposition` (`<id>, superseded, , https://github.com/<dest_repo>/blob/<dest_sha>/doc/08_tracking/bug/db/<id>.sdn, <date>, repo-split-migration`), updates `doc/08_tracking/bug/<id>.md` `Status:` to `SUPERSEDED (migrated to ...)` if present, rotates the shard's `.csm` seal, and **never touches `bug_db.sdn`**.
- **TODOs:** Sets `doc/08_tracking/todo/todo_db.sdn` row `status` to `closed` (preserving numeric ID and appending a concise transfer note to column 8), upserts `todo_disposition` (`<id>, superseded, , https://github.com/<dest_repo>/blob/<dest_sha>/doc/08_tracking/todo/todo_db.sdn, <date>, repo-split-migration`), and rotates `todo_db`'s `.csm` seal.
- **Features:** Sets `doc/08_tracking/feature/feature_db.sdn` row `status` to `"closed"` and populates `external_system="github"`, `external_id="<dest_repo>:<id>"`, `external_url="https://github.com/<dest_repo>/blob/<dest_sha>/doc/08_tracking/feature/feature_db.sdn"`, `last_synced_at="<date>"`, `updated_at="<date>"` across all 27 columns, AND upserts `feature_disposition` (`<id>, superseded, , https://github.com/<dest_repo>/blob/<dest_sha>/doc/08_tracking/feature/feature_db.sdn, <date>, repo-split-migration`), which is an official Tracking v2 side table (`doc/08_tracking/feature/README.md`, `tracking_v2_tables.spl`) verified clean under `SdnDatabase.load`, `simple tracking check --kind=feature`, and `check-sdn-row-shape.shs`.

---

## 4. Resealing (`.csm`) & Required Verification Gates

`migrate-repo` automatically rotates `.csm` sidecar seals via `csm_seal_add` / `csm_seal_prune` whenever a touched SDN file is already sealed or listed in `config/check/sdn_seal_policy.sdn`. If you ever resolve a merge conflict or hand-adjust a sealed `.sdn` file afterward, explicitly reseal it so `SdnDatabase.load` and push gates do not reject stale or `MERGED_UNSEALED` sidecars:

```bash
sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<id>.sdn
sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn
# Or reseal every touched sealed SDN file across a commit range:
sh scripts/check/reseal-range.shs --base origin/release/1.0.0
```

Before opening or pushing the donor supersession PR, run all mandatory verification gates:

```bash
# 1.Confirm frozen bug_db.sdn has zero diff
git diff --exit-code -- doc/08_tracking/bug/bug_db.sdn

# 2. Verify SDN table row shape & blank-line chunk boundaries
sh scripts/check/check-sdn-row-shape.shs doc/08_tracking/todo/todo_db.sdn
sh scripts/check/check-sdn-row-shape.shs doc/08_tracking/feature/feature_db.sdn
sh scripts/check/check-sdn-row-shape.shs --range <BASE>..HEAD

# 3. Verify bug Markdown Status lines match bug shard statuses
sh scripts/check/check-bug-status-consistency.shs

# 4. Verify Tracking v2 schemas and orphan-reference checks
SIMPLE_LIB=src bin/simple run src/app/tracking/main.spl -- check

# 5. After committing: verify CU-015 split-repo superseded URLs, .csm seals, and frozen source guards
sh scripts/check/check-bug-close-evidence.shs <BASE>..HEAD
sh scripts/check/check-sdn-crc32-sealed.shs --range <BASE>..HEAD
sh scripts/check/check-frozen-migrated-sources.shs --range <BASE>..HEAD
sh scripts/audit/direct-env-runtime-guard.shs --working
```
