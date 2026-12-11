---
alwaysApply: false
---
# Project Structure

```
src/
  app/              # Applications (cli, build, mcp, mcp_jj, io, test_runner_new, desugar)
  lib/              # Standard library — `use std.X` resolves here
    common/         # Pure functions (text, math, json, crypto, encoding, ui model/layout/style)
    nogc_sync_mut/  # Sync mutable (ffi, fs, net, http, database, mcp, spec, ui session/theme I/O)
    nogc_async_mut/ # Async mutable (actors, async, threads, generators)
    gc_async_mut/   # GC + async (gpu, cuda, torch, ML)
    nogc_async_mut_noalloc/  # Baremetal, execution, memory, qemu
  runtime/          # Native runtime and support libraries
  compiler/         # Unified compiler — numbered layers (00-99)
  i18n/             # Internationalization
test/               # Test files
doc/                # Documentation — each phase organized by feature domain
  01_research/<domain>/<topic>/  # Research by feature domain, grouped by topic
  02_requirements/<domain>/<topic>/ # Requirements by domain/topic (+nfr/, +feature/ auto-gen)
  03_plan/<domain>/<topic>/     # Plans by domain/topic
  04_architecture/<domain>/<topic>/ # Architecture by domain/topic (+adr/, +format/, +rule/)
  05_design/<domain>/<topic>/   # Design by domain/topic
  06_spec/                # Specs — generated from sspec, mirrors test/ paths (DO NOT refactor)
  07_guide/<domain>/<topic>/    # Guides by domain/topic (+quick_reference/)
  08_tracking/            # Bugs, tests, todos — auto-generated (DO NOT refactor)
  09_report/              # Reports — temporal (DO NOT refactor)
  10_metrics/             # Metrics — auto-generated (DO NOT refactor)
  11_archive/             # Archived docs (DO NOT refactor)
  # Domains: language, compiler, lib, app, os, hardware, platform, runtime, ui, ml, infra
  # Topics: semantic grouping within domain (e.g., type_system/, parser/, networking/)
  # Rule: ≤10 files per directory; max depth 4 (doc/phase/domain/topic)
  # Config: config/check/doc_layout.sdn (root/file_limit/max_depth/exempt_phase)
bin/                # Binaries (bin/simple → release/<triple>/simple symlink)
.claude/            # Agents, skills, templates, rules
```

- **Import namespace:** `use std.X` preferred (resolves from `src/lib/`)
- **FILE.md manifests:** Each directory can have a `FILE.md` declaring allowed entries.
  Root FILE.md links to child manifests via `## Child Manifests`. Enforced by
  `scripts/check-workspace-root-guard.shs` (lint + pre-commit hook).
  See `doc/07_guide/workspace/file_manifest.md`.
- **Detailed:** `doc/04_architecture/compiler/misc/file_class_structure.md` (2,649 files, 623K lines)
- **Glossary:** `doc/glossary.md`
- **Fan-out + depth guard:** `scripts/check/check-directory-fanout.shs` enforces the
  ≤10-files and max-depth-4 rules above, baseline-relative (new/grown violations
  fail; pre-existing ones are grandfathered in `scripts/check/directory_fanout_baseline.txt`
  and `scripts/check/doc_depth_baseline.txt`). Reads `config/check/doc_layout.sdn`
  (override with `--config`/`--root`); `--depth`/`--fanout` run one check only;
  `--plan` prints a proposed (never-applied) file→subdirectory split for an
  over-limit directory; `--selftest` is fatal and runs before every scan.

## Auto-Generated Docs
| What | Where | When |
|------|-------|------|
| Feature test evidence | `build/tracking/spipe/feature.md`, `pending_feature.md`, `group/*.md` | Full test sweep |
| Canonical feature workflow reports | `doc/08_tracking/feature/feature.md`, `lifecycle_feature.md`, request/current/done lists | `bin/simple feature-gen` |
| Test results | `doc/08_tracking/test/test_result.md` | Every test run |
| Test DB | `doc/08_tracking/test/test_db.sdn` | Every test run |
| TODOs | `doc/TODO.md` | `bin/simple todo-scan` |
| Todo DB | `doc/08_tracking/todo/todo_db.sdn` | `bin/simple todo-scan` |

**In-development tag (`@tag:in-development`).** Specs/features marked
in-development are expected to FAIL, are SKIPPED in whole-suite runs, and are
**COUNTED** in the runner summary — so the count belongs in `test_result.md` and
`test_db.sdn`, and an in-development feature belongs in the test evidence
`build/tracking/spipe/pending_feature.md`, not the canonical workflow reports. Semantics and the anti-use rules: `doc/07_guide/infra/testing.md`
§ Tags and Filtering. **Enforced (verified 2026-10-19):** the directory lane
classifies each file through `classify_in_development`
(`src/lib/nogc_sync_mut/spec/in_development.spl`, applied by
`in_development_adjust` in `src/app/test_runner_new/test_runner_main.spl`),
prints `in_development_summary_line`, and every `SPEC FILE VERDICT:` line
carries `in_development=<n>`; `--tag in-development` selects the header form
(`content_has_tag`, `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl`).
