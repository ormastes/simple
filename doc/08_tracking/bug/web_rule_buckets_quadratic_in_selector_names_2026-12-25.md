# Sorting the rules of a style sheet cost n * n steps for n selector names

- **Status:** fixed (P2), repaired in the change that adds this record
- **Found:** 2026-12-25, while measuring what one window picture costs
- **Where:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_rule_index.spl`,
  `dict_key_index_count` and `_dict_key_index_i64`, called by `build_rule_buckets`

## What was wrong

`build_rule_buckets` gives every tag, id and class name of the selectors a number. For a name that the table did not know,
the two lookup functions also searched the list of all names, because the Dict of some runtimes did not work yet. Every new
name is a miss, so a sheet with n different names cost n * n steps. A page brings its own sheet, so a page could hold up the
renderer: 26 to 50 s with 16,000 names.

Time of `build_rule_buckets` for one rule with n class selectors, old and new code in turn, two runs each (host, Rust seed,
compiled, load 79 to 93):

| n | before | after |
|---|---|---|
| 2000 | 0.22 s, 0.91 s | 0.10 s, 0.15 s |
| 4000 | 0.45 s, 0.98 s | 0.38 s, 0.64 s |
| 8000 | 6.6 s, 6.7 s | 0.45 s, 0.55 s |
| 16000 | 50.1 s, 26.1 s | 1.6 s, 2.0 s |

Sheets with more than 16,000 names were not measured after the repair.

## Repair

The last name of the list was put into the table right after it was put into the list. When the table finds that one, it
works, and its "not here" is the answer. Only a table that does not find its last name still gets the search.

**Test:** `test/01_unit/browser_engine/kept_sheet_isolation_spec.spl`, "asks the table for a selector name and not every name
before it". It puts a name into the list that is not in the table: with the old code the search finds it.
