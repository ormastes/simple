# PRSB M0 Live Census & Baseline Evidence (2026-12-11)

- **Generator:** `scripts/check/generate-prsb-m0-census.shs`
- **Machine-Readable Ledger:** [prsb_m0_script_and_rt_census_2026-12-11.sdn](prsb_m0_script_and_rt_census_2026-12-11.sdn)
- **Pinned Git HEAD:** `0b8d00e353c8ad4e675abe9e2ce70e1a38fd7de4`
- **Branch:** `work/prsb-m2-m5-parallel-cutover`
- **Host Architecture:** `aarch64`
- **Enumeration Method:** `git ls-files` (tracked tree only; untracked/ignored artifacts excluded)

---

## 1. `scripts/` Suffix Inventory

Total tracked files under `scripts/`: **3936**

| Suffix | Tracked Count |
|---|---:|
| `.shs` | 2978 |
| `.py` | 126 |
| `.sh` | 13 |
| `.bat` | 4 |
| `.cmd` | 7 |
| `.ps1` | 71 |
| `.pl` | 51 |
| `.awk` | 4 |
| Other suffixes / no extension | 682 |

### `.shs` First-Line Shebang Split

| First-Line Classification | Count |
|---|---:|
| `sh` / `bash`-family shebang (`#!/bin/sh`: 2816, `#!/usr/bin/env sh`: 74, `#!/bin/bash`: 9, `#!/usr/bin/env bash`: 50, `dash`: 1) | 2950 |
| Non-sh first line (comments / sourced helper libraries) | 28 |
| **Total `.shs` under `scripts/`** | **2978** |

---

## 2. GitHub Workflows Inventory

| Scope | Count |
|---|---:|
| `.github/workflows/*.yml` | 88 |

---

## 3. Runtime (`rt_*`) Surface Census

| Scope | Matching Files | Distinct `rt_*` Names | Notes |
|---|---:|---:|---|
| `src/runtime/simple_core/*.spl` (`pub fn rt_*`) | 28 | 412 | Pure-Simple core implementations |
| `src/compiler/**/*.spl` (`extern fn rt_*`) | 218 | 265 | Out of 3197 tracked `.spl` files |
| `src/lib/**/*.spl` (`extern fn rt_*`) | 438 | 2526 | Out of 9433 tracked `.spl` files |

---

## 4. Startup Entry Census (`src/runtime/startup/`)

| Entry File | Tracked Count |
|---|---:|
| `start.S` | 17 |
| `start.spl` | 17 |

---

## 5. Provenance Reproduction Command

```sh
sh scripts/check/generate-prsb-m0-census.shs
```
