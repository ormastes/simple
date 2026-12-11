# PRSB M0 Live Census & Baseline Evidence (2026-12-11)

- **Generator:** `scripts/check/generate-prsb-m0-census.shs`
- **Machine-Readable Ledger:** [prsb_m0_script_and_rt_census_2026-12-11.sdn](prsb_m0_script_and_rt_census_2026-12-11.sdn)
- **Pinned Git HEAD:** `392f412c7fb42758d122f50ca4918f3d58dea673`
- **Branch:** `subagent-Provenance---Dual-Run-Engineer-self-13ca4384`
- **Host Architecture:** `aarch64`
- **Enumeration Method:** `git ls-files` (tracked tree only; untracked/ignored artifacts excluded)

---

## 1. `scripts/` Suffix Inventory

Total tracked files under `scripts/`: **3923**

| Suffix | Tracked Count |
|---|---:|
| `.shs` | 2965 |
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
| `sh` / `bash`-family shebang (`#!/bin/sh`: 2806, `#!/usr/bin/env sh`: 74, `#!/bin/bash`: 9, `#!/usr/bin/env bash`: 50, `dash`: 1) | 2940 |
| Non-sh first line (comments / sourced helper libraries) | 25 |
| **Total `.shs` under `scripts/`** | **2965** |

---

## 2. GitHub Workflows Inventory

| Scope | Count |
|---|---:|
| `.github/workflows/*.yml` | 86 |

---

## 3. Runtime (`rt_*`) Surface Census

| Scope | Matching Files | Distinct `rt_*` Names | Notes |
|---|---:|---:|---|
| `src/runtime/simple_core/*.spl` (`pub fn rt_*`) | 22 | 412 | Pure-Simple core implementations |
| `src/compiler/**/*.spl` (`extern fn rt_*`) | 218 | 265 | Out of 3198 tracked `.spl` files |
| `src/lib/**/*.spl` (`extern fn rt_*`) | 438 | 2526 | Out of 9431 tracked `.spl` files |

---

## 4. Startup Entry Census (`src/runtime/startup/`)

| Entry File | Tracked Count |
|---|---:|
| `start.S` | 17 |
| `start.spl` | 8 |

---

## 5. Provenance Reproduction Command

```sh
sh scripts/check/generate-prsb-m0-census.shs
```
