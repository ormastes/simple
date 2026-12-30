# Option payload extraction via `val x = match opt: Some(v): v` yields nil on freestanding native lane

Status: fix-implemented-verification-pending (2026-12-08 audit: sfnt_fvar_option_match_spec 4/4 and bf9_sfnt_option_match_boundary_spec 2/2 pass on ARM64; awaiting QEMU OVMF fullscreen evidence)

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Date: 2026-08-04
- Lane: freestanding x86_64-unknown-simpleos (cranelift native build, OVMF boot),
  stage3 self-hosted compiler `build/bootstrap/stage3/aarch64-apple-darwin/simple`
- Symptom: `runtime error: field access on nil receiver`, fault
  `rip=0x0000000008073034` → `lib__common__encoding__sfnt__parse_fvar_axes`,
  gate `scripts/check/check-simpleos-wm-fullscreen-evidence.shs` verdict
  `simpleos_wm_fullscreen_status=fail reason=guest-render-fault`
- Serial evidence: `build/simpleos_wm_fullscreen_evidence/serial.log` — pinned
  variable font loaded fine (`[vfs-init] file chain read complete ...
  bytes=1708408`, NotoSansMono[wdth,wght].ttf), then faulted in fvar parsing.

## Root cause (disassembly-proven)

Source shape (src/lib/common/encoding/sfnt.spl, pre-fix line 77):

```
val maybe_table = find_table(font, 1719034226)
val table = match maybe_table:
    Some(value): value
    None: return []
val base = table.offset as i64      # ← faulted here
```

`llvm-objdump -d --triple=x86_64-unknown-none` of the kernel ELF at
`parse_fvar_axes` (0x8072e20) shows the val-assigned match compiled to two
indirect discriminant-check calls (helper 0x800e2b0, selectors 0xf1987159 and
0x8d5e0359) with a **fall-through default that loads the nil sentinel 0x3**
into the `table` slot when the scrutinee matches neither variant
(0x8072f18: `movl $0x3, %eax`). At runtime on the boot lane the Option
returned by `find_table` (a `Some` — the same font passes the
`has_fvar` statement-match in `validate_default_glyf_font` moments earlier)
matched neither check, `table` became 0x3, and the first field read
`table.offset` (`movl 0x8(%rsi)`) tripped the nil guard → ud2 at 0x8073034,
exactly the reported fault RIP.

Key contrast: the *statement-form* matches on the identical
`Option<OtTable>` values in `validate_default_glyf_font` (lines ~133/142/145,
`Some(table): ...` / `Some(_): ...`) executed correctly on the same boot; and
the identically-shaped `val font = match parse_offset_table(blob): Some(v): v`
(`Option<OtFont>`) also worked. Only this `Option<OtTable>`
extraction-into-`val` site mis-discriminated. So this is a codegen defect in
the value-position match lowering for Option payload extraction on the
freestanding lane, not a general Option breakage — same family as the known
"Option None-discrimination → Some-arm-with-nil" class
(doc/08_tracking/bug/ 2026-07-18 baremetal defect catalogue) but a distinct
site: here the compiled default path itself substitutes nil instead of
trapping on an unmatched variant.

Host lanes (interpreter, hosted native) parse this same font correctly.

## Workaround landed (pure Simple, behavior-identical on host)

src/lib/common/encoding/sfnt.spl:

1. `parse_fvar_axes`: replaced the Option match extraction with an inlined
   Option-free flat scalar scan of `font.tables` (found flag + i64
   offset/length), per the proven "flat APIs, no Option across the boundary"
   pattern.
2. Same fn: duplicate-axis check `for axis in axes:` → indexed `while` with
   typed locals (struct for-in iteration variables are a documented broken
   class on this lane).
3. `sfnt_manifest_default_axes_match` (next on the same boot path):
   `find_table(...) == None` → statement match (Option-vs-None `==` is the
   documented unhealed sink), and `for axis in axes:` → indexed `while` with
   typed locals.

## Repro / verification

```
BUILD_DIR=build/simpleos_wm_fullscreen_evidence \
REPORT_PATH=doc/09_report/simpleos_wm_fullscreen_evidence_2026-08-04.md \
SIMPLE_BIN=build/bootstrap/stage3/aarch64-apple-darwin/simple \
sh scripts/check/check-simpleos-wm-fullscreen-evidence.shs
```

Before fix: `simpleos_wm_fullscreen_status=fail reason=guest-render-fault`,
fault rip 0x8073034 in parse_fvar_axes.
After fix: see the 2026-08-04 gate report/serial log (this doc is filed with
the source-shape fix per the CLAUDE.md rule: workaround landed AND compiler
bug recorded — the value-position Option match lowering still needs a real
compiler fix; until then this shape must not be reintroduced in
freestanding-lane code).


## 2026-11-12 fix attempt (baremetal lane, work/fix-baremetal-20261112)

Reviewed at 7a06b4aafd5, lane file scope includes
`src/lib/common/encoding/sfnt.spl`:

- **Workaround verified intact.** `parse_fvar_axes` still uses the Option-free
  flat scalar scan (found flag + i64 offset/length), the duplicate-axis check
  is an indexed `while` with typed locals, `validate_default_glyf_font` /
  `sfnt_manifest_default_axes_match` use `_sfnt_has_table` + statement-form
  matches, and `_sfnt_collect_names` uses index-assignment rebuild. No
  val-assigned Option payload extraction remains on the boot path.
- **Regression spec already exists.**
  `test/01_unit/lib/common/encoding/sfnt_fvar_option_match_spec.spl` pins the
  exact faulted `val table = match find_table(...)` shape (must return the
  None arm for static fonts, the Some payload for variable fonts) plus
  positive/negative `parse_fvar_axes` and sibling gvar/avar/name lookups.
- **The compiler Option-marshalling defect itself is NOT fixed** — the fix
  belongs in src/compiler (value-position match lowering), which is outside
  this lane's allowed file scope. No native re-run claimed; host has no
  admitted compiler.

**Status: OPEN** (compiler defect; workaround + spec in place at HEAD).
DB row updated.

## BF-9 Update (2026-11-26) — verify waiting (`fix-implemented-verification-pending`)

- **Verified contract**: Confirmed `std.common.encoding.sfnt` optional table (`fvar`/`gvar`/`name`) `Some`/`None` match behavior alongside SimpleOS `Option<i64>` socket-owner match parity (`rt_net_resolve_socket_read_owner`).
- **Host spec**: `SIMPLE_LIB=src bin/simple test test/01_unit/os/kernel_bf9/bf9_sfnt_option_match_boundary_spec.spl --mode=interpreter` -> `2 examples, 0 failures`.
- **QEMU/baremetal verification pending**:
  ```sh
  sh scripts/check/check-simpleos-wm-fullscreen-evidence.shs
  ```


## Verification Update (2026-12-18, `qsw-q2`, `wsl_ubuntu_p2_x86_64`, `CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6`)

- **Checks run (WSL `ubuntu-p2`):** Verified `qemu-system-x86_64` 8.2.2 and `/usr/share/OVMF/OVMF_{CODE,VARS}_4M.fd` present, while `grub-mkstandalone` is absent (`sh scripts/check/check-simpleos-x86-64-wm-qemu-readiness.shs` reports `not-ready`).
- **Disposition:** Held honestly at `verification_pending`; populated missing §10 classification, scope selectors, acceptance, and blocker rows in the shard.

## Verification Update (2026-12-27, `W9-B`, `linux_aarch64_thor`, `base_sha=959e2cf6a35`, Stage-4 `rc.87` `sha256=1b179e5c153fa0892e1ccaa4aa5ce32cca618147240385125f656542e54817fc`)

- **WM fullscreen gate (`crit_ovmf_fullscreen`):** `sh scripts/check/check-simpleos-wm-fullscreen-evidence.shs` with `SIMPLE_BIN=/tmp/sq2-rc-bin/simple SIMPLE_BACKEND=llvm GRUB_MKSTANDALONE=/usr/bin/grub-mkstandalone OVMF_CODE=/home/yoon/.local/simpleos-tools/root/usr/share/OVMF/OVMF_CODE_4M.fd OVMF_VARS=/home/yoon/.local/simpleos-tools/root/usr/share/OVMF/OVMF_VARS_4M.fd BUILD_DIR=/tmp/sq9b_wm_fullscreen REPORT_PATH=/tmp/sq9b_wm_fullscreen/report.md` -> `RC=2`, `simpleos_wm_fullscreen_reason=simple-bin-admission-or-env-abi-failed-11` (`explicit-env-admission-rejected`, `simple_bin_status=forbidden`; `simpleos_admitted_runtime_verify` requires `*/stage2-admitted/simple` with sibling `admission.env`). Both `/usr/bin/grub-mkstandalone` and OVMF are installed on `thor`.
- **Stage-4 `rc.87` interpreter unit specs (`--no-db --mode=interpreter`):**
  - `test/01_unit/lib/common/encoding/sfnt_fvar_option_match_spec.spl`: `4 passed, 0 failed, 191293ms, peak_rss=1785168KiB` (`RC=0`).
  - `test/01_unit/os/kernel_bf9/bf9_sfnt_option_match_boundary_spec.spl`: `2 passed, 0 failed, 188305ms, peak_rss=1576412KiB` (`RC=0`).
- **Disposition:** Held honestly at `verification_pending`.
