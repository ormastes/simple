# RC Release Asset Matrix — 2026-12-22 (lane rcd-o)

Probe goal: determine whether a prebuilt pure-Simple **Windows x86_64** RC binary
(`simple`, `simple_test_runner`, `simple_build_runner`) is published on
`ormastes/simple` and can be locally deployed via the `gh-rc-local-deploy` flow
(`scripts/release/deploy-gh-rc-local.shs`, skill `.agents/skills/gh-rc-local-deploy`).

**Verdict: NOT DEPLOYABLE.** No Windows x86_64 asset of any kind is published.
No `tools-*`/`tools-v*` release exists at all. Nothing was deployed; every
Windows-awaiting todo row remains blocked on publication of a Windows RC asset.

## Method

1. `gh release list --repo ormastes/simple --limit 100` — exactly ONE release exists.
2. `gh release view rc-1.0.0-rc.78 --json assets` — full asset enumeration below.
3. `sh scripts/release/deploy-gh-rc-local.shs --list` (worktree @ origin/release/1.0.0):
   compiler candidates: `rc-1.0.0-rc.78` only; tools candidates: **none**.
4. `sh scripts/release/deploy-gh-rc-local.shs --dry-run` on this host:
   `PLATFORM=windows-x86_64-msvc TRIPLE=x86_64-pc-windows-msvc`.
5. Scratch deploy (NOT the repo `bin/`): `sh scripts/release/deploy-gh-rc-local.shs --root /d/dev/simple/.claude/tmp/rc-deploy`
   — failed closed as designed. Full result:

```
deploy-gh-rc-local: note: no published tools-*/tools-v* releases found; run platform-wide-tools-rc.yml with publish=true first (or pass --tools-tag)
GH_RC_DEPLOY receipt: .../bin/release/x86_64-pc-windows-msvc/GH_RC_DEPLOY.sdn
  simple: missing (none none)
  simple_build_runner: missing (none none)
  simple_test_runner: missing (none none)
deploy-gh-rc-local: failed to deploy qualified full-CLI simple compiler
```

## Published release matrix (complete, 2026-12-22)

Release URL: https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.78
Prerelease, published 2026-12-22T06:01:51Z, from commit
`780272508af9a753f63165f34ea8ac3493682e04` (CI run
https://github.com/ormastes/simple/actions/runs/50964116645).

| Asset | Size (bytes) | Downloads | Platform | Type |
| --- | --- | --- | --- | --- |
| `phase-ladder-release.sdn` | 2,195 | 21 | any | source-bound platform manifest |
| `simple-bootstrap-1.0.0-rc.78-linux-x86_64.spk` | 284,930,390 | 6 | linux-x86_64 | bootstrap `.spk` package |
| `simple-bootstrap-1.0.0-rc.78-linux-x86_64.spk.sha256` | 112 | 23 | — | SHA-256 sidecar (`b6db52df6504ed8048acccc8b85c9e2438dd8cbf8b61c7abb9f47506852e63e4`) |
| `simple-bootstrap-1.0.0-rc.78-linux-aarch64.spk` | 285,502,231 | 7 | linux-aarch64 | bootstrap `.spk` package |
| `simple-bootstrap-1.0.0-rc.78-linux-aarch64.spk.sha256` | 113 | 24 | — | SHA-256 sidecar (`be4a6a9634467d356ad821807559c95c031bc419755a2d181c8f5debfb281cec`) |

That is the entire published asset universe: **5 assets, 2 platforms, both Linux**.

## What a deployable Windows RC needs (per the skill + deploy script)

| Requirement | Published? |
| --- | --- |
| `rc-*`/`compiler-v*` release with a **windows-x86_64** (`x86_64-pc-windows-msvc` or GNU) compiler asset that passes the full-CLI gate (`--version` + `-c 'print "gh-rc-deploy-ok"'`, not a PHASE=1..3 bootstrap-only `.spk`) | NO — no windows asset in any release |
| `simple` (full-CLI Stage-4 compiler) for windows | NO |
| `simple_build_runner` for windows (tools-* release) | NO — no tools release exists |
| `simple_test_runner` for windows (tools-* release) | NO — no tools release exists |

Note: the published `simple-bootstrap-*` assets are Linux-only `.spk` bootstrap
packages; even on a Linux host the deploy script would need to verify they carry a
Stage-4 full-CLI compiler (the script scans older `rc-*` releases and rejects
bootstrap-only `.spk`s — with only one release ever published there is nothing to
fall back to).

## Rows blocked on Windows RC publication (todo_db.sdn, release/1.0.0)

All five probed rows keep their current status; each received a
`2026-12-22 rcd-o:` note recording this probe.

| Row | Awaited condition (abbrev.) | Status after probe |
| --- | --- | --- |
| 862 | Off-host Windows x86_64 Phase 3a/3b/4 static host + XRay + backend DLL qualification run | verification_pending — no published Windows binary to shortcut the from-source bootstrap; remains a from-source host run |
| 936 | Live Windows HIR V4 Job Object acceptance (`WINDOWS_HIR_V4_HOST_BINARY` Stage-4 binary) | verification_pending — no Stage-4 windows binary published |
| 948 | Live Windows host v2/v3/v4 acceptance (`SIMPLE_WINDOWS_HOST_V234_BINARY` Stage-4 binary) | verification_pending — no Stage-4 windows binary published |
| 1505 | Stage-4 `x86_64-pc-windows-msvc` `simple.exe` (> rc.71) deployment to fix `invalid operands for >=` on `bin/simple run <spec>` | verification_pending — no such asset published |
| 1506 | Windows CI `libsimple_compiler_backfill.a` producer + full Windows Stage-4 self-link | verification_pending — no Windows build products published |

## Unblock paths

1. Run the Windows stage of the RC publish workflow with `publish=true` so a
   `rc-*` release carries `simple*-windows-x86_64*` assets (the tree already has
   `scripts/release/publish-win-stage-rc.shs`).
2. Run `platform-wide-tools-rc.yml` with `publish=true` to create the first
   `tools-*` release (`simple_test_runner` / `simple_build_runner`).
3. Re-run `sh scripts/release/deploy-gh-rc-local.shs` on a Windows host; it will
   SHA-256-verify and smoke-gate the binaries into `bin/release/<triple>/`.

## Receipts

- `gh release list --repo ormastes/simple --limit 100` → 1 release (`rc-1.0.0-rc.78`).
- `gh release view rc-1.0.0-rc.78 --json assets` → asset table above (verbatim names/sizes).
- Downloaded `.sha256` sidecars to scratch `/d/dev/simple/.claude/tmp/rc-deploy/` and recorded hashes above; scratch deploy receipt
  `GH_RC_DEPLOY.sdn` written by the failed-closed deploy (all three binaries `missing`).
- No binary was deployed anywhere; repo `bin/` untouched by this probe.
