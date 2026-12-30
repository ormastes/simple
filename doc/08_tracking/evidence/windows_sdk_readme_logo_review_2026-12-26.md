# Windows SDK Handover — README and Logo Second Review (TODO 1599)

- **Date:** 2026-12-26 (02:04 UTC / 11:04 KST)
- **Environment:** `windows_x86_64`
- **Base revision reviewed:** `5f237b0d9ec` (`origin/release/1.0.0`)
- **PRs reviewed:**
  - `#18849` (`dbc00d5f8de1148927fb7b4b5e05585d99b9f181`, merged `2026-12-20T11:09:17Z`) — `docs: professional README files and logo header`
  - `#18906` (`a3e3e7259ee5564a7a73dc76697fb4dd5c0b2e58`, merged `2026-12-20T14:44:32Z`) — `docs(readme): center badge row under the logo`
- **Status:** Second review complete (pass with 3 non-blocking follow-up notes below).

## Scope Verified

Files from `#18849` and `#18906`:
- `README.md`
- `assets/brand/simple-iceman.svg` (blob `59280262832aed1837ec5a99b05166f55eab6c23`)
- `assets/FILE.md`
- `scripts/check/workspace_root_baseline.txt`
- `examples/README.md`
- `plugins/spipe/README.md`
- `src/compiler/README.md`
- `src/os/README.md`
- `tools/lsp-mcp-registry/README.md`
- `tools/mcp-registry/README.md`

Also verified that GitHub's default branch (`main`) README contains both `assets/brand/simple-iceman.svg` and the centered HTML badge row from `#18906`.

## 1. Logo Review (`assets/brand/simple-iceman.svg`)

- **XML / accessibility:** Valid `<svg>` XML, `viewBox="0 0 64 64"`, `width="128"`, `height="128"`, `role="img"`, `aria-labelledby="t"`, `<title id="t">Simple Ice Man</title>`.
- **Source fidelity:** Matches the `iceman_core` motif in `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl` and `app_id: "iceman"` (`PrismAzure`: gradient `#184384` -> `#0E2958`, glyph `#FFFFFF`, accent `#BAE6FD`) in `src/lib/common/ui/studio_icon_catalog_v2.spl`.
- **Visual render inspection:**
  - Rendered to PNG via `rsvg-convert` at `512x512` and `96x96` and inspected visually.
  - Rendered via headless Microsoft Edge (`msedge.exe --headless`) at `96px` and `32px` on both light (`#ffffff`) and dark (`#0d1117`) backgrounds.
  - Result: Clean, symmetric, centered Ice Man silhouette with scarf, nose, eyes, and two buttons. Legible at both 96px and 32px with zero clipping or aliasing artifacts.

## 2. Rendered Header & Badge Row Review (`README.md`)

- Fetched GitHub-rendered HTML via `gh api -H "Accept: application/vnd.github.html+json" "/repos/ormastes/simple/readme?ref=release/1.0.0"` (22,542 bytes) and rendered it in headless Microsoft Edge with the local SVG substituted.
- Result: Logo, `<h1>Simple Language</h1>`, subtitle, and all four shields.io badges (`release 1.0.0-rc.1`, `install 1.0 guide`, `license Apache 2.0`, `docs guides`) render centered in a single horizontal row (confirming `#18906` resolved the stacked left-aligned markdown badge issue).

## 3. Link & Reachability Verification

- **Local relative links and image sources across all 7 READMEs:** `61/61` resolve against `origin/release/1.0.0`.
- **Shields.io badge URLs (4/4):** All return HTTP 200 (`image/svg+xml;charset=utf-8`).
- **Primary site URLs:**
  - `https://github.com/ormastes/simple` — HTTP 200
  - `https://github.com/ormastes/simply` — HTTP 200
  - `https://ormastes.github.io/simply/` — HTTP 200
  - `https://ormastes.github.io/simply/downloads/` — HTTP 200 (`title: simply — Simple Downloads`, `36341` bytes; mentions `sdk-1.0.0-rc.1`, `linux-x86_64`, `windows-x86_64`; does not yet mention `sdk-1.0.0-rc.2`).
- **External URLs in `README.md`:** `26/29` return HTTP 200; `3/29` return HTTP 404 to unauthenticated visitors (Finding 1 below).
- **External URLs in the other 6 READMEs:** `6/6` return HTTP 200.

## 4. Non-Blocking Findings / Follow-Ups

1. **Three private repositories linked in `README.md` Ecosystem table return HTTP 404 publicly:**
   - `https://github.com/ormastes/simple-spostgre` (`visibility: "private"`, not archived)
   - `https://github.com/ormastes/simple-llm-cli-tools` (`visibility: "private"`, not archived)
   - `https://github.com/ormastes/korean_stock_mcp` (`visibility: "private"`, not archived)
   - None of these three appear in `.gitmodules` or `ormastes/simply/README.md`.
   - **Follow-up (owner decision):** Flip those repositories public, remove them from the public Ecosystem table, or label them as private/internal. Left untouched here pending owner preference.
2. **Minor dark-mode edge contrast (cosmetic):** On GitHub dark mode (`#0d1117`), the lower `#0E2958` gradient stop of the rounded-square tile blends subtly into the page background. The white Ice Man figure and `#BAE6FD` scarf remain crisp and high-contrast. No change required.
3. **Release badge version text:** Still reads `release 1.0.0-rc.1` (linking to `release/support.sdn`). Update when `1.0.0-rc.2` is promoted.

## 5. Related CI Snapshot (`2026-12-26T02:04:21Z`)

- Ladder run `51855880082` (`commit=4c7b648b53d18a2c19e631a76b28204191ebf08c`):
  - `rung1 / select`: `success` (`2026-12-25T22:58:37Z`)
  - `rung1 / rung 1 windows-x86_64`: `success` (`2026-12-25T23:47:29Z`)
  - `rung1 / rung 1 linux-x86_64`: `success` (`2026-12-26T00:35:29Z`)
  - `publish` (job `160370185715`): `queued` since `2026-12-26T00:35:29Z`
- No `sdk-release.yml` or `platform-wide-tools-rc.yml` run finished after `2026-12-26T01:00:00Z` (10:00 KST).
  - Latest `platform-wide-tools-rc.yml` run `51746282896` completed `failure` at `2026-12-25T21:26:54Z` (`Tools & MCP windows-x86_64 [2/simple_test_runner]` failed; published `tools-1.0.0-rc.84.2`).
- TODO 1597 and `platform-wide-tools-rc.yml` dispatch wait for `51855880082` `publish` to complete.
