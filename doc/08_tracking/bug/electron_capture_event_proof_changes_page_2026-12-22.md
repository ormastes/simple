# The Electron capture script changes the page under test without saying so

**Bug ID:** `electron_capture_event_proof_changes_page_2026-12-22`
**Status:** open (P2); fix is on branch work/rel100-theme-vkeq-20261222, not landed
**Created:** 2026-12-22
**Updated:** 2026-12-22
**File:** `tools/electron-live-bitmap/capture_html_argb.js` (`collectEventProof`)
**Reproducible by:** `ELECTRON_BIN=<electron> node tools/electron-live-bitmap/capture_page_state_check.js`
**Shard:** `doc/08_tracking/bug/db/electron_capture_event_proof_changes_page_2026-12-22.sdn`

## Description

On a page with at least one button and one text field the script clicks the first button, focuses
the first field and types "XX", and only then takes the picture. The picture and every seek frame
show the typed text, the focus ring and sometimes the caret. Nothing in the log or the frame said so.

Found on the theme gallery pages: software and GPU captures of one page differed by up to 224
levels, at the caret. The controls and shell pages were changed. The data pages have no button, so
the step did not act on them.

## Fix

- `ELECTRON_CAPTURE_EVENT_PROOF=0` turns the step off, waits for fonts and hides the caret.
  The default stays on, because other evidence gates read the proof.
- When the step acts, the script prints "event proof acted: yes", and the picture and proof files
  carry the field "event proof acted".
- The proof has `page_state_unchanged`: focused element and all field values before and after.
- `engine_equality_run.js` turns the step off and refuses a capture where the page changed.

## Prevention

`capture_page_state_check.js` captures a page with one button and one field with the step off (state
unchanged, no line) and on (state changed, line printed, different pixels), and a page without a button.

## Second fault, in the first fix

8815b4f02b3fb hid the caret with a style rule for every element. That made Chromium raster a paused,
scaled panel differently: 72575 pixels, up to 106 levels, at 0 ms on glass_dark__data. The caret is
now hidden on the focused field only, and `page_state_unchanged` also covers the caret colour.

## Limit

In the middle of a scale animation there is no single Chromium picture: the raster of the scaled layer
depends on earlier frames (up to 37 levels between two pages with the same values). At rest
(1000 ms), three of four theme pages equal the same page without the animation; the fourth
(liquid_light__data) differs by 1 level in 6159 of 1296000 pixels.

## Open

Pictures made earlier for a page with a button and a field are not usable as a reference. The other
gates that use this script still run with the step on; nobody has checked whether they compare pixels.
