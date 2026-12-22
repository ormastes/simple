# One scale factor for the desktop

Status: proposal, nothing implemented. It changes how SimpleOS looks at
3840x2160, so the owner decides before any code is written.

## Today

- This repository draws the desktop at scale 1 at every size. At 3840x2160 the
  text and buttons are half as large as intended.
- `ormastes/simple-os` uses 2 from 2200 px width and 3 from 3200 px. The rule is
  written out separately in the compositor, the frame executor and the shell.
  Drawing, hit tests and content size can disagree when one copy changes.
- Page content is not scaled in either repository.
- Scale 2 also selects the studio layout, whatever the theme is
  (`_shared_wm_is_carbon_studio`).

## Rule

One function in `src/lib/common/ui` returns the scale in thousandths:

| Screen | Scale |
|---|---|
| below 3840x2160 | 1000 |
| 3840x2160 and larger | 2000 |

Both sides must reach the limit: 3840x1080 stays at 1000. A setting overrides
the rule; allowed values are 1000, 2000 and 3000. Any other value is reported
and ignored. The virtual machine reports no physical screen size, so the rule
can only use pixels.

The scale is read once per screen mode and handed on. No other code compares a
screen width.

## What scales together

- Window chrome, bar and dock: geometry, borders, radii, shadows, icons.
- Text: drawn at the scaled size, never enlarged from a small picture.
- Hit tests: the same boxes as the drawing.
- Page content: laid out at the unscaled size and painted at the scaled one, so
  a page keeps its line breaks and becomes sharper, not smaller.
- Pointer: screen pixels everywhere; the page receives them divided by the scale.
- Damage areas and shadow insets.

## What the scale must not do

It must not select a layout. The theme alone decides between its own chrome and
the studio layout. Today's switch at 2000 is a separate fault.

## Cost

Content at scale 2 has four times the pixels. One full 3840x2160 frame is
33 MB. SimpleOS frees little memory today, so the pictures of content and
shadows must be reused in place, and the heap has to be measured before this is
switched on.

## Tests

1. The function: 1440x900, 3839x2160, 3840x1080, 3840x2160, 7680x4320, and each
   override.
2. For each scale, every button is hit at the centre of its drawn box.
3. One page at 1000 and 2000 has the same line breaks.
4. A theme with its own chrome keeps it at 2000.
5. A theme at 1000 is byte-identical to today.

## Open for the owner

simple-os would go from 3 to 2 at 3840x2160, and from 2 to 1 between 2200 and
3840 px width.
