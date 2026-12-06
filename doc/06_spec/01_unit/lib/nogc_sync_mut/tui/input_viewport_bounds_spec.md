# U02 canonical input viewport bounds

Manual scenario companion for
`test/01_unit/lib/nogc_sync_mut/tui/input_viewport_bounds_spec.spl`.
Requirement: REQ-SSPEC-UNIT; U02 resize and input-state component contract.
This is not evidence of integrated SSpec execution or terminal presentation.

## Collapsed and negative height

1. Construct one populated input with prompt `> `, value `abc`, cursor at 3.
2. Render widths 6 and 1 at heights 0 and -2.
3. Require zero rows for all four combinations; value and cursor remain unchanged.

## Collapse, focus and reopen

1. Render width 6, height 1. Require one row, prompt `> `, value `abc ` and cursor column 5.
2. Clear focus and collapse height to zero. Require zero rows, focus false,
   preserved value `abc` and cursor 3.
3. Restore focus, width 4 and height 2. Require exactly two rows; first row has
   prompt `> ` and value `c `, second row four spaces. Require cursor column 3.
   Value and cursor remain unchanged.

Current integrated spec execution: pending. Historical native component controls
are recorded separately in the existing release performance verification plan.
