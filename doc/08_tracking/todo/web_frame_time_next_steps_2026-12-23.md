# Web renderer frame time: later steps

Status: written down for later, nothing implemented. Measured on Windows, CPU lane, 1440 x 920. Repeating an
unchanged page without painting is handled separately and does not help a page that changes.

1. **Paint only what changed.** Compare the old and new display list, widen the damaged area by the reach of
   blur and shadow, clip every command to it. Needed for 16.7 ms at small changes (hover, caret, scrolling).
   Place: `simple_web_layout_engine2d_fast.spl` and `draw_ir_adv.spl`; `web_draw_ir_damage_consumer.spl` already
   compares compositions. Risk: high, at the edges of blur and shadow. Proof: a partial repaint equals a full
   one for many damage positions. Saving not estimated.
2. **Read style texts once.** Turn the style values of each command into a typed record when the display list is
   made. Looking them up again takes 0.19 to 0.30 s of a frame (measured), also in the first frame. Proof: record
   and text lookup agree on all theme pages.
3. **Keep the blurred backdrop of a glass panel** while nothing below it was painted; needs the damage
   information of step 1. At most 27 to 39 % of the second frame (measured share).
