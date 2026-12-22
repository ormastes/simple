# Feature: media-editor-raster

## Raw Request
with spipe skill impl fully media editor and related simple lib updates. make production level. fable to plan.

## Task Type
feature

## Refined Goal
Make the drawing owners in `src/lib` paint, composite, undo and convert real pixels, so that `ormastes/simple-media-editor` can build its canvas on them.

## Acceptance Criteria
- AC-1: A radius 2 dab at (16.5,16.5) on layer 2 of a 64x64 document sets 13 pixels, (16,16) is 255,0,0,255, and every other word is unchanged. PASS `raster_edit_spec.spl`
- AC-2: `flatten_document` applies visibility, opacity, mask and isolated group opacity, for all 13 blend modes. PASS `raster_flatten_spec.spl`
- AC-3: Each finished gesture is one undo step that restores exact words; a cancelled gesture changes nothing. PASS `tool_app_stroke_spec.spl`
- AC-4: Layer words convert to and from codec ARGB without a channel swap. PASS `raster_pixel_convert_spec.spl`
- AC-5: Each fixed defect has a reproducing spec and a row in the gap record. PASS
- AC-6: Knowledge update: feature_expert `media_editor`, the gap record, `capability_owners.sdn`. `doc/07_guide` N/A: no user command changes here.

## Architecture
<!-- sdn-diagram:id=media-editor-raster -->
document.spl (layers, groups) -> raster_edit.spl (stroke -> patch -> apply/invert) -> tool_app.spl (gesture, undo)
document.spl -> composite.spl (blend, flatten) -> pixel.spl (RGBA word -> ARGB u32) -> codecs, Engine2D

## Cooperative Review
Planned by Fable. One deviation: all blend modes are implemented rather than refused, which closes G2.

## Phase
verify-done

## Log
- red: `tool_app_stroke_spec.spl` 0/2, "unknown static method new on class DrawingDocument".
- verify: 8 drawing specs pass, 50 examples, on the seed interpreter.
- verify: JIT at 1920x1080: stroke 48 ms, flatten of three layers 243 ms.
- refactor: async tier copies replaced by forwards.
- limit: the self-hosted binary on this host has no `test` command; evidence is from the seed.
- found by the app: `add_layer` and `MutableSelection.add_point` changed their source in compiled code. Spec `document_value_spec.spl`, red first under `SIMPLE_JIT_SPEC_ENTRY=1`.
- verify: the five specs of this slice pass interpreted and compiled.
- filed: `jit_push_expression_mutates_source_2026-12-23`, `jit_result_coalesce_returns_pointer_2026-12-23`.
- verify: core purity rules applied by hand (no ripgrep on this host): no match in the 6 changed core files.
