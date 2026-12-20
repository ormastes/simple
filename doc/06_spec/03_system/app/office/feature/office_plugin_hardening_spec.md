# office_plugin_hardening_spec

> Simple Office Plugin Hardening Manual (PH-10, PH-11, PH-12)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# office_plugin_hardening_spec

Simple Office Plugin Hardening Manual (PH-10, PH-11, PH-12)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/office/feature/office_plugin_hardening_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

Simple Office Plugin Hardening Manual (PH-10, PH-11, PH-12)

Demonstrates hardened Office plugin boundaries on `release/1.0.0`:
versioned exact plugin alias resolution with explicit ambiguity/missing
diagnostics, Writer two-window Korean IME editing with bounded undo byte
caps and safe disposal, Calc 48/7 live GUI/semantic parity with epoch-scoped
provider isolation and batched redraws, and Slides monotonic stable IDs with
visible+overscan thumbnail windowing and explicit provider-absence reporting.

## Scenarios

### Simple Office Hardening (PH-10, PH-11, PH-12)

#### verifies alias resolution, Writer IME/undo/dispose, Calc 48/7 parity and isolation, and Slides stable IDs and windowing

_Requirements: `REQ-PH-010`_

_Section: PH-10 Writer, PH-11 Calc, and PH-12 Slides Hardening_

- PH-10: Resolve legacy Office plugin aliases explicitly
   - Expected: builtin_id equals `writer`
   - Expected: "office-word" equals `Resolved`
- PH-10: Edit two independent Writer windows with Korean IME text, stale revision guard, byte-capped undo, save/reopen, and dispose
   - Expected: w1_reopened.plain_text() contains `ime`
   - Expected: w2.plain_text() contains `Peer`
   - Expected: w1.undo_bytes <= 96 is true
   - Expected: word_app_is_registered(w1_id) is false
- PH-11: Run Calc 48 and 7 fixture with same-session HTML/semantic readback, save/reopen, and bounded events
   - Expected: gui_host.apply_action(calc_access_cell_id("A1"), "select", "", "s1") is true
   - Expected: gui_host.apply_action(calc_access_formula_input_id(), "type_text", "6", "s2") is true
   - Expected: gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s3") is true
   - Expected: gui_host.apply_action(calc_access_cell_id("A2"), "select", "", "s4") is true
   - Expected: gui_host.apply_action(calc_access_formula_input_id(), "type_text", "8", "s5") is true
   - Expected: gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s6") is true
   - Expected: gui_host.apply_action(calc_access_cell_id("B1"), "select", "", "s7") is true
   - Expected: gui_host.apply_action(calc_access_formula_input_id(), "type_text", "=A1*A2", "s8") is true
   - Expected: gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s9") is true
   - Expected: gui_host.apply_action(calc_access_cell_id("C1"), "select", "", "s10") is true
   - Expected: gui_host.apply_action(calc_access_formula_input_id(), "type_text", "=AVG(A1:A2)", "s11") is true
   - Expected: gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s12") is true
   - Expected: live_html contains `48`
   - Expected: live_html contains `7`
   - Expected: cell_display_text(gui_host.controller.sheet.get_cell("B1")) equals `48`
   - Expected: cell_display_text(gui_host.controller.sheet.get_cell("C1")) equals `7`
   - Expected: gui_host.controller.events.len() <= UI_ACCESS_MAX_EVENTS is true
   - Expected: cell_display_text(reopened_wb.active().get_cell("B1")) equals `48`
   - Expected: cell_display_text(reopened_wb.active().get_cell("C1")) equals `7`
   - Expected: cell_display_text(gs_edit.session.sheet.get_cell("B1")) equals `80`
   - Expected: cell_display_text(gs_undo.session.sheet.get_cell("B1")) equals `48`
   - Expected: cell_display_text(gs_undo.session.sheet.get_cell("C1")) equals `7`
   - Expected: msg equals `Ok`
- PH-11: Isolate parallel workbooks with distinct same-named providers and batch terminal redraws
   - Expected: ctx1.bind_provider(_rate_desc(), _rate_x2) is true
   - Expected: ctx2.bind_provider(_rate_desc(), _rate_x5) is true
   - Expected: sheet_function_registry_has("RATE") is false
   - Expected: term_host.apply_terminal_batch([10, 52, 50, 10]) equals `1`
- PH-12: Verify Slides monotonic IDs, visible+overscan thumbnail window cap, and explicit provider-absence reporting
   - Expected: second_added_id != first_added_id is true
   - Expected: win.rendered_count <= 16 is true
   - Expected: slide_count(slides.presentation) equals `before_slides`


<details>
<summary>Executable SSpec</summary>

Runnable source: 110 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("PH-10: Resolve legacy Office plugin aliases explicitly")
match office_plugin_resolve("office-word"):
    case OfficePluginResolution.Resolved(_, builtin_id, _, _):
        expect(builtin_id).to_equal("writer")
    case _:
        expect("office-word").to_equal("Resolved")

step("PH-10: Edit two independent Writer windows with Korean IME text, stale revision guard, byte-capped undo, save/reopen, and dispose")
var w1 = WordApp.open("doc1.md", "title: Doc1\nStart")
var w2 = WordApp.open("doc2.md", "title: Doc2\nPeer")
val ime = "한글 입력 테스트"
match w1.apply_text_edit(0, ime):
    case Ok(rev): expect(rev).to_equal(1)
    case Err(msg): expect(msg).to_equal("Ok")
match w1.apply_text_edit(0, "stale"):
    case Ok(_): expect("stale").to_equal("Err")
    case Err(msg): expect(msg.contains("stale revision")).to_equal(true)
val saved_doc = w1.save()
var w1_reopened = WordApp.open("doc1.md", saved_doc)
expect(w1_reopened.plain_text().contains(ime)).to_equal(true)
expect(w2.plain_text().contains("Peer")).to_equal(true)
w1.set_undo_limits(4, 96)
var step_i: i64 = 0
while step_i < 5:
    val _ = w1.apply_text_edit(w1.revision, "payload-{step_i}-0123456789abcdef")
    step_i = step_i + 1
expect(w1.undo_bytes <= 96).to_equal(true)
val w1_id = w1.id
w1.dispose()
expect(word_app_is_registered(w1_id)).to_equal(false)
w2.dispose()
w1_reopened.dispose()

step("PH-11: Run Calc 48 and 7 fixture with same-session HTML/semantic readback, save/reopen, and bounded events")
val tmp_csv = "/tmp/ph11_calc_spipe.csv"
file_write(tmp_csv, "\n")
var gui_ctrl = calc_access_controller_with_sheet(Sheet.new("PH11"))
gui_ctrl.app.visible_cols = 4
gui_ctrl.app.visible_rows = 4
var gui_host = CalcGuiHost.with_controller(gui_ctrl)
expect(gui_host.apply_action(calc_access_cell_id("A1"), "select", "", "s1")).to_equal(true)
expect(gui_host.apply_action(calc_access_formula_input_id(), "type_text", "6", "s2")).to_equal(true)
expect(gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s3")).to_equal(true)
expect(gui_host.apply_action(calc_access_cell_id("A2"), "select", "", "s4")).to_equal(true)
expect(gui_host.apply_action(calc_access_formula_input_id(), "type_text", "8", "s5")).to_equal(true)
expect(gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s6")).to_equal(true)
expect(gui_host.apply_action(calc_access_cell_id("B1"), "select", "", "s7")).to_equal(true)
expect(gui_host.apply_action(calc_access_formula_input_id(), "type_text", "=A1*A2", "s8")).to_equal(true)
expect(gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s9")).to_equal(true)
expect(gui_host.apply_action(calc_access_cell_id("C1"), "select", "", "s10")).to_equal(true)
expect(gui_host.apply_action(calc_access_formula_input_id(), "type_text", "=AVG(A1:A2)", "s11")).to_equal(true)
expect(gui_host.apply_action(calc_access_confirm_edit_id(), "invoke", "", "s12")).to_equal(true)
val live_html = gui_host.html()
expect(live_html.contains("48")).to_equal(true)
expect(live_html.contains("7")).to_equal(true)
expect(cell_display_text(gui_host.controller.sheet.get_cell("B1"))).to_equal("48")
expect(cell_display_text(gui_host.controller.sheet.get_cell("C1"))).to_equal("7")
expect(gui_host.controller.events.len() <= UI_ACCESS_MAX_EVENTS).to_equal(true)

val wb_sdn = workbook_save(Workbook(title: "PH11", sheets: [gui_host.controller.sheet], active_sheet: 0))
match workbook_load(wb_sdn):
    case Ok(reopened_wb):
        expect(cell_display_text(reopened_wb.active().get_cell("B1"))).to_equal("48")
        expect(cell_display_text(reopened_wb.active().get_cell("C1"))).to_equal("7")
        val gs0 = session_new(reopened_wb.active(), "A1")
        val gs_edit = session_edit_undoable(gs0, history_new(), "A1", "10", empty_validation_rules())
        expect(cell_display_text(gs_edit.session.sheet.get_cell("B1"))).to_equal("80")
        val gs_undo = session_undo(gs_edit.session, gs_edit.history)
        expect(cell_display_text(gs_undo.session.sheet.get_cell("B1"))).to_equal("48")
        expect(cell_display_text(gs_undo.session.sheet.get_cell("C1"))).to_equal("7")
    case Err(msg):
        expect(msg).to_equal("Ok")

step("PH-11: Isolate parallel workbooks with distinct same-named providers and batch terminal redraws")
sheet_function_registry_reset()
var ctx1 = WorkbookEvalContext.new("wb1")
var ctx2 = WorkbookEvalContext.new("wb2")
expect(ctx1.bind_provider(_rate_desc(), _rate_x2)).to_equal(true)
expect(ctx2.bind_provider(_rate_desc(), _rate_x5)).to_equal(true)
expect(sheet_function_registry_has("RATE")).to_equal(false)
var s1 = Sheet.new("S1")
s1.set_value("A1", "4")
var s2 = Sheet.new("S2")
s2.set_value("A1", "4")
match ctx1.evaluate_formula_in_context("=RATE(A1)", s1):
    case CellValue.NumberVal(n): expect(n).to_equal(8.0)
    case _: expect("wb1 RATE").to_equal("8.0")
match ctx2.evaluate_formula_in_context("=RATE(A1)", s2):
    case CellValue.NumberVal(n): expect(n).to_equal(20.0)
    case _: expect("wb2 RATE").to_equal("20.0")
var term_host = CalcSessionHost.open(tmp_csv)
expect(term_host.apply_terminal_batch([10, 52, 50, 10])).to_equal(1)
file_delete(tmp_csv)

step("PH-12: Verify Slides monotonic IDs, visible+overscan thumbnail window cap, and explicit provider-absence reporting")
var slides = SlidesApp.new()
slides.add_slide(SlideLayout.Blank)
val first_added_id = slides.presentation.slides[1].id
slides.delete_slide(1)
slides.add_slide(SlideLayout.Blank)
val second_added_id = slides.presentation.slides[1].id
expect(second_added_id != first_added_id).to_equal(true)
val win = compute_thumbnail_window(500, 120, 12, 2)
expect(win.rendered_count <= 16).to_equal(true)
slide_layout_registry_reset()
val before_slides = slide_count(slides.presentation)
match slides.add_slide_by_layout_id("nonexistent_layout_provider"):
    case Ok(_): expect("provider").to_equal("Err")
    case Err(msg): expect(msg.contains("unavailable")).to_equal(true)
expect(slide_count(slides.presentation)).to_equal(before_slides)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
