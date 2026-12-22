# A property removed from a `.ui.sdn` file survives the reload

- **Status:** open (P2)
- **Found:** 2026-12-22, bridge lane, by `test/01_unit/app/ui.render/html_widgets_sdn_props_spec.spl`

## Symptom

The UI program reloads its `.ui.sdn` file when the file changes. A property that was deleted from the file keeps its old
value until the program is restarted. A button from which `disabled: true` was removed stays disabled.

## Repro (native `src/app/ui.electron/app.spl`, page with one button)

1. Start the program with a button `b`, label `Go`, that has `variant: "danger"` and `disabled: true`.
   It renders `class="widget-button danger" id="b" data-action="" disabled`.
2. Delete both lines, change the label to `Went`, and send one event, `{"type":"keypress","key":"x"}`.
   The label is `Went`, so the file was read again, but the class is still `widget-button danger` and the button is still
   `disabled`.
3. Start the program anew with the same file. It renders `class="widget-button" id="b" data-action=""`.

## Cause

Widget properties live in one global store with the widget id as the key (`src/lib/common/ui/widget_store_ops.spl`,
`set_internal_prop`). `build_widget_node` in `src/lib/common/ui/parse/sdn_tree.spl` only sets the properties that the
file has, and nothing removes the others. So a rebuilt node with a known id inherits what an earlier tree set. This also
applies to two trees in one process that use the same id.

## To close

The store has to drop the file's properties of a node before the node is built again, but keep state that the user made
(typed text, selection, scroll offset, focus). That needs a decision which properties are state. A test does the three
steps above and expects step 2 to equal step 3.
