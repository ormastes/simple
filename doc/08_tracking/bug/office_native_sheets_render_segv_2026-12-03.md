# Office native host: rendering the Sheets app exits 139 (2026-12-03)

Status: SUPERSEDED (migrated to https://github.com/ormastes/simple-ide/blob/7ab316953e986d56363dc18483d60cac5454a3e9/doc/08_tracking/bug/db/office_native_sheets_render_segv_2026-12-03.sdn)
`test/05_perf/memory/native_host_frame_replace_memory_spec.spl` (R5 of the GPU
offload replan). Not investigated.

## Symptom

On `release/1.0.0` at `0f65e24c020`, seed sha256 `a02ac5abb6f2b5db`
(`04c67a0a3cd`, features `vulkan,cuda`):

```
var st = office_native_state_new("launcher", "software")   # renders, 576,000 px
st = office_native_click(st, 318, 186).0                    # Segmentation fault, rc=139
```

The click opens Sheets. It crashes with the unmodified
`src/app/office/gui_native_host.spl` from `0f65e24c020`, under both
`SIMPLE_JIT_SPEC_ENTRY=1 simple run` and plain `simple run`.

`office_native_state_new("sheets", "software")` also exits 139 before its
first frame. That run used the R5 tree, whose only change to the file is the
`office_native_host_adopt` helper and its call sites in the window loop and
the HTTP handler, none of which that call reaches.

`launcher` and `word` render and re-render (`office_native_type`) cleanly.

## Effect

The Office native host cannot show Sheets on this seed. The R5 memory spec
drives the Word app for that reason.

`test/03_system/app/ui/feature/ide_office_caret_native_gui_spec.spl:78`
performs the same click. Whether that spec passes under `simple test` was not
checked.

## Next step

Find the faulting call in `_office_render_state` for `canonical == "sheets"`
(`_office_demo_sheet_session`, the sheet body draw).
