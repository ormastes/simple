# Defects found by the drawable/CAD/Office lanes and not fixed there (2026-12-29)

**Status:** items 1-10, 12 and 16 fixed; 11, 13-15 and part of 17 open (after the second round,
2026-12-29). Found while implementing
`doc/03_plan/app/drawable_cad_office/replan_2026-12-29.md`. Items 1-6 were
confirmed by reading `release/1.0.0` at `26cd118c5cb`. The fixes brought
specs. Items 7-9 rested wholly or partly on lane reports. Items 10-11 were reproduced.

1. **smux accepts input for an exited child.** `pane_send_state` in
   `src/os/apps/smux/pane_io_service.spl` checks `_has_child`, which stays true
   after the child exits, and answers `Ok("accepted")`. PR #21885 guards the
   Caret callers only. Fix: check liveness in the service.
   **Fixed:** ormastes/simple-os#648. The frozen copy in `src/os` is unchanged.
2. **Caret "stop session" stops no process.** `stop_session_explicit` in
   `src/app/llm_caret/a2ui/cs_live_host.spl` dispatches `caret.session.stop`,
   and only specs call it. Fix: route it to `pane_kill` for the owned pane and
   assert that the process is gone.
   **Fixed:** ormastes/simple-caret-suite#91. The frozen copy in `src/app/llm_caret` is unchanged.
3. **Closing a changed texture reports a save that did not happen.**
   `close_drawing_tool` in both `src/lib/nogc_{sync,async}_mut/editor/app.spl`
   pushes `TextureSaved(asset_path: "")` without writing a file. Fix: save with
   `save_paint_file` or `export_png_file` (PR #21886), or emit a discard event.
   **Fixed:** #21972
4. **Phong highlights point away from the mirror direction.** `renderer3d.spl`
   computes `L - 2(N.L)N` with `L` pointing to the light, the negation of the
   reflection vector. A head-on light on a facing quad has no highlight. Fix:
   negate it and update `renderer3d_legacy_output_pin_spec` on purpose.
   **Fixed:** #21889
5. **`BinaryReader.read_string` garbles non-ASCII text.** It is documented as
   UTF-8 but maps each byte to one character (`src/lib/common/binary_io.spl`).
   Fix: use `bytes_to_text_checked`, as `paint_codec.spl` does.
   **Fixed:** #21922, #21937
6. **A small round brush tip can paint nothing.** `stamp_round` tests pixel
   centres, which are 0.71 px from a whole-number position, so a tip under about
   1.41 px wide covers none. Fix: coverage by overlap, or a one-pixel minimum.
   **Fixed:** #21972
7. **`scoped_view_service.spl` may import the wrong `types` module.** It uses
   `common.types.{Count}` without `std.`. `Count` is declared in
   `src/lib/common/types.spl`, but lane L5 found that the same unqualified path
   resolved to `src/lib/editor/types.spl`, which has no `Count`, from files in
   the same directory. The import text is confirmed; the resolution is a lane
   report. Fix: import `std.common.types`.
   **Fixed:** #21922
8. **`engine_3d_spec` fails 1 of 4.** `PhysicsWorld3D.create` receives a
   `PhysicsConfig3D` without `backend`. Three structs share that name:
   `physics/config.spl`, `physics/types3d.spl` and `physics/simple/types3d.spl`.
   **Fixed:** #21889 (wrong import in the spec)
9. **`pane_backend_spec` executes nothing.** It ends with outcome=ERROR because
   it matches `Some(previous)` on the text returned by `env_get`, so the pane
   backend has no unit cover on this host.
   **Fixed:** the pull request of this update; the examples execute again. In the
   layout with the simple-os and caret-suite sources 17 pass and 2 are skipped.
   In a plain checkout of this repository 5 still fail, because
   `smux_list_sessions` comes from ormastes/simple-os.
10. **`f()?.field` turns an `Err` into a success.** With `fails()` returning
    `Err("boom")`, `Ok(fails()?.n)` gives an `Ok` value, while `Ok((fails()?).n)`
    returns the `Err`. It looks like `?.` is taken as optional chaining, which is
    an inference. Reproduced on 2026-12-29 with the seed test runner at
    `26cd118c5cb`. Fix: propagate the `Err`, or reject `?.` on a `Result`.
    **Fixed** by owner decision ("what Rust does"): on a `Result`, `f()?.m` is
    `(f()?).m` in the seed interpreter, the seed JIT and the self-hosted HIR
    lowering. On an optional it stays safe navigation. A receiver of unknown
    type is decided by its value at run time, so an `Err` is not dropped. Spec:
    `test/01_unit/language/result_member_chain_spec.spl`. A released binary
    keeps the old meaning until it is rebuilt.
11. **`substring` counts bytes while `len()` and `s[a..b]` count characters.**
    `"aößz".substring(1, 4)` returns `ö` and half a character;
    `"aößz"[1..4]` returns `ößz`. Reproduced in the same run. See also
    `zip_text_helpers_drop_non_ascii_2026-12-28.md`, "Related".
12. **The HIR interpreter of rc.87 lacks `text.ord()` and `text.to_f64()`.**
    Fixed for the next release in #21937; until then use `char_code_at(0)` and
    `to_float()`.
13. **The released interpreter needs very much memory.** Specs of
    simple-engineering that build a part or a toolpath pass 16 GB within three
    minutes, some even with a single example, while an empty spec peaks at
    1.5 GB. Built natively, the bracket script uses 29 MB.
14. **`std.spec` does not build natively with rc.87.** `expect(x).to_equal(y)`
    ends with "unresolved method call: to_equal", and example blocks with
    "cannot materialize lambda for its declared function slot". With a bare
    `use std.spec` even `it` is unresolved, so `simple test --mode=native` falls
    back to the interpreter. simple-engineering converts its specs instead
    (`scripts/native_specs.shs`).
15. **The test-db lane of `simple test` fails with rc.87.**
    `test_db_lane_main.spl` calls `rt_hostname`, which has no binding there. The
    run prints a warning and the verdict is not affected.

Three more reports from the engineering lane did not reproduce in the first run:
`Result.map`, array `.slice` in a nested call and `"é".split("")` all worked.

16. **2D restitution was lost, and balls sank into boxes.** `world2d` took the
    bounce from the current speed in every iteration, and `collide_circle_aabb`
    returned an inverted normal in three copies.
    **Fixed:** #22016. The unused CUDA kernel text in
    `backend_gpu/gpu_solver.spl` still has the old formula.

17. **The IDE calls private helpers of `src/lib/editor/extensions/host.spl`.**
    Palette commands that fall through to the extension lookup, Save and Quit
    among them, stopped with "private fn ... is not visible".
    **Fixed in the IDE:** ormastes/simple-ide#47 reads the fields instead.
    **Open, found by reading only:** `src/ide/capabilities.spl` in ormastes/simple-ide imports
    `extension_host_with_builtin_handlers`, which is private too.
