# model3d mesh scenes and views

> `render`, `view` and `pick` share their camera, section and node options. A

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# model3d mesh scenes and views

`render`, `view` and `pick` share their camera, section and node options. A

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #model3d-view |
| Category | App / CLI Surface |
| Status | Implemented |
| Source | `test/02_integration/app/model3d/model3d_view_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

`render`, `view` and `pick` share their camera, section and node options. A
mesh scene may come from another program, so every index and coordinate is
checked before use.

## Scenarios

### a mesh scene

#### is inspected with its true counts and bounds

- inspect the plate
   - Expected: r.exit_code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("inspect the plate")
val r = run_cli("inspect {PLATE}")
expect(r.exit_code).to_equal(0)
expect(r.stdout).to_contain("unit: mm")
expect(r.stdout).to_contain("tris=8 verts=8")
expect(r.stdout).to_contain("totals: tris=22 verts=48")
expect(r.stdout).to_contain("bounds: min=(-32.0, 0.0, -18.0) max=(32.0, 11.0, 18.0)")
```

</details>

#### is refused when a number in it is wrong

- break one index, one coordinate and one list
   - Expected: index.exit_code equals `1`
   - Expected: changed_scene("negative", "[0, 7, 4]", "[0, 7, -1]").exit_code equals `1`
   - Expected: changed_scene("fraction", "[0, 7, 4]", "[0, 7, 1.5]").exit_code equals `1`
   - Expected: changed_scene("far", "[-32, 5, -18]", "[-3200000000000, 5, -18]").exit_code equals `1`
   - Expected: changed_scene("short", "[-32, 5, -18]", "[-32, 5]").exit_code equals `1`
   - Expected: changed_scene("no_mesh", "vertices:", "points:").exit_code equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("break one index, one coordinate and one list")
val index = changed_scene("bad_index", "[0, 7, 4]", "[0, 7, 8]")
expect(index.exit_code).to_equal(1)
expect(index.stdout).to_contain("triangles[7]: element 2 is not a vertex number in 0..7")
expect(changed_scene("negative", "[0, 7, 4]", "[0, 7, -1]").exit_code).to_equal(1)
expect(changed_scene("fraction", "[0, 7, 4]", "[0, 7, 1.5]").exit_code).to_equal(1)
expect(changed_scene("far", "[-32, 5, -18]", "[-3200000000000, 5, -18]").exit_code).to_equal(1)
expect(changed_scene("short", "[-32, 5, -18]", "[-32, 5]").exit_code).to_equal(1)
expect(changed_scene("no_mesh", "vertices:", "points:").exit_code).to_equal(1)
```

</details>

### render options

#### keep the previous picture when stopped halfway through writing

- draw the plate, then again from another side with files limited to 100 KB
   - Expected: run_cli("render {PLATE} --out {path}").exit_code equals `0`
   - Expected: stopped.exit_code == 0 is false
   - Expected: file_read(path) == before is true
- without the limit the new picture takes its place
   - Expected: run_cli("render {PLATE} --eye 60,90,10 --out {path}").exit_code equals `0`
   - Expected: file_read(path) == before is false
- a pipe stays a pipe, and a file that may not be written is refused
   - Expected: shell("chmod 444 {path}; {CLI} render {PLATE} --out {path}").exit_code equals `1`
- a folder that does not exist yet is made
   - Expected: run_cli("render {PLATE} --out {deep}").exit_code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("draw the plate, then again from another side with files limited to 100 KB")
val path = "{OUT_DIR}/whole.ppm"
expect(run_cli("render {PLATE} --out {path}").exit_code).to_equal(0)
val before = file_read(path)
expect(before.len()).to_be_greater_than(200000)
val stopped = shell("ulimit -c 0; ulimit -f 100; {CLI} render {PLATE} --eye 60,90,10 --out {path}")
expect(stopped.exit_code == 0).to_equal(false)
expect(file_read(path) == before).to_equal(true)
val _ = shell("rm -f {path}.tmp.*")
step("without the limit the new picture takes its place")
expect(run_cli("render {PLATE} --eye 60,90,10 --out {path}").exit_code).to_equal(0)
expect(file_read(path) == before).to_equal(false)
step("a pipe stays a pipe, and a file that may not be written is refused")
val piped = shell("rm -f {OUT_DIR}/pipe; mkfifo {OUT_DIR}/pipe; (timeout 60 cat {OUT_DIR}/pipe | wc -c) & {CLI} render {PLATE} --out {OUT_DIR}/pipe >/dev/null; wait; test -p {OUT_DIR}/pipe && echo still a pipe")
expect(piped.stdout).to_contain("444319")
expect(piped.stdout).to_contain("still a pipe")
expect(shell("chmod 444 {path}; {CLI} render {PLATE} --out {path}").exit_code).to_equal(1)
val _ = shell("chmod 644 {path}")
step("a folder that does not exist yet is made")
val deep = "{OUT_DIR}/new_folder/a/b.ppm"
expect(run_cli("render {PLATE} --out {deep}").exit_code).to_equal(0)
expect(file_read(deep).len()).to_be_greater_than(200000)
```

</details>

#### fit the scene and leave the window in the plate open

- look from above
   - Expected: run_cli("render {PLATE} --view top --shade off --out {out}").exit_code equals `0`
   - Expected: pixel(out, 128, 96) equals `204 48 32`
   - Expected: pixel(out, 2, 2) equals `BACKGROUND`
   - Expected: open > 8 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("look from above")
val _ = mkdir_p(OUT_DIR)
val out = "{OUT_DIR}/top.ppm"
expect(run_cli("render {PLATE} --view top --shade off --out {out}").exit_code).to_equal(0)
expect(pixel(out, 128, 96)).to_equal("204 48 32")
expect(pixel(out, 2, 2)).to_equal(BACKGROUND)
# the middle of the window is at x = 12, z = 8 and shows nothing
var open = 0
for x in 129..200:
    if pixel(out, x, 121) == BACKGROUND:
        open = open + 1
expect(open > 8).to_equal(true)
```

</details>

#### cut, hide and isolate

- remove the right half
   - Expected: run_cli("render {PLATE} --view top --shade off --section x=0 --out {out}").exit_code equals `0`
   - Expected: pixel(out, 100, 96) equals `204 48 32`
   - Expected: pixel(out, 150, 96) equals `BACKGROUND`
   - Expected: run_cli("render {PLATE} --view top --shade off --section=-x=0 --out {out}").exit_code equals `2`
   - Expected: run_cli("render {PLATE} --view top --shade off --section -x=0 --out {out}").exit_code equals `0`
   - Expected: pixel(out, 100, 96) equals `BACKGROUND`
- show only the pin
   - Expected: run_cli("render {PLATE} --view top --shade off --only pin --out {out}").exit_code equals `0`
   - Expected: pixel(out, 128, 96) equals `48 192 64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("remove the right half")
val out = "{OUT_DIR}/cut.ppm"
expect(run_cli("render {PLATE} --view top --shade off --section x=0 --out {out}").exit_code).to_equal(0)
expect(pixel(out, 100, 96)).to_equal("204 48 32")
expect(pixel(out, 150, 96)).to_equal(BACKGROUND)
expect(run_cli("render {PLATE} --view top --shade off --section=-x=0 --out {out}").exit_code).to_equal(2)
expect(run_cli("render {PLATE} --view top --shade off --section -x=0 --out {out}").exit_code).to_equal(0)
expect(pixel(out, 100, 96)).to_equal(BACKGROUND)
step("show only the pin")
expect(run_cli("render {PLATE} --view top --shade off --only pin --out {out}").exit_code).to_equal(0)
expect(pixel(out, 128, 96)).to_equal("48 192 64")
expect(run_cli("render {PLATE} --hide lid --out {out}").stdout).to_contain("no node is named \"lid\"")
```

</details>

#### refuse a camera given twice

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val r = run_cli("render {PLATE} --view top --eye 0,0,9 --out {OUT_DIR}/never.ppm")
expect(r.exit_code).to_equal(2)
expect(r.stdout).to_contain("exclude each other")
```

</details>

### pick

#### names the node under a pixel

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val hit = run_cli("pick {PLATE} --view top --at 128,96")
expect(hit.exit_code).to_equal(0)
expect(hit.stdout).to_contain("plate/frame.top at (")
expect(run_cli("pick {PLATE} --view top --at 1,1").stdout).to_contain("nothing at 1,1")
expect(run_cli("pick {PLATE} --view top --at 256,1").exit_code).to_equal(2)
```

</details>

### view without a window

#### carries out the steps of the live viewer

- select the plate, hide it, and look at what is left
   - Expected: r.exit_code equals `0`
   - Expected: pixel(out, 128, 96) equals `48 192 64`
   - Expected: run_cli("view {PLATE} --do dance --out {out}").exit_code equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("select the plate, hide it, and look at what is left")
val out = "{OUT_DIR}/steps.ppm"
val r = run_cli("view {PLATE} --shade off --do 'top pick:128,96 wider wider hide' --out {out}")
expect(r.exit_code).to_equal(0)
expect(r.stdout).to_contain("plate/frame.top at (")
expect(pixel(out, 128, 96)).to_equal("48 192 64")
expect(run_cli("view {PLATE} --do dance --out {out}").exit_code).to_equal(2)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
