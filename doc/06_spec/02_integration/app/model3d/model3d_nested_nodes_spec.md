# model3d nested node embedding

> `Node3` gains a `children: [Node3]` list so scenes can express simple object-in-object embedding ("rendering inside rendering", Lane D — minimal). A child's `center` is RELATIVE to its parent's world-composed center; positions compose additively down the tree. `size` stays an absolute box extent in world units (not a normalized scale factor), so it deliberately does NOT compose — a child's box is never scaled by its parent's size. `Scene3.embed(parent_name, child)` finds a node by name (searching the whole tree) and appends `child` under it, returning false if no such node exists. Rendering traversal visits parent-then-children, translating each child by its parent's already-composed world offset, capped at 8 levels deep. Flat scenes (no children — the common case) render identically to before.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# model3d nested node embedding

`Node3` gains a `children: [Node3]` list so scenes can express simple object-in-object embedding ("rendering inside rendering", Lane D — minimal). A child's `center` is RELATIVE to its parent's world-composed center; positions compose additively down the tree. `size` stays an absolute box extent in world units (not a normalized scale factor), so it deliberately does NOT compose — a child's box is never scaled by its parent's size. `Scene3.embed(parent_name, child)` finds a node by name (searching the whole tree) and appends `child` under it, returning false if no such node exists. Rendering traversal visits parent-then-children, translating each child by its parent's already-composed world offset, capped at 8 levels deep. Flat scenes (no children — the common case) render identically to before.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #model3d-nested-nodes |
| Category | App / 3D Scene Model |
| Status | Implemented |
| Source | `test/02_integration/app/model3d/model3d_nested_nodes_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`Node3` gains a `children: [Node3]` list so scenes can express simple
object-in-object embedding ("rendering inside rendering", Lane D — minimal).
A child's `center` is RELATIVE to its parent's world-composed center;
positions compose additively down the tree. `size` stays an absolute box
extent in world units (not a normalized scale factor), so it deliberately
does NOT compose — a child's box is never scaled by its parent's size.
`Scene3.embed(parent_name, child)` finds a node by name (searching the whole
tree) and appends `child` under it, returning false if no such node exists.
Rendering traversal visits parent-then-children, translating each child by
its parent's already-composed world offset, capped at 8 levels deep. Flat
scenes (no children — the common case) render identically to before.

## Key Concepts

| Concept | Description |
|---------|-------------|
| `children: [Node3]` | Default-empty list on every `Node3`; nesting is opt-in |
| Position composition | `world.center = node.center + parent.world.center` (recursive, additive) |
| Size composition | NOT composed — `size` is absolute world-unit box extent, constraint by design |
| `node_world_positions(scene)` | Pure helper: flattens the tree into `(name, world center)` pairs, parent before children |
| `Scene3.embed(parent_name, child)` | Depth-first name search + append; `false` if `parent_name` is not found |
| Depth cap | 8 levels, shared by rendering traversal and `node_world_positions` |

## Where it lives

The nodes are in `std.gpu.scene_view.scene`, which `simple model3d` and other
hosts share. Scene files have no nested nodes: programs add them with `embed`.

## Scenarios

### model3d nested nodes: world position composition

#### renders a child at its parent-relative offset composed into world space

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- renders a child at its parent-relative offset composed into world space
- Build a parent at the origin with one child offset by (1, 0, 0)
- Then the flattened world positions are parent-first, child composed
   - Expected: positions.len() equals `2`
   - Expected: positions[0].name equals `parent`
   - Expected: positions[0].pos.x equals `0.0`
   - Expected: positions[1].name equals `child`
   - Expected: positions[1].pos.x equals `1.0`
   - Expected: positions[1].pos.y equals `0.0`
   - Expected: positions[1].pos.z equals `0.0`
- Then a coarse raster smoke shows the child's color in the frame


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("renders a child at its parent-relative offset composed into world space")
step("Build a parent at the origin with one child offset by (1, 0, 0)")
var child = mk_node("child", 1.0, 0.0, 0.0, 0xFF00FF00)
var parent = mk_node("parent", 0.0, 0.0, 0.0, 0xFFCC3020)
parent.children = [child]
val scene = mk_scene([parent])

step("Then the flattened world positions are parent-first, child composed")
val positions = node_world_positions(scene)
expect(positions.len()).to_equal(2)
expect(positions[0].name).to_equal("parent")
expect(positions[0].pos.x).to_equal(0.0)
expect(positions[1].name).to_equal("child")
expect(positions[1].pos.x).to_equal(1.0)
expect(positions[1].pos.y).to_equal(0.0)
expect(positions[1].pos.z).to_equal(0.0)

step("Then a coarse raster smoke shows the child's color in the frame")
val pixels = render_scene(scene, 64, 48)
val ppm = ppm_text(pixels, 64, 48)
expect(ppm).to_contain("0 255 0")
```

</details>

#### composes offsets across two levels of nesting

- composes offsets across two levels of nesting
- Build grandparent -> parent (+1,0,0) -> child (+1,0,0)
- Then each level's world x is the running sum of relative offsets
   - Expected: positions.len() equals `3`
   - Expected: positions[0].name equals `grandparent`
   - Expected: positions[0].pos.x equals `1.0`
   - Expected: positions[1].name equals `parent`
   - Expected: positions[1].pos.x equals `2.0`
   - Expected: positions[2].name equals `child`
   - Expected: positions[2].pos.x equals `3.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("composes offsets across two levels of nesting")
step("Build grandparent -> parent (+1,0,0) -> child (+1,0,0)")
var child = mk_node("child", 1.0, 0.0, 0.0, 0xFF0000FF)
var parent = mk_node("parent", 1.0, 0.0, 0.0, 0xFF00FF00)
parent.children = [child]
var grandparent = mk_node("grandparent", 1.0, 0.0, 0.0, 0xFFCC3020)
grandparent.children = [parent]
val scene = mk_scene([grandparent])

step("Then each level's world x is the running sum of relative offsets")
val positions = node_world_positions(scene)
expect(positions.len()).to_equal(3)
expect(positions[0].name).to_equal("grandparent")
expect(positions[0].pos.x).to_equal(1.0)
expect(positions[1].name).to_equal("parent")
expect(positions[1].pos.x).to_equal(2.0)
expect(positions[2].name).to_equal("child")
expect(positions[2].pos.x).to_equal(3.0)
```

</details>

#### moves the drawn corners of a child with its parents

- Put a box at (1, 0, 0) under one at (2, 0, 0) under one at (4, 0, 0)
   - Expected: scene.embed("top", mk_node("mid", 2.0, 0.0, 0.0, 0xFF00FF00)) is true
   - Expected: scene.embed("mid", mk_node("leaf", 1.0, 0.0, 0.0, 0xFF0000FF)) is true
- The leaf is drawn from 7 - 0.75 to 7 + 0.75
   - Expected: parts.len() equals `3`
   - Expected: parts[2].name equals `top/mid/leaf`
   - Expected: drawn.low.x equals `6.25`
   - Expected: drawn.high.x equals `7.75`
- The top box stays where it was
   - Expected: bounds_of(parts.slice(0, 1)).unwrap().low.x equals `3.25`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("Put a box at (1, 0, 0) under one at (2, 0, 0) under one at (4, 0, 0)")
var scene = mk_scene([mk_node("top", 4.0, 0.0, 0.0, 0xFFCC3020)])
expect(scene.embed("top", mk_node("mid", 2.0, 0.0, 0.0, 0xFF00FF00))).to_equal(true)
expect(scene.embed("mid", mk_node("leaf", 1.0, 0.0, 0.0, 0xFF0000FF))).to_equal(true)
step("The leaf is drawn from 7 - 0.75 to 7 + 0.75")
val parts = scene_parts(scene)
expect(parts.len()).to_equal(3)
expect(parts[2].name).to_equal("top/mid/leaf")
val drawn = bounds_of(parts.slice(2, 3)).unwrap()
expect(drawn.low.x).to_equal(6.25)
expect(drawn.high.x).to_equal(7.75)
step("The top box stays where it was")
expect(bounds_of(parts.slice(0, 1)).unwrap().low.x).to_equal(3.25)
```

</details>

#### leaves a flat scene's world positions identical to its local centers

- leaves a flat scene's world positions identical to its local centers
- Build two top-level nodes with no children
- Then world positions equal each node's own (unmodified) center
   - Expected: positions.len() equals `2`
   - Expected: positions[0].pos.x equals `1.0`
   - Expected: positions[0].pos.y equals `2.0`
   - Expected: positions[0].pos.z equals `3.0`
   - Expected: positions[1].pos.x equals `-1.0`
   - Expected: positions[1].pos.y equals `-2.0`
   - Expected: positions[1].pos.z equals `-3.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("leaves a flat scene's world positions identical to its local centers")
step("Build two top-level nodes with no children")
val a = mk_node("a", 1.0, 2.0, 3.0, 0xFFAABBCC)
val b = mk_node("b", -1.0, -2.0, -3.0, 0xFF112233)
val scene = mk_scene([a, b])

step("Then world positions equal each node's own (unmodified) center")
val positions = node_world_positions(scene)
expect(positions.len()).to_equal(2)
expect(positions[0].pos.x).to_equal(1.0)
expect(positions[0].pos.y).to_equal(2.0)
expect(positions[0].pos.z).to_equal(3.0)
expect(positions[1].pos.x).to_equal(-1.0)
expect(positions[1].pos.y).to_equal(-2.0)
expect(positions[1].pos.z).to_equal(-3.0)
```

</details>

### model3d nested nodes: flat-scene render regression

#### renders a flat two-node scene to the same pixel oracle as before nesting existed

- renders a flat two-node scene to the same pixel oracle as before nesting existed
- Build the same two-node fixture the CLI spec renders (cube + floor)
- Render at 96x72, matching model3d_cli_spec.spl's dimensions
   - Expected: lines[0] equals `P3`
   - Expected: lines[1] equals `96 72`
- Then the center pixel is exactly the cube color, corners are background
   - Expected: ppm_pixel_line(lines, 96, 48, 36) equals `204 48 32`
   - Expected: ppm_pixel_line(lines, 96, 0, 0) equals `32 48 64`
   - Expected: ppm_pixel_line(lines, 96, 95, 0) equals `32 48 64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("renders a flat two-node scene to the same pixel oracle as before nesting existed")
step("Build the same two-node fixture the CLI spec renders (cube + floor)")
val cube = box_node("cube", Vec3(x: 0.0, y: 0.0, z: 0.0), Vec3(x: 2.0, y: 2.0, z: 2.0), 0xFFCC3020)
val floor = box_node("floor", Vec3(x: 0.0, y: -2.5, z: 0.0), Vec3(x: 8.0, y: 0.5, z: 8.0), 0xFF3060A0)
val scene = Scene3(name: "probe", background: 0xFF203040, eye: Vec3(x: 0.0, y: 0.0, z: 6.0), target: Vec3(x: 0.0, y: 0.0, z: 0.0), fov_deg: 60.0, unit: "", nodes: [cube, floor])

step("Render at 96x72, matching model3d_cli_spec.spl's dimensions")
val pixels = render_scene(scene, 96, 72)
val ppm = ppm_text(pixels, 96, 72)
val lines = ppm.split("\n")
expect(lines[0]).to_equal("P3")
expect(lines[1]).to_equal("96 72")

step("Then the center pixel is exactly the cube color, corners are background")
expect(ppm_pixel_line(lines, 96, 48, 36)).to_equal("204 48 32")
expect(ppm_pixel_line(lines, 96, 0, 0)).to_equal("32 48 64")
expect(ppm_pixel_line(lines, 96, 95, 0)).to_equal("32 48 64")
```

</details>

#### does not draw anything extra for a node with an empty children list

- does not draw anything extra for a node with an empty children list
- Render a lone node whose children field is the default empty list
- Then no child color (e.g. pure green) ever appears in the frame


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("does not draw anything extra for a node with an empty children list")
step("Render a lone node whose children field is the default empty list")
val lone = mk_node("lone", 0.0, 0.0, 0.0, 0xFFCC3020)
val scene = mk_scene([lone])
val pixels = render_scene(scene, 64, 48)
val ppm = ppm_text(pixels, 64, 48)

step("Then no child color (e.g. pure green) ever appears in the frame")
assert_false(ppm.contains("0 255 0"))
```

</details>

### model3d nested nodes: Scene3.embed

#### appends a child under a top-level node found by name

- appends a child under a top-level node found by name
- Embed a new child under the top-level 'parent' node
- Then embed reports success and the child is attached
   - Expected: ok is true
   - Expected: scene.nodes[0].children.len() equals `1`
   - Expected: scene.nodes[0].children[0].name equals `child`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("appends a child under a top-level node found by name")
step("Embed a new child under the top-level 'parent' node")
val parent = mk_node("parent", 0.0, 0.0, 0.0, 0xFFCC3020)
var scene = mk_scene([parent])
val child = mk_node("child", 1.0, 0.0, 0.0, 0xFF00FF00)
val ok = scene.embed("parent", child)

step("Then embed reports success and the child is attached")
expect(ok).to_equal(true)
expect(scene.nodes[0].children.len()).to_equal(1)
expect(scene.nodes[0].children[0].name).to_equal("child")
```

</details>

#### hides a child with its parent

- Embed a wheel in a chassis, next to a road
   - Expected: scene.embed("chassis", mk_node("wheel", 1.0, 0.0, 0.0, 0xFF00FF00)) is true
- The wheel belongs to the chassis and not to the road
   - Expected: parts[1].name equals `chassis/wheel`
   - Expected: part_matches(parts[1].name, "chassis") is true
   - Expected: part_matches(parts[1].name, "road") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("Embed a wheel in a chassis, next to a road")
var scene = mk_scene([mk_node("chassis", 0.0, 0.0, 0.0, 0xFFCC3020), mk_node("road", 0.0, -2.0, 0.0, 0xFF3060A0)])
expect(scene.embed("chassis", mk_node("wheel", 1.0, 0.0, 0.0, 0xFF00FF00))).to_equal(true)
step("The wheel belongs to the chassis and not to the road")
val parts = scene_parts(scene)
expect(parts[1].name).to_equal("chassis/wheel")
expect(part_matches(parts[1].name, "chassis")).to_equal(true)
expect(part_matches(parts[1].name, "road")).to_equal(false)
```

</details>

#### leaves another scene with the same nodes as it was

- Build two scenes from one node and embed in the first
   - Expected: first.embed("a", mk_node("b", 1.0, 0.0, 0.0, 0xFF00FF00)) is true
   - Expected: scene_parts(first).len() equals `2`
   - Expected: scene_parts(second).len() equals `1`
- A node embedded in itself is there twice, not without end
   - Expected: second.embed("a", shared) is true
   - Expected: scene_parts(second).len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("Build two scenes from one node and embed in the first")
val shared = mk_node("a", 0.0, 0.0, 0.0, 0xFFCC3020)
var first = mk_scene([shared])
var second = mk_scene([shared])
expect(first.embed("a", mk_node("b", 1.0, 0.0, 0.0, 0xFF00FF00))).to_equal(true)
expect(scene_parts(first).len()).to_equal(2)
expect(scene_parts(second).len()).to_equal(1)
step("A node embedded in itself is there twice, not without end")
expect(second.embed("a", shared)).to_equal(true)
expect(scene_parts(second).len()).to_equal(2)
```

</details>

#### refuses a child that would be too deep to be drawn

- Embed each node in the one before it: eight levels fit
   - Expected: scene.embed("n{i}", mk_node("n{i + 1}", 0.1, 0.0, 0.0, 0xFF00FF00)) is true
   - Expected: scene_parts(scene).len() equals `9`
- The ninth does not
   - Expected: scene.embed("n8", mk_node("n9", 0.1, 0.0, 0.0, 0xFF00FF00)) is false
   - Expected: scene_parts(scene).len() equals `9`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("Embed each node in the one before it: eight levels fit")
var scene = mk_scene([mk_node("n0", 0.0, 0.0, 0.0, 0xFFCC3020)])
for i in 0..8:
    expect(scene.embed("n{i}", mk_node("n{i + 1}", 0.1, 0.0, 0.0, 0xFF00FF00))).to_equal(true)
expect(scene_parts(scene).len()).to_equal(9)
step("The ninth does not")
expect(scene.embed("n8", mk_node("n9", 0.1, 0.0, 0.0, 0xFF00FF00))).to_equal(false)
expect(scene_parts(scene).len()).to_equal(9)
```

</details>

#### finds a nested (non-top-level) parent by name, searching the whole tree

- finds a nested (non-top-level) parent by name, searching the whole tree
- Embed under a grandchild two levels deep
   - Expected: ok1 is true
- Then the leaf lands under 'mid', which is under 'top'
   - Expected: ok2 is true
   - Expected: scene.nodes[0].name equals `top`
   - Expected: scene.nodes[0].children[0].name equals `mid`
   - Expected: scene.nodes[0].children[0].children[0].name equals `leaf`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("finds a nested (non-top-level) parent by name, searching the whole tree")
step("Embed under a grandchild two levels deep")
var mid = mk_node("mid", 1.0, 0.0, 0.0, 0xFF00FF00)
val top = mk_node("top", 0.0, 0.0, 0.0, 0xFFCC3020)
var scene = mk_scene([top])
val ok1 = scene.embed("top", mid)
expect(ok1).to_equal(true)

val leaf = mk_node("leaf", 1.0, 0.0, 0.0, 0xFF0000FF)
val ok2 = scene.embed("mid", leaf)

step("Then the leaf lands under 'mid', which is under 'top'")
expect(ok2).to_equal(true)
expect(scene.nodes[0].name).to_equal("top")
expect(scene.nodes[0].children[0].name).to_equal("mid")
expect(scene.nodes[0].children[0].children[0].name).to_equal("leaf")
```

</details>

#### returns false and leaves the scene unchanged when the parent name is not found

- returns false and leaves the scene unchanged when the parent name is not found
- Attempt to embed under a name that does not exist in the scene
- Then embed reports failure and no node gained children
   - Expected: ok is false
   - Expected: scene.nodes[0].children.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-INTEGRATION
step("returns false and leaves the scene unchanged when the parent name is not found")
step("Attempt to embed under a name that does not exist in the scene")
val parent = mk_node("parent", 0.0, 0.0, 0.0, 0xFFCC3020)
var scene = mk_scene([parent])
val child = mk_node("child", 1.0, 0.0, 0.0, 0xFF00FF00)
val ok = scene.embed("no_such_node", child)

step("Then embed reports failure and no node gained children")
expect(ok).to_equal(false)
expect(scene.nodes[0].children.len()).to_equal(0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
