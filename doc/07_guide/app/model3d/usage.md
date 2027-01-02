# The 3D tool: `simple model3d`

Shows a scene file (SDN) made of boxes and triangle meshes. The header of
`src/app/model3d/main.spl` has the file format.

```bash
simple model3d inspect part.scene.sdn                       # nodes, counts, bounds, unit
simple model3d render part.scene.sdn --view iso --out a.ppm # a picture that fits the scene
simple model3d render part.scene.sdn --view front --section z=0 --out cut.ppm
simple model3d pick part.scene.sdn --view top --at 128,96   # which node is under a pixel
SIMPLE_GUI=1 simple model3d view part.scene.sdn --width 800 --height 600
```

Without a camera option, `render` and `pick` use the camera of the file.
`view` always starts with a camera that fits the scene.

| Option | Meaning |
|---|---|
| `--view NAME` | `iso`, `front`, `back`, `right-side`, `left-side`, `top`, `bottom` |
| `--yaw`, `--pitch`, `--zoom` | turn and zoom around the middle of what is shown |
| `--section x=N` | remove what lies above `x = N`; `-x=N` removes what lies below; may be repeated |
| `--only NODE`, `--hide NODE` | `lever` means `lever` and every `lever/...` and `lever....` node |
| `--shade on\|off` | light by direction of the face; on when the scene holds a mesh |

## Window

Drag turns, the wheel zooms, a click selects the node and prints its name and
the point on it. The keys: `1`-`7` standard views, arrows turn, `+` `-` zoom,
`F` fit, `S` shading, `X` `Y` `Z` section through the middle, `[` `]` move it,
`C` no section, `W` widen the selection from a face to its feature and part,
`H` hide it, `I` show only it, `A` show all, `Esc` close.

The window needs the provider library (`scripts/build/build_spl_winit.shs`,
or `SIMPLE_SPL_WINIT_PATH`), and `SIMPLE_GUI=1` on macOS. The same steps run
without a window:

```bash
simple model3d view part.scene.sdn --do "iso left cut-x pick:128,96 wider hide" --out a.ppm
```

## Limits

- A cut is open: it shows the inner faces and has no fill.
- `pick` finds triangles, so a point on a curved face lies on its mesh.
- 200,000 points a mesh, 500,000 triangles a scene, pictures up to 1024 x 1024.
- The picture is drawn on the CPU again after every change.

Parts of the engineering application come here with
`partdown build <file> --out part.scene.sdn` (repository `ormastes/simple-engineering`,
`docs/partdown.md`).

## Stopping the tool

`render`, `view --out` and `gen` write the new file beside the old one and swap them at the
end. Stopped halfway, they leave the previous file whole, and at most a leftover named
`<file>.tmp.<process>.<number>` that can be deleted. Pipes, devices, and files in a folder that
may not be written have no such protection. Other hard links to a swapped file keep the old
content.
