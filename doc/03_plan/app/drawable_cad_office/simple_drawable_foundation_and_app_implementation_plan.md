# Simple Drawable Foundation and the Simply application plan

28 December 2026 KST · Final implementation and refactoring plan · Includes 3D rendering, mutable objects and physics

## Decision

| Name | Repository | Role |
|---|---|---|
| **Simple Drawable Foundation** | **`ormastes/simple-drawable`** | Headless 2D/3D authoring library and reusable viewport tools. Depends on the Simple SDK. |
| **Simple Object Workbench** | **`ormastes/simple-object-workbench`** | Base application for general object editing. Open a 2D canvas or 3D scene, place and inspect objects, apply transforms, edit layers and export. Register the proposed `objects` profile in Simple IDE and offer a standalone launcher. |
| **Simple IDE** | [`ormastes/simple-ide`][ide] | Editor workbench and product host. Delivers docks, menus, commands, focus and accessibility for all profiles. Continue using `studio` for game development and use the existing proposed `media` name for the media suite. |
| **Simply** | [`ormastes/simply`][simply] | Catalog, ownership index, delivery stages and evidence links. |

**Other names for the base app.** Simple Design Workbench fits a broader creative suite. Simple Object Studio is concise, though the IDE already uses the Studio name for games. Simple Scene Workbench fits 3D scenes better than raster documents or technical diagrams. **Simple Object Workbench** fits both 2D and 3D tools and can keep the neutral `objects` profile.

Start with a real **Draw/SDD** editing session and a real **Paint** stroke. They exercise the same IDE panels with materially different models. Follow with a 3D scene edited in Object Workbench and opened in Game Studio. This sequence defines the extraction boundary before CAD, media and simulation adopt it. Gate the first 3D release on the Standard rendering tier, layered spatial strokes and atomic runtime object edits. Use §8 for the effect matrix, forest benchmark and physics targets.

## 1. What exists today

Source snapshot inspected on December 28. Source and a scoped probe are recorded separately from an installed workflow. Repository existence, generated figures and a catalog row carry their own evidence. This audit did not run the donor applications. Product statuses below reflect the inspected entry points and sources.

| Area | Source-level evidence | First missing workflow evidence |
|---|---|---|
| Diagram CLI | `simple diagram` generates Mermaid sequence, class and architecture output from execution profile data. `simple md-diagram-update` renders SDN diagrams in Markdown. Both are tooling donors. [Diagram CLI][diagram-cli] · [Markdown updater][md-diagram] | Interactive node placement, connectors, undo, save/reopen and export. |
| Draw/SDD and vector drawing | The IDE extension declares Draw commands and hands off to `sdn_graph` for parsing, canonical SDN and HTML. The IDE has a source sanity probe. A separate SDK vector model emits SVG for basic shapes using integer coordinates. [Draw extension][draw-ext] · [IDE probe][ide-draw] · [Vector shapes][vector] | One installed visual editor using a single retained document with source and canvas edits. |
| Paint and Photoshop-class editing | The SDK has a layered `DrawingDocument`, brush types, rasterizer, compositor and image codecs. The inspected `DrawingToolApp` still calls `DrawingDocument.new` while the document exposes `create`. Its stroke methods set flags without writing pixels. [Document][raster-doc] · [Tool][raster-tool] | Actual brush-to-pixel output, tiled undo, masks, non-destructive adjustments, reopen and independent transparent-PNG verification. |
| Simple Media Editor | The separate repository has workspace contracts, specs, plans and fixtures. Its main entry prints the workspace count. Simply tracks component evidence for raster/vector/animation/video/audio and grades the integrated suite separately. [Entry point][media-main] · [Media plan][media-plan] · [Simply delivery][delivery] | Installed creative workspace attached to the live IDE host and end-to-end authoring in the standalone app. |
| Simple Office Slides and Designer | Slides has shape/SVG and build-animation code and a separate slide model. Designer contributes a `ui` document kind and Markdown note/preview commands. [Slides Shapes][slides-shape] · [Designer extension][designer-ext] · [IDE README][ide-read] | Shared drawing tools inside a real slide and a separately verified visual UI editor. Office launch and document formats each need their own receipts. |
| 3D and game assets | The SDK has a `model3d` inspect/render/generate CLI, a PNG/SDN spritesheet packer, reversible mesh edits and scene authoring with stable IDs, gizmo undo and isolated Play Here. [3D CLI][model-cli] · [Atlas CLI][atlas] · [Mesh editing][mesh-edit] · [Scene authoring][scene-author] | An installed mesh editor, visual sprite/map tools and qualified asset handoff with source provenance. |
| Game Studio and original games | The Studio profile and extension exist. It routes scene open/save, Play Here and export commands. The SDK has eight release templates and Simple game runtimes. The separate `simple_game` repo identifies itself as the Unity 6 project **Elemental Siege**. [IDE profiles][ide-profile] · [Studio extension][studio] · [Game CLI][game-cli] · [Elemental Siege][unity] | Prove real viewport commands, editable prefabs and packaged play/export for each native Simple title. Keep the Unity project status separately. |
| CAD, engineering and physical simulation | `simple-engineering` contains README and LICENSE at the audited revision. Simply lists CAD, industrial, solver and geospatial scopes and planned engineering suites. It records source/test evidence for some game physics and RTL donor lanes. [Engineering repo][engineering] · [Engineering plan][engineering-plan] · [Test map][tests] | Installed constrained CAD, a validated independent load case, a rule-checked board and a deterministic factory-cell replay. |
| UI and presentation substrate | Current SDK includes pointer normalization/capture, spatial hit tests, render-scene adapters, the extension host, command palette and document services. IDE declares a native window host and named profiles. [Interaction SDK][interaction] · [Render SDK][render-scene] · [IDE host][ide-host] | Mount and qualify drawing views in each chosen host. Verify input, scale, context-menu behavior, cancellation, fallback and disposal through normal entry points. |

The Simply registry's `I26` graphics scope is marked `source_present`. `I27`, `I32` and `I34` are `unproven` in its current generated snapshot. In the separate delivery table, `cad-bim` is E0/unassessed, while the narrower `CAD-BASE` package is E1/planned. `SIM-GAME` is E2/in progress and `EDA-CHIP` is E3/evidence pending, with engineering documentation limiting the latter receipt to an RTL donor lane. Use the scope and the named test together when reporting progress. [Capability registry][registry] · [Delivery table][delivery] · [Engineering audit][engineering-plan]

## 2. What to share and where to put it

```mermaid
flowchart TD
    App["App repositories"] --> IDE["Simple IDE workbench"]
    App --> Drawable["Simple Drawable"]
    App --> Domain["Domain providers"]
    Drawable --> SDK["Simple SDK"]
    IDE --> SDK
    Domain --> SDK
```

An app composes an IDE shell and a Drawable session through typed contributions. A small packaged launcher can bind the requested profile and share that composition. Headless use constructs the same application model and commands with a CPU or null viewport and can skip IDE entirely. IDE core and SDK remain below that composition, so a plain code editor build takes no hard dependency on Drawable. Simply records packages and evidence, so it has no runtime edge in the diagram.

| Owner | Canonical responsibilities |
|---|---|
| `simple` | Units, math, IDs, pixel and color primitives, platform input/capture, Engine2D/3D, GPU/device/GUI, low-level render lists, codecs, asset primitives and runtime game APIs. The SDK owns the existing shared IDE extension kernel and the planned port contracts. Preserve existing imports and compatibility callers. |
| `simple-ide` | Product workbench composition, extension/profile activation, command palette, menu/shortcut routing, focus, dock and panel hosts, layout, document/provider discovery, semantic accessibility and lifecycle. Generic widgets and event transport continue through the existing SDK and adaptive UI owners. |
| `simple-drawable` | Authoring object identity, selections, edit operations, layer/tree queries, viewport control, draw/pick adapters, transform tools, palettes and presets, derived-asset graph and native project envelope. Optional format and backend modules use SDK algorithms and can be linked or activated independently. |
| Application and provider repositories | Own the editable domain model, typed edit rules, document codecs, defaults, installs and acceptance tests. Engineering owns exact geometry and numerical validation. Media owns layer effects and frame/audio semantics. Games own runtime graphs and gameplay. Office owns deck/page semantics. |
| `simply` | Catalog app, parent suite, package, source, phase, build state and exact qualifying receipts. Use the existing delivery and evidence schema. |

Use the SDK's proposed `DocumentPortV1`, `ScenePortV1`, `GeometryPortV1`, `SimulationPortV1`, `VolumePortV1`, `JobPortV1` and `MediaPortV1` as alignment points. Start by binding to the current source interfaces. Add a missing SDK contract in the SDK when a second caller or its ABI boundary requires it. Put domain adapters in their owning package. Keep `std.game`, SDK CLI aliases, and existing Office/SDD import paths callable during extraction. [Shared infrastructure plan][shared-ports] · [IDE ownership][ide-ownership]

### Model and edit contracts

| Concern | Foundation contract | Domain-specific authority |
|---|---|---|
| Identity | Stable document IDs, document-local authored object IDs and typed asset references persisted across save/reopen. Instances retain a source reference and instance ID. Runtime slots pair an index with a generation. Multi-selection works on IDs and can resolve or clear stale sub-element references. | CAD part/occurrence/topology IDs, EDA net and simulation mesh identities, Office slide IDs and game runtime handles remain defined by their owners. |
| Object types | Typed payloads for vector paths, raster layers, meshes, cameras, lights, groups, linked or instanced assets, guides and annotated proxies. Layer ordering, scene parenting, asset dependencies and connector relationships have distinct semantics. A domain object can supply a small draw/pick projection and a typed inspector. | B-rep and feature history, constraints, netlists, material/shader implementations, document effects and solver fields stay typed in their domains. |
| Coordinate frames | Define CSS/logical pixels, document units and physical pixels explicitly. In 3D record units, handedness, up axis and local-to-world transforms. Each viewport stores its camera, scale and selection presentation independently. A 2D canvas linked to a 3D plane preserves its source and its placement transform. | CAD tolerances and datum frames, GIS coordinate reference systems, image orientation and engineering quantities are provider metadata. Render buffers can use camera-relative floats while authoritative geometry keeps required precision. |
| Edit/undo | Invoke a stable command with a document, expected revision and typed arguments. Validate capabilities and domain constraints, apply atomically, produce inverse or bounded patches, and publish a change set. Group a drag or stroke into a single history entry. Restore exact prior values for numeric edits. Adapt current command history and scene undo owners first. | The domain validates the edit and owns the commit. IDE provides invocation, labels and dirty-state presentation. The current text transaction service edits byte offsets, so object commands implement a separate provider-compatible edit policy. |
| Preview | Stamp scratch previews with the source revision, viewport generation and tool/session ID. Commit, cancel, stale revision, lost capture or close has one outcome. Engine/solver/export tasks operate on immutable revisions. | Play Here uses an isolated game instance. CAD recompute and simulation use versioned input/output with result provenance. |
| Rendering and picking | Materialize a renderer-neutral projection with IDs and conservative bounds. Use an incremental 2D index and a 3D BVH when workloads justify them. Query exact path/ray hits for eligible candidates and resolve ties deterministically. Publish bounded render updates, invalidate dirty regions/tiles and reuse caches. | Current SDK software/GPU engines paint. Each product supplies style, filter and semantic pick policy. A CAD face reference resolves against the exact owner or reports ambiguous ancestry. |
| Color, assets and time | Tag color profile and alpha convention at boundaries. Use premultiplied linear composition where the pipeline defines it. Version asset references and cache keys. Animation exposes typed key values and exact rational frame/time-base conversions. | Photo owns RAW development and ICC behavior. Media owns edit/transport clocks and effect graphs. Game uses fixed ticks. Solvers record their timestep, integrator and units. |
| Storage | Versioned SDN manifest and typed documents with separately addressed binary chunks. Preserve supported extensions or expose unknown sections read-only. Save to a temporary revision and atomically publish after validation. Keep recovery journals bounded and use tested migration steps and unsupported-feature reports. | Native package layout and migrations can be shared. Each domain owns its type tags, upgrade invariants and interchange fidelity. |

For an app author the normal path is **open → query visible handles → preview command → commit revision → publish a change set → save or export**. Reuse typed `Result` values, checked IDs and owner scopes in robust Simple. A failed or canceled operation returns typed diagnostics with the previous committed revision intact. Direct local calls, static providers and bounded buffers are the default. Use a versioned SFFI adapter when a codec, GPU backend or geometry provider requires native code. Test static, dynamic and CPU-only variants against the same command and output contracts.

### Interchange and projection

| Source and destination | First supported handoff | Preservation rule |
|---|---|---|
| SDD/SDN ↔ diagram; vector → SVG; canvas → PNG | Stable node IDs, edges and visual styles. Export a small declared SVG subset. Raster export checks pixels independently. | SDD graph meaning and layout are editable. SVG export names unsupported filters/fonts. Raster export is a derivative. |
| Paint/Photo → Media or Game | Tagged PNG texture or asset ID, dimensions, alpha, working profile and source revision. | Layered source and RAW parameters remain reopenable. A texture rebuild follows explicit revision changes. |
| Modeler → Game Studio and Media | GLB/glTF for the declared static/animation subset, plus current OBJ import/export and native scene adapters. Map units/axes, instance/material handles and IDs. | Export report lists dropped editing history or extensions. Game compiles an authored revision into runtime data. |
| CAD → viewport and CAE | Exact STEP/body exchange via the engineering provider, separately tessellated mesh and analysis mesh with unit and revision metadata. | Exact geometry remains in CAD. A mesh has a named tessellation tolerance and source mapping. Solver result links its case, mesh and source revision. |
| Simulation/GIS/volume → presentation | Tiled point/mesh/volume/scalar snapshots with time, frame, units and provenance. | The viewer measures the published dataset. Later imports preserve original evidence and report resampling or simplified projection. |
| Media → Office/Draw and Office → export | Shared shapes, colors, SVG/PNG and revisioned embedded assets. | Office retains ODF/OOXML field/style semantics and report fidelity. Editing another app's asset uses an explicit link or copy action. |

Qt Graphics View demonstrates multiple interactive views over one indexed scene. Blender's workspaces show how a product can keep one project and offer task-specific layouts. Godot's resource and scene files support a practical data/instance boundary. OpenUSD is a later candidate for layered scene interchange and Khronos glTF fits delivery of declared 3D assets. Use the existing SDN paths first and qualify the supported interchange subsets with fixtures. [Qt Graphics View][qt] · [Blender Workspaces][blender] · [Godot Resources][godot] · [OpenUSD introduction][usd] · [Khronos glTF][gltf]

## 3. Shared components and user interface

Use IDE's docking and panels and the adaptive UI host for native, Simple Web and SimpleOS presentation. The same semantic commands drive keyboard-only and headless operation. Mobile uses tool drawers, an inspector sheet and a compact object tree. TUI offers the tree, properties, numeric transforms, jobs and export with textual feedback. Full-color paint and interactive 3D require a graphical host. [Adaptive UI plan][adaptive] · [IDE source][ide-host]

| Component | IDE or SDK contribution | Drawable or product contribution |
|---|---|---|
| **Command palette** | Search by title/ID, context availability, shortcut, history, disabled reason, command registry, keyboard focus. | Bind current document/view scope. Register commands such as Select, Move, Align, Set Layer Opacity and Export. A command rechecks its capability at execution. |
| **Tool palette** | Toolbar/dock widget, tools tab order, menu arbitration, icon/theme tokens and semantic labels. | Tool descriptors and tool options, groups, per-profile defaults, shortcuts, brush and stamp presets, CAD sketch tools and object tools. App supplies tool behavior. |
| **Color/material palette** | Color swatch UI, list/grid, picker, accessible roles and keyboard navigation. | Versioned color swatches, gradients, recent/pinned sets, color transfer, material slots and simple previews. Raster brushes and PBR materials use their own preset schemas. |
| **Asset palette and library browser** | Search box, tree/list, tabs, drag/drop, virtual list, thumbnails and progress state. | SVG symbols/stencils, brush stamps, sprites, meshes, parts, prefabs, textures, material swatches. Lazy previews, aliases, revisioned favorites and relink commands. Supplier assets and part metadata stay with the product. |
| **Canvas and viewport** | Surface size/lifetime, focus, capture, DPI, accessibility and WM/host present path. | Pan/zoom/fit, 2D/3D camera, rulers, guides, grid, snap, overlays, hit testing, box/lasso selection, translate/rotate/scale gizmos and numeric transforms. CAD adds constraints/dimensions. |
| **Layers, Outliner, Inspector** | Virtualized tree, property editor, context menus, search, multi-panel layout and keyboard navigation. | Page/layer/entity hierarchy, visibility/lock, isolate/filter, mixed-value edits, transforms, type-specific property schema, selection synchronization and reparent validation. |
| **Graph and timeline editors** | Focus, docking and reusable virtualized rows, range controls and keyboard commands. | Connector anchors, hit handles, routing, zoom and graph adapter. Keyframes, curve UI, markers and playhead controls. EDA connectivity, VFX evaluation, game state, NLE and solver plots own their rules. |
| **History, compare, export/jobs** | Undo/redo action route, notifications, progress/cancel dialogs, before/after surface and semantic state. | Typed change sets, render thumbnails, projection overlays, history presets and export requests. App owns file capabilities, defaults and result reports. |

Pointer events preserve press/release/cancel, captured drags and stroke sample order. Hover and ordinary preview motion may coalesce, with pointer capture and modal priority applied first. Apply the existing popup-hover delay and pretask design as its IDE hooks land. Optional preparation can request one low-priority, bounded task with a cancellation owner after a likely tool action. It must never start a renderer, solver or plug-in on the input path. GPU batches may accelerate large pick, transform or paint workloads after a measured crossover point. The CPU path stays available and small interactions use synchronous local hit tests. [Input implementation][interaction] · [Application startup and pretask plan][pretask]

## 4. Application implementation and repository ownership

Each independently installed application below has one owning repository. Existing suites can remain umbrella products and compose the same modules as standalone launches. The separate repo names are proposed. Create the first extraction repositories when their first usable slice and shared contracts can land together. Existing repo and work-package names identify current ownership or donors. The sequence below uses **F0–F5** for the new foundation milestones. Simply's **P0–P4** and **E0–E5** retain their existing meanings.

### General design, Office and media

| App and intended repo | Current source or plan | First shippable workflow |
|---|---|---|
| **Simple Object Workbench** · `simple-object-workbench` | New base app proposal. Uses existing vector, viewport and scene-authoring donors. | F2. Open 2D/3D sample; create, group, move and inspect objects; undo/redo, reopen, export PNG and a small GLB, and exercise the same edit in headless tests. |
| **Simple Diagram** · `simple-diagram` | Draw/SDD parser, HTML and canonical SDN, plus vector and Mermaid tooling. | F1. Place and relabel nodes, connect endpoints, lay out a small graph, undo, reopen editable SDD and export SVG. Preserve edge IDs, labels and unknown metadata in a fixture. |
| **Simple Draw** · `simple-draw` | SDK vector shapes and SVG source. Media Canvas and Office Draw plans. | F2. Add rectangle, ellipse, text and Bézier path; edit fill/stroke and anchors, align/group, save/reopen native data and export standard SVG/PNG. |
| **Simple Paint** · `simple-paint` | Raster layers and codec/brush donors. Brush application gap; Simply image-editor E2 component scope. | F1. Paint transparent layer with pen/mouse, erase, mask and change opacity, undo/redo, save/reopen and verify exported transparent PNG with an independent decoder. |
| **Simple Photo** · `simple-photo` | Photo adjustment/image code and planned Develop workspace. | F3. Open PNG/JPEG and one tested RAW family, crop and apply reversible exposure/white balance with a mask, reopen, compare and export with verified color profile. |
| **Simple 3D Modeler** · `simple-modeler` | Model CLI and mesh authoring code; Simply animation-3d E2 component scope. | F2. Add mesh primitives, select vertex/edge/face, transform/extrude a face, assign a basic material, undo, reopen and round-trip OBJ plus a declared GLB subset. |
| **Simple Animate** · `simple-animate` | Media Animate plan and SDK animation, key, skeleton and sprite donors. | F3. Animate a 2D held cel and a 3D object transform over 24 frames, inspect curves, scrub/reopen and export a PNG sequence with exact frame IDs. |
| **Simple Composite** · `simple-composite` | Media Composite workspace plan and existing compositor. | F3. Blend a plate, mask and overlay through a typed acyclic graph, inspect the result at a frame, reopen and independently compare alpha/color against a fixture. |
| **Simple Video Editor** · `simple-video-editor` | Media Edit/Color/Deliver plans and SDK media timeline and codecs. Simply video editor E2 component scope. | F3. Import supported media, trim and assemble two clips plus WAV, save/reopen, color-correct one shot and export a short artifact with checked frame count and A/V sync. Color and Deliver begin as modes. |
| **Simple Audio Editor** · `simple-audio-editor` | Sound CLI/SDK waveform, DSP, WAV code and Media Audio plan. | F3. Import WAV, edit a selection with trim/fade, undo, reopen and export a verified sample-accurate WAV. Share waveform interaction with video. |
| **Simple Music Studio** · `simple-music-studio` | Simply `MUSIC-DAW` E2; Media audio/MIDI/automation, mixer and timing donors. | F3. Edit an original MIDI clip, route it through one instrument, automate gain, save/reopen the project and export a timed render. |
| **Simple Media Editor** · existing `simple-media-editor` | Nine workspace scaffold and Beacon plan; creative-suite E1. | F3. Compose Canvas, 3D, Animate, Composite, Edit, Audio, Color, Deliver and Library with a single project and revisioned assets. Qualify the 12-second Beacon workflow using the installed suite. |
| **Simple Slides** · proposed `simple-slides` at Office split | Existing product source and package are in `simple-ide` under Simple Office. | F2. Insert and edit a vector diagram plus an image, retain annotation/style and undo, reopen the deck and verify the claimed ODF/PPTX/PDF export behavior independently. Keep the Office bundle launcher. |
| **Simple Publisher** · proposed `simple-publisher` at Office split | Office Publisher source for layout, templates, columns, wrap and WordArt. | F3. Lay out one two-column page with a graphic and wrapped text, edit dimensions, reopen and compare its PDF with a checked reference. |
| **Simple UI Designer** · `simple-ui-designer` | Existing `designer` extension is a Markdown note/preview donor. Visual authoring is a new workflow. | F3. Arrange accessible widgets using IDE layout primitives, edit one adaptive constraint and theme role, save/reopen `.ui` source and preview desktop/mobile without discarding source semantics. |
| **Simple PDF Annotator** · `simple-pdf-annotator` | IDE PDF viewer scaffold and document/PDF plans. | F3. Open an independently generated PDF, add markup using page-space anchors, reopen annotations and export an independently readable annotated PDF. |
| **Screen capture/stream composition** · proposed `simple-stream-studio` | Simply `stream-recorder` E1, adjacent to the media suite. | F5. Compose a permitted capture source and overlay, verify an offline recording, then qualify the optional streaming route separately. Connect source settings to the media owner. |

The media repository remains the integrated suite. Individual Paint, Photo, Draw, Modeler, animation, video and audio frontends get their own project workflow and source ownership. Library, Color and Deliver start as documented workspaces with dedicated feature tests. Standalone packaging for Publisher, Slides and the PDF tool follows an Office-specific cutover and keeps the existing Office entry points available. Calc charts, Writer figures, Office Notes and ERP reports are consumers of the same drawable widgets and assets. [Media source plan][media-plan] · [SDK work packages][universal] · [Simply catalog][projects] · [IDE Office package ownership][ide-ownership]

### Interactive and game authoring

| App and intended repo | Current source or plan | First shippable workflow |
|---|---|---|
| **Simple Game Studio** · `simple-game-studio` | `studio` activation, scene document and CLI/engine owners already exist. Simply game-engine E2 and `SIM-GAME` E2; installed product scope has its own proof. | F2. Show a real 2D and 3D viewport, place a prefab, edit transform/collider, run and stop an isolated Play Here session, save/reopen and play a packaged desktop export. SDK keeps `simple game` entry points and runtime APIs. |
| **Simple Sprite Atlas** · `simple-sprite-atlas` | Functional-looking SDK PNG/SDN packer path from the game-tools plan. | F2. Inspect, name and trim regions, pack deterministic files, show a pivot and animated preview, and use the emitted atlas through the game asset loader. Preserve CLI output and flags. |
| **Simple World Builder** · `simple-world-builder` | `model3d gen` seeded heightmap, tilemap and WFC source, planned game maps/terrain. | F3. Edit one chunked 2D map and 3D heightfield, set collision tags, preserve the seed and edits, and preview/import the result in Game Studio. |
| **XR Scene Editor** · `simple-xr-studio` | Simply A13 roadmap; audited general graphics are donor evidence. | F5. Place and scale an object at a known metric coordinate, preview on desktop, and verify one camera/controller interaction on a qualified XR host. |
| **Original Simple games** · one release repo per shipped title | SDK templates and the eight-title game plan. Existing breakout/rollball, legacy templates and Unity Elemental Siege remain accurately identified as their own artifacts. | F2–F4. First certify 2D platformer and 3D obstacle-course paths in Studio. Each later title must pass its current capability contract and an installed playable export. |

SDK release template IDs for the original titles are `terrace-sluice`, `loomwick-courtyard`, `refractory-circuit`, `gale-gantry`, `turntable-depot`, `anemometer-run`, `glasshouse-conduit` and `pollen-beacon`. Reserve `simple-game-<template-id>` for titles that ship separately. Keep shared fixtures and legacy aliases with the SDK and the game plan. Prove a first game and second dimension before broadening UI features. [Game templates][game-templates] · [Game tools plan][game-plan] · [Game qualification plan][game-library]

### Engineering, simulation and scientific authoring

| App and intended repo | Current Simply scope and owner | First shippable workflow |
|---|---|---|
| **Simple Engineering Workbench** · existing `simple-engineering` | Planned repo and engineering suite. | F4. Open an assembly, run a named reference case, inspect linked results and export a traceable package. Compose qualified domain apps as profiles. |
| **Simple CAD** · `simple-cad` | `CAD-BASE` E1. Exact geometry/constraints planned. | F4. Edit a dimensioned bracket sketch, extrude a B-rep, create a two-part assembly and drawing, reopen and verify STEP round-trip dimensions, mass and BOM. |
| **Simple CAE / Physical Simulation** · `simple-cae` | `SIM-MECH`, `SIM-THERMAL`, `SIM-FLUID`, `SIM-ACOUSTIC` E1; `SIM-WEATHER` E0. | F4 begins with mechanics. Import a versioned CAD mesh, assign units/materials/loads/BCs, solve a reference cantilever, plot displacement and match independent results. Thermal slab, channel flow, cavity acoustics and archived weather each have their own numeric limits and qualification; weather may use a separate `simple-weather-studio` launcher. |
| **Simple Manufacturing Planner** · `simple-cam` | CAM, PLM and MBSE appear under I34 and detailed plans. | F5. Derive a revisioned setup and simulated toolpath from CAD, inspect stock/clearance and a BOM diff, and export an offline review package tied to the input revision. |
| **Simple Factory Designer / Digital Twin** · `simple-factory-designer` | `FACTORY-DESIGN` E0 and `FACTORY-OPS` E1. Engineering owns layout and model. Existing `simple-erp` owns ERP orders, stock and accounting. | F4–F5. Place three stations and a buffer, set route and timings, replay seeded order and compare throughput/WIP with an independent hand-counted fixture. Record a simulated controller/inspection receipt with the ERP revision. |
| **Simple Robotics Workbench** · `simple-robotics` | I33 and physical-world/robotics plan. | F5. Configure an original tabletop articulated model with joint/limit metadata, simulate a repeatable motion in a virtual cell and report device/profile boundary and results. |
| **Simple EDA** · `simple-eda` | I34 PCB/EDA roadmap and `EDA-CHIP` E3 RTL donor evidence via existing `simple-riscv`. | F4–F5. Wire a small educational schematic, assign footprints, lay out a PCB, run schematic/board rules and export a checked manufacturing bundle. A separately tracked RTL profile opens and cross-probes a simulated netlist or waveform. |
| **Simple Civil CAD profiles** · within `simple-cad`; proposed `simple-vehicle-cad`, `simple-aircraft-cad`, `simple-marine-cad` if independently shipped | `CAD-CAR`, `CAD-AIR`, `CAD-SHIP` E0. | F5. Respectively validate an original service-access housing against clearance/mass checks, a non-flight test cabin part/structure against tolerances, and a civilian hull against an independent hydrostatic reference. Use their own evidence and release manifests if split. |
| **Simple BIM** · candidate `simple-bim` | Simply `cad-bim` E0/unassessed. This is a proposed split from the wider catalog kind. | F5. Model a room, two walls and one opening with explicit dimensions; generate a plan and verify one IFC exchange subset with an external reader. |
| **Simple GIS** · candidate `simple-gis` | Simply `gis` E0 and I36 roadmap. | F5. Open raster terrain and an editable vector overlay, preserve CRS and units, reproject one known coordinate fixture and export a validated map. |
| **Simple Medical Research Viewer** · scope in existing `simple-medical`; standalone `simple-medical-viewer` upon split | `MED-VOLUME`, `MED-SEG` and `MED-PREVIEW` E0. Research authoring/visualization is the relevant scope here. | F5. Load a synthetic volume phantom, verify voxel orientation and scale, overlay a segmentation or synthetic mesh, reopen and export a derived result with provenance. |

Solvers, EDA, semantic BIM, HIL and robotics consume shared view and asset contracts through their own adapters. A digital-twin viewport attaches to a recorded simulation or approved device profile and never drives external device state from pointer input. Ship the functioning CAD/CAE pair before splitting specialist CAD profiles. [Engineering plan][engineering-plan] · [Simply delivery][delivery] · [Simply implementation map][implementation-map]

### Module sharing by app

**Core** is the ID/revision/command/history and asset-reference layer. **2D** is vector/path/text/graph/raster interaction as applicable. **3D** is the viewport/mesh projection and gizmos. **Time** is timeline or replay presentation. **Shell** is the existing IDE palette, dock and semantic access. Formats and heavy providers are chosen per product. An app can take a subset of any column.

| Apps | Core | 2D and graphs | 3D and volumes | Time | Product-specific logic |
|---|---|---|---|---|---|
| Object Workbench | Full | Shape, path, text and canvas | Camera, mesh/object transform | Preview if a provider supplies it | Basic asset and object templates |
| Diagram, Draw, UI Designer | Full | Paths, text, anchors, graph routing, alignment | Optional embedded preview | Optional | SDN graph meaning, vector document semantics or adaptive UI constraints |
| Paint and Photo | Full | Tiles, masks, strokes, selection and color | Optional texture preview | — | Brush scheduling, RAW pipeline, filter graph and profiles |
| Slides, Publisher, PDF Annotator | Full via a provider | Page coordinates, shapes, overlays and text | Optional embed or projection | Build-sequence panel for Slides | Deck/page flows, ODF/OOXML/PDF and annotations |
| 3D Modeler and Animate | Full | UV view, 2D cels, curves and masks as used | Topology edits, camera, rigs and materials | Keys, tracks and frame stepping | Mesh operators, rig constraints and animation evaluation |
| Media suite, Composite, Video and stream composition | Full | Capture overlays, masks, node editor and scope plots | Linked model preview and sampled depth | Exact edit/clip playhead and waveform | Layer/effect render, codecs, sync, I/O and delivery |
| Audio Editor and Music Studio | Assets, edits and history | Waveform, piano-roll/selection and automation curves | — | Sample or beat/frame domain views | DSP, routing, MIDI, transport and device scheduling |
| Game Studio, Sprite Atlas, World Builder, XR | Full | Tiles, sprites, collision proxies and UI overlays | Prefabs, terrains, cameras, instance and spatial gizmos | Game ticks, preview and animation inspector | Runtime scenes, ECS/game rules, atlas packing and XR provider |
| CAD, CAM, BIM and civil profiles | Full | Drawings, sketch geometry, dimensions and constraint UI | Exact-model tessellation, assembly and pick proxies | Job/result progression | B-rep, constraints, BOM, machining, building semantics and exchange |
| CAE, Factory, Robotics and weather | Full with solver/project revisions | Scope plots, graph, route/layout, scalar projections | Fields, fixtures, particles and scene overlays | Solver steps or event replay | Meshing, numerical models, validation, planning and device ownership |
| EDA and RTL | Full with part IDs | Symbol/footprint palette, traces, nets and graph | Optional board/assembly view | Probe waveform and simulation trace | Electrical connectivity, design rules and domain toolchain |
| GIS and medical research viewer | Full with data provenance | Maps, slices, masks and annotation | Terrain, slices and volume/mesh overlays | Optional time series | CRS/DICOM semantics, privacy policy, data quality and validation |

## 5. Extract from existing apps in this order

| Donor and source | Extract toward IDE | Extract toward Drawable | Compatibility and proof |
|---|---|---|---|
| **Draw/SDD**, `sdn_graph`, `draw_sdd_ext`, IDE sanity probe; SDK vector shapes | Register classifiable SDD documents, canvas slot, semantic tree and context commands through existing document/extension registries. Activate on supported document or explicit command. | Adapt graph nodes and edge ports to stable canvas handles. Extract generic connector handles, selection and layout interaction after Draw and Slides share the seam. Reuse the existing parser and SVG primitive backend. | Capture current canonical SDN and HTML as fixture baselines. Keep Markdown rendering and CLI Mermaid output stable. Add an installed edit/open/save test and a separate SVG fixture. |
| **DrawingToolApp**, `DrawingDocument`, brush/compositor/rasterizer | Move generic tool picker/palette, dock slots, focus and capture wiring to IDE presentation. | First fix the donor constructor and wire actual sampling → tile change → inverse patch → composite. Wrap document revision and viewport contracts. Reuse SDK image codecs and brush/compositor algorithms. | Pass a brush/eraser pixel oracle in CPU mode; give old callers an adapter. Compare untouched tiles, layer metadata, history and reopened PNG. Audit sync/async variants before moving any owner. |
| **Scene authoring and Game Studio**, `scene_authoring`, `play_here_dispatch`, mesh edit | Dock Outliner, Inspector, Assets and viewport through typed IDE view contributions. Keep `studio` activation and commands. | Extract generalized selection, handle transforms, read-only draw projection, 2D/3D camera and gesture coalescing. Adapt scene IDs and existing history. | Keep game parser/runtime and exact undo/Play Here semantics authoritative. Replay a real unsaved edit and match the exported/loaded scene. |
| **Slides and Publisher** | Reuse the same dock and property-editor infrastructure within current Office launchers. | Lift proven generic page-space shapes, alignment and selection view adapters when Draw shares them. | Preserve OOXML/ODF translations, slide order, template/style and presentation timing. Migrate a deck fixture format by format. |
| **Media Editor / model3d / spritesheet** | Mount workspaces and job panel using live extension activation. | Reuse typed raster/scene producers, thumbnail and selection adapters, asset references and timeline/graph widgets after a second caller. | Preserve CLI flags and output shapes. Use native standalone launch for the PNG slice and then Beacon. |
| **CAD, CAE and EDA** | Mount the same canvas and 3D viewport with a provider-specific inspector and capability metadata. | Implement view adapters for exact model proxies, dimensional editing handles, field overlays and topology-aware pick references. | Prove geometry and solver results independently of render snapshots. Use a disabled-state reason if a provider is absent. |

Before moving a source owner, find every caller and distinguish the currently shipped entry point from older duplicates. First capture fixture outputs. Introduce an adapter around the donor while callers still use the original entrypoint. Move the proven shared code once, migrate the first two callers, qualify exact supported inputs/formats and compare memory/startup. Mark the previous location as a compatibility facade and retire it only after release and package consumers have crossed over. Record old/new path and source revision in the migration PR. Repo-owned IDE/Office code goes through `simple-ide`. Shared SDK contracts and release integration go through `simple` and the existing freeze/forward-port rules. [IDE repository rules][ide-ownership] · [Repository split and APIs][shared-ports]

## 6. IDE plan update

| Work item | Action and exit |
|---|---|
| **Extension and document admission** | Keep `ExtensionHost`, document/command registries, scoped registration and manifest schema. Introduce an optional typed document/view/provider contribution. Scope by content kind and known extension. Classify `.sdn` from content or an explicit association before Draw activation. A regular text buffer or editor/caret startup must report zero Drawable package loads and zero GPU/device work. |
| **Viewport and panel composition** | Add a viewport slot backed by the existing IDE hosts and typed contributions for Tool/Asset palettes, Layers/Outliner, Inspector, History and Jobs. Keep commands advertised with availability and disabled reason, route pointer events through current focus/capture, and validate action IDs through semantic tests. |
| **Profiles and packaging** | Keep current `editor`, `caret`, `studio`. Add proposed `objects` and `media` as scoped compositions. The app declares panes/capabilities and defaults in its own package. Native GUI, TUI/semantic and headless install profiles use the same core commands. |
| **Compatibility and disposal** | Preserve presentation and content files for Office and Caret. Test object-to-text focus, clipboard MIME ordering, multi-window close, document-scope disposal, GPU loss and fallback, stale picker/readback rejection, pretask cancellation and existing popup menu behavior. |
| **Qualification** | One generic contribution test in SDK/IDE and one installed Draw/SDD vertical slice through the product workbench. A second provider is Paint. Reuse existing game Studio and Office compatibility checks as regression gates. |

## 7. Foundation implementation, tests and stop points

| Stage | What lands | Exit criteria and handoff |
|---|---|---|
| **F0 · Baseline and repo** | Initialize `simple-drawable`. Record SDK and IDE snapshots, owners, legal notices, manifest conventions, interop limits and fixture provenance. Capture Draw/SDD, Slides, Paint no-op and Studio input→command baselines. Add just the IDs/revision, error and provider contracts required by F1. | Headless fixture harness and installed SDK pin available for the named target. Source import direction and package closure validated. SDK no-op findings reproduced through current entry points or updated with concrete counter-evidence. |
| **F1 · Diagram and paint** | SDD graph adapter, editable vector view and common selection/history/palette; painted tile deltas, layer tree, masks and PNG path; optional IDE contributions, semantic/headless command dispatch. | Diagram create→connect→undo→reopen→SVG. Paint pressure/erase→mask→undo→reopen→PNG, verified by independent readback. Both use the same workbench and hidden profiles stay cold. |
| **F2 · 3D and packaging** | Object Workbench and Game Studio composition, reusable transform tools, 3D pick/preview, typed assets, modeler and atlas workflows. SPM manifests, native side-by-side builds, installed example fixtures. | 2D creation and 3D fit/gizmo/undo verified with CPU and one accelerated host. GLB/OBJ handoff has a fidelity report. Installed Game Studio loads the same authored revision as Play Here and desktop export. Apply the Standard 3D and interactive physics gates in §8. |
| **F3 · Media and document reuse** | Raster/asset hardening, motion/graph and media-clock adapters, app package split where proven, Office shapes and publication integrations. | Beacon integration passes without destructive flatten/rebuild of editable source. File reopen and export gates per creative product. Slides and Publisher prove edit→save→independent export. |
| **F4 · CAD, simulation and digital twin** | Geometry provider and exact/preview bridge, parameterized CAD, CAE field visualization, engineering job control; factory and EDA slices. | One CAD assembly and independently checked STEP round-trip, one validated cantilever case and replayable factory cell. Each package reports its own evidence. Document provider absence, solver convergence and cancellation behavior. |
| **F5 · Extend and retire** | Additional domains, multi-platform qualification, optional accelerated providers, specialized apps and interchange. Switch installed package callers and remove duplicate implementations after migration. | Per-app installed and qualified receipts, migration with recovery, cross-format round-trip, combined memory/startup budgets and field evidence reviewed before status promotion. |

### Acceptance gates and performance targets

Targets below are proposed until measured. Collect raw traces and report host, GPU/backend, DPI, viewport size, document revision and cold/warm state. On an available Linux x86-64 Developer SDK, begin with the CPU renderer and the existing Vulkan provider for the same fixtures. Expand to Windows/macOS and SimpleOS host targets using the same correctness cases, adding mobile/tablet interaction where its feature contract applies.

| Gate | Fixture and result |
|---|---|
| **Correctness and determinism** | SSpec object/asset ID round-trip, ordered undo/redo, parent cycles, stale handle rejection, clipboard format priority, provider/cancel tests and seeded edit replay. Prefer exact numeric/byte checks for authored models and toleranced image comparisons across independent render backends. |
| **Installed workflows** | Run native/standalone and IDE-embedded entrypoints from a clean SDK/package install. Resolve effective profile/backend and perform real edits via keyboard, pointer and semantic/headless commands. Include transparent-pixel readback and asset export validation. |
| **Event and frame latency** | Desktop target for warmed interactive presets is p95 frame time ≤16.7 ms with 1,000 vector shapes at 1920×1080 on the qualified accelerated target, and ≤33.3 ms on the named CPU profile with the same fixture. p95 pointer handler ≤2 ms in a small drag fixture; brush samples keep order and focus/cancel never drops. GPU offload is selected by measured workload crossover. |
| **Startup and memory** | Plain editor, Caret and headless text paths perform zero Drawable activation, format discovery, asset scans and GPU init. Cold p95 time and idle RSS should stay within 3% of baseline across repeated clean pairs. Use 4,096² layered tile fixtures and a repeated 30 open/close cycle with explicit cache budgets; bound undo by compressed patch bytes. Check retained handles after close and GPU resources after fence/disposal. |
| **Crash/reopen and data fidelity** | Inject interrupted save, missing assets, incompatible extension versions, malformed document and worker loss. Reopen the last committed revision. Verify declared interop subsets with separate readers and named unsupported-field output. |
| **Engineering validation** | Compare geometry dimensions/units at the stated tolerance and run independent reference loads and solver checks. Track mesh quality, convergence, inputs and exact provider/version. Capture result evidence independently of render pixels or play-mode behavior. |
| **Simply release evidence** | Bind commit, package/version, target, provider, profile, fixture/case, output signature and log to `projects.sdn`, `software_delivery_plan.sdn` and the existing tests/proof pathway. Use E2 for functional source, E3 for a scoped test, E4 for installed workflow and E5 for qualification in that scope. |

### Repository bootstrap

Keep the foundation package modular in one repo. Suggested directories are `src/core`, `src/edit`, `src/viewport`, `src/assets`, `src/vector`, `src/raster`, `src/scene`, optional `src/formats`, `test/01_unit`, `test/02_integration` and `test/fixtures`. Add paths with their first working slice. IDE widgets and app plugins keep the existing SDK and `simple-ide` package conventions. The foundation version controls authoring schema compatibility. The SDK version controls low-level ports; app releases pin both in tested combinations.

1. Land the bootstrap README and the package contract. Register the foundation package with SPM and Simply when a clean install proof exists. Register app rows with their real status and parent suite once ownership is agreed.
2. Add repo/project roots with a first tested workflow and intended owner. A suite dependency uses a versioned package, not a copied source tree. Pin the clean SDK and package versions in CI. Use the existing source-based install channel until native packages are qualified.
3. Land the Draw/SDD adapter and Paint bug repair in the correct product/SDK repositories. Then land IDE integration and consumer migration in small reviewable PRs.
4. Ship a product from its own repository after its workflow, native/standalone launch and reopen rules pass. Keep compatibility imports and installed upgrade checks for earlier users.
5. Update Simply's authoritative inputs and regenerate derived status through its existing scripts. Add a receipt scoped to what actually ran. Preserve who owns the open gaps.

## 8. Minimum 3D engine and physics for Object Workbench

**Release decision.** The first installed 3D release needs editable and believable objects, a CPU reference view, one qualified accelerated path, and a stable interactive rigid-body preview. The full effects preset follows in the game and media lanes. Every tier reports actual backend, supported passes and fallback. CAD and scientific users keep exact geometry, tolerances and validated solver results while sharing the authoring and display surfaces.

### Current code and required repairs

Engine source re-audited on the SDK's `release/1.0.0` at `49a0a02b`. These are source findings. Installed hardware and timing evidence is pending.

| Area | Reuse | First gap to close |
|---|---|---|
| Materials and lighting | `Material3D` has albedo and texture, scalar metallic/roughness and emission. The software path has depth, frustum culling and Phong shading. [Material][engine-mat] · [Reference rasterizer][engine-soft] | Add and test typed texture slots, tangent frames, a metallic–roughness BRDF and shadow sampling through the installed accelerated path. Verify material-driven pixels. |
| Backend and render targets | The SDK has `RhiBackend3D`, backend-neutral graph IR, a Vulkan graphics submission path and an opaque 3D-to-2D compositor bridge. Shadow and post effect configuration are useful donors. [Render API][engine-rhi] · [Graph IR][engine-graph] · [Vulkan][engine-vk] · [Compositor bridge][engine-surface] | Qualify resource creation, actual pass ordering, sampleable depth/ID targets and fence-safe retirement. The current 2D composition bridge orders layers by z-index and has no shared scene depth. Put occluded 3D strokes inside the 3D render pass. |
| Game and model authoring | Scene open/save, gizmo undo, OBJ edits, headless render and Game3D/Play Here already have source implementations. [Scene authoring][scene-author] · [Mesh editing][mesh-edit] · [Model inspector][model-cli] · [Runtime host][engine-game] | Share the scene/view contract from authoring to runtime with verified asset and collider revisions. Keep the current CLI/SDK entry points callable. |
| Physics | `PhysicsWorld2D` has fixed stepping, structure-of-arrays, sleep updates and a BVH path that rebuilds the tree in contact detection. `PhysicsWorld3D` already buffers contact events but scans collider pairs. Its box-box path is axis-aligned and current angular constraints use diagonal inverse inertia directly. [2D world][engine-phys2] · [3D world][engine-phys3] · [Collision plan][engine-collision] | Fix the first interactive object transaction, retain 2D BVH proxies, add a 3D broadphase, then prove oriented contacts, world-space inertia, sweep/CCD and sleeping. Run the existing collision/stacking tests at the selected toolchain before choosing further changes. |
| Runtime resizing and destruction | `Scene3D.resize_platform` changes visual dimensions before receiving the collider update result. Current destruction source activates fragment data and advances positions. A contact-driven cluster split in the live world still needs evidence. [Resize path][engine-resize] · [Fragment donor][engine-damage] | Add a rejected/canceled resize regression, publish one coherent edit across render and collision, and qualify bounded pre-fracture in an isolated preview. |

### Realistic rendering tiers

**Reference** uses software/headless with stable depth, IDs, linear color conversion, textured lighting or a declared simple shading mode, and readable debug overlays. It supports editing, picking and deterministic fixture readback. **Standard** is the first accelerated install gate. **Realistic** adds environment effects with independent budgets. **Quality** is an opt-in profile. Each advanced effect has an explicit pass or material flag and a documented fallback, and earns a support claim after the corresponding fixture passes.

| Requested effect | First tier and minimum behavior | Independent proof |
|---|---|---|
| **1. Normal mapping** | Standard. Tangent-space maps with a stable tangent basis and handedness. Generate compatible tangents where needed and sample normals as linear data. | Same triangle count with different lighting. Mirrored UV fixture retains correct bump orientation. |
| **2. Roughness maps** | Standard. glTF metallic–roughness conventions, using roughness G and metallic B. Use linear sampling, explicit color space on base/emissive textures, mipmaps and a known default when a map is missing. | Wet and dry regions show distinct highlight spread across a light/camera sweep. GLB round-trip preserves channel assignments. |
| **3. Ambient occlusion** | Realistic. Baked AO may ship in Standard. Add half-resolution depth/normal SSAO with depth-aware upscale and apply it to indirect diffuse lighting. | Contact and cavity contrast improves while a direct light test preserves its measured response. Check camera cuts and screen edges for artifacts. |
| **4. Soft directional shadows** | Standard. One directional sun, stabilized cascades or a bounded shadow map for small scenes, and filtered shadow comparison. Warm low-angle light is a scene preset. | Compare penumbra and contact against a receiver fixture. Sweep the camera across cascade boundaries and track flicker, bias and light leakage. |
| **5. Subsurface scattering, clearcoat and hero detail** | Realistic can start with thin foliage transmission. Quality adds glTF clearcoat for a racing/material variant and thickness-based scattering for selected translucent materials. Hero meshes get a separate silhouette/LOD budget. | Backlit leaf/ice and coated panel cases must show the intended angular and thickness response. Each material declares which model it uses. |
| **6. Planar reflections** | Quality. One visible planar receiver initially, mirrored camera with world clip plane, independent visibility, partial resolution and roughness-aware mip blur. Cache on camera/scene revision and use a probe or sky fallback. | Compare reflection alignment on a water or wet-floor fixture, verify excluded geometry and cap work even with competing receivers. |
| **7. Water caustics** | Quality. Start with a procedural animated projection through the water volume to submerged receivers. Expose strength, scale and depth fade. | A submerged surface changes with the configured phase and the dry control stays unchanged. Verify receiver mask and stable motion. |
| **8. Fresnel rim light** | Standard PBR includes physical view-angle Fresnel. Realistic can expose an artistic rim with view/light masks and bounded intensity. | Grazing angles give the expected Fresnel response. Rim parameters alter only the authored effect. |
| **9. Volumetric fog or motion blur** | Realistic starts with height fog. Quality adds low-resolution volumetric scattering and shaft visibility or a separate per-object velocity blur. Both options use bounded samples and clear temporal history on cuts. | Move camera/object independently, verify light shafts and glare in the fog variant and masked motion smear in the racing variant. |
| **10. Emissive bloom** | Standard. Capture bright values in the linear HDR scene, perform a downsample/filter chain and combine before the display transform. Expose threshold, intensity and exposure controls. | A known emissive ramp blooms progressively with the non-emissive control below the threshold. |
| **11. ACES-style filmic output** | Standard. Apply the selected display transform after HDR lighting, fog and bloom, with UI composited in the appropriate display space. Name the exact ACES transform/version if reference-tested. Label a fitted shoulder explicitly as **ACES-fitted**. | Check neutral and saturated HDR ramps, highlight roll-off and color-chart reference values. Preserve scene-linear data for exchange and diagnostics. |

Start with direct sunlight, sky/IBL and reflected light using one HDR pipeline. An original forest/water scene and a wet track/material scene prove the effect options with different budgets. Keep the catalog of effects data-driven. [glTF 2.0][engine-gltf] · [Filament PBR][engine-filament] · [ACES Output Transforms][engine-aces] · [Epic planar reflections][engine-planar] · [AMD CACAO][engine-ssao] · [NVIDIA caustics][engine-caustics]

### Skip invisible work and qualify the forest

1. Reject disabled layers and objects, then cull per view using conservative bounds. Use spatial chunks for static terrain/vegetation, object bounds for dynamics and size/error thresholds for mesh LOD. Batch compatible materials, instance repeated meshes and submit opaque draws front to back.
2. Add conservative depth-pyramid occlusion and indirect batches when CPU/GPU measurements show a gain. Draw uncertain or newly visible geometry. Reset stale visibility after camera cuts, resize, viewport recreation and material/geometry changes. Debug with forced-on rendering and compare visible object IDs and image coverage.
3. Determine color, pick IDs, shadow casting, reflections, exports and minimap visibility independently. An object off the main camera can cast a visible shadow or appear in a reflection. Render culling never decides collision existence. Persistent off-camera simulation can sleep or use an explicit domain policy.
4. Develop the **SamG-Coder forest benchmark** with original or licensed source trees. SmartImposter uses a 44–56 m mesh/impostor transition in its reference scene and a **12×12 hemi-octahedral bake of 144 virtual directions**. Begin with approximately 50 m as the midpoint in that fixture. Use projected error and hysteresis for real scenes and reserve full-sphere views for assets seen from below. Render instanced near geometry and reduced meshes in the middle range, then try a blended raster impostor before considering a hardware ray-traced variant.
5. Bake each reusable prototype and material revision once. Record coverage, color, normal and depth, with coverage-aware mips, gutters and reusable cache keys. Compare 5×5, 8×8 and 12×12 quality/cost, stream lower mips first and cap resident bytes. If an impostor cannot present correctly near the transition or below the hemisphere, select a suitable mesh LOD. Compare held-out orbit angles, silhouettes, depth/parallax and shadow continuity with the forced-mesh reference. A separate user-photo reconstruction workflow may later integrate COLMAP with overlapping photos and calibrated scale. The 144-direction preset is a render bake. [SamG-Coder SmartImposter][engine-forest] · [Epic Impostor Baker][engine-bake] · [Epic visibility and occlusion][engine-cull] · [COLMAP][engine-colmap]

### Render targets, surface marks and layered 3D drawing

| Feature | Minimum implementation | Edit and performance rule |
|---|---|---|
| **Render targets** | Use graph-owned color, linear depth and optional object-ID targets for interactive viewports, stable thumbnails and export. Allocate normal, velocity, HDR or stencil targets only when a pass or tool uses them. Establish read/write barriers, scissor/dirty tile support where appropriate, generation and fence-based retirement on resize/close. | Reuse transient memory only after prior uses expire. Use async readback for ID picking or export diagnostics and reject stale viewport results. CPU pick is the reference/fallback. |
| **Tires, steps and shot stickers** | Interpret these as tire skid tracks, footprints/steps and generic virtual impact marks. Start with contact-driven ribbons or pooled projected decals with receiver masks, slope rejection, normals/roughness as available, fade, distance/density caps and material selection. Store authored stickers with local object or surface anchors. | Physics produces committed contact events. Render marks consume them without mutating physics. For dense or persistent marks, stamp only dirty world-space terrain tiles, with mip/eviction rules and deterministic rebuild from the stamp log. For screenshot stickers, export an object thumbnail with transparent background from the same target pipeline. |
| **Layered 3D drawing** | Editable strokes on workplanes, in object-local space or on a surface. Palette, brushes, stable stroke IDs, visibility/lock/order/opacity, 2D overlay versus spatial depth mode, and separate depth/bias controls. Store surface anchors as mesh/object revision, primitive ID and barycentric coordinates. Render spatial strokes in the scene and screen overlays through the compositor. | Moving an object moves attached strokes. Topology changes remap stable anchors where possible and otherwise mark them unresolved. Undo restores the previous stroke/layer or anchor record. Keep ink editable and cache derived tessellation per revision. |
| **Dot and retrace** | Treat the note as a dot/short-stroke tool and a reproducible stroke replay until a specific reference clarifies it. Capture ordered positions, pressure, tilt and timestamps, support a deliberate single tap, and replay the committed samples with stable resampling. Predicted samples are transient. | Reopen and retrace to the same authored stroke. Exercise transformed planes, canceled drags, pointer capture and different device event batching. The baked depth-based impostor appearance is an independent visual technique. |

[Blender stroke placement][engine-ink] · [Blender layers][engine-inklayers] · [W3C Pointer Events][engine-pointer] · [Epic decal materials][engine-decals] · [Vulkan synchronization][engine-sync]

### Fast interactive physics and changing objects

- **Simulation minimum.** One world and fixed 60 Hz gameplay clock with bounded catch-up and telemetry when overloaded. Render interpolated snapshots. Support static, dynamic and kinematic bodies, box/circle/sphere/capsule and a validated convex/compound subset, static terrain proxies, masks/layers, trigger/contact events, friction/restitution, sleep/wake, ray/overlap/sweep queries, a basic joint/motor and selective CCD. Include the existing capsule step-up/camera behavior as a regression. Qualify tire suspension and longitudinal/lateral slip in a later racing profile.
- **Broadphase and solver.** Keep fat bounds in the 2D tree and update dirty proxies. Add persistent static and dynamic spatial indices for 3D candidate pairs and queries with layer filtering. Keep brute force as a small-scene oracle. Add sorted earliest-hit sweeps, persistent contact IDs and manifolds, warm starting, rotated inverse inertia, and bounded island work. Reuse and pre-size dense stores, CPU scalar first and SIMD/parallel independent islands when measured. GPU simulation is an optional provider after CPU correctness and measured crossover.
- **Revisioned object mutations.** A typed edit targets stable object ID, expected asset/scene revision and runtime generation. Validate the whole change, including body kind, finite transforms, material capabilities, geometry and collider budgets. Classify transform-only, material-only, mesh/deformation, topology or physics shape/mass changes. A transform refits bounds, a material edit updates only affected bindings, and new topology invalidates dependent pick/ink/LOD/physics artifacts. Coalesce work per committed revision and retain old buffers and handles until completed readers have released them.
- **Atomic resize and hot replacement.** Start by making the existing platform resize update render dimensions and collider together. Validate inputs and prepare replacement proxies/cooked data asynchronously if needed. At a safe tick boundary commit shape/mass/inertia, broadphase links, visuals and history under the same revision. State whether an edit preserves velocities or momentum. Contacts are queued for the next safe phase and are generation-checked on read. Reject stale results and keep the last committed revision on failure. Avoid save-state or editor mutation by Play Here unless the user explicitly applies an allowed edit.
- **Runtime collision and breakage.** Interpret “crashing objects” as physical impacts, breakage and recovery when a worker/backend fails. Begin with pre-fractured chunks, simple convex proxies, seeded bond thresholds and a cluster that splits into connected components after a committed impact. Separate persistent chunks from visual-only dust and small shards. Cap new rigid bodies/events per tick, reuse pooled bodies and retire or sleep debris by policy. Check contact ordering, support anchors, mass and momentum within stated fixture tolerances, and deterministic replay for the pinned build/provider/target. Add procedural fracture after the pre-fractured workflow meets budget.
- **Recovery and engineering.** Inject worker/device loss, exhausted budgets, corrupt inputs and stale async results. Restore a valid checkpoint and replay or restart the isolated preview without damaging the authored scene. Compare the current Simple world with pinned Box2D/Jolt workloads as 2D/3D references. Consider optional SFFI providers only after identical scene, units, test inputs and deployment evidence are available. Engineering routes through its own Geometry/Simulation ports with independently validated material, mesh and convergence results. A game preview and a structural load case earn separate receipts. [Box2D Simulation][engine-box2d] · [Jolt Architecture][engine-jolt] · [Chaos destruction overview][engine-chaos] · [OCCT mesh][engine-occt]

### App adoption, refactoring and release checks

| Stage and products | Implementation ownership | Release proof |
|---|---|---|
| **F1 · Draw/SDD and Paint** | Keep first 2D extraction and brush repair in the intended IDE/SDK/Drawable owners. Put palettes, history/inspector and held-pointer paths behind optional document activation. | A cold editor loads zero 3D/physics providers. Existing PNG/SVG and headless workflow checks still pass. |
| **F2 · Object Workbench, 3D Modeler and Game Studio** | SDK owns render graph/backends, PBR and physics world improvements, and repairs the live resize. Drawable adapts scene/mesh history, editable layers, viewport, stroke/decal assets and revisioned mutations. IDE hosts viewport, tools, material and diagnostics panes and semantic commands. Apps own formats, material defaults and play rules. | Edit two 3D objects, orbit/pick, attach and retrace a 3D stroke, change a material, undo/redo, reopen and exchange a GLB. Run the same revision in Play Here, resize an object and prove the collider/visible dimensions agree. Include one safe breakable-object preview. |
| **F3 · Media, Animate, Composite, World Builder and Games** | Use common target lifetimes and stroke/asset adapters. World Builder owns seeded forest placements and packaged impostor recipes. Media owns compositing timeline and color intent. Games own contact effects, destruction presets and launch profiles. | Sample the 50 m forest transition, tire/footstep marks under load, and the full requested effects across forest/water and wet track fixtures. Simulate an impact on an original test prop, then reopen the unchanged source scene. |
| **F4–F5 · CAD, CAE, factory, GIS and later hosts** | CAD publishes exact model-derived display and collision proxies, CAE publishes solver fields and replay, factory owns discrete-event and physics coupling, and providers keep authored results separate from preview caches. | Pass STEP/units/topology handoff and an independent cantilever result. Show that culling on/off leaves the authoritative simulation and exported result unchanged. Qualify supported host/backend combinations individually. |

| Benchmark | Proposed gate and measurement |
|---|---|
| **Viewport budget** | Standard 1920×1080 warmed on a named GPU and driver, p95 frame ≤16.7 ms for the editable mesh/material scene. Reference CPU reduced profile at 1280×720 targets p95 ≤33.3 ms. Record p99, tool-to-present latency, draw/instance counts, visibility events, per-pass GPU times, resident VRAM and upload stalls. Quality effects get a separate budget for the scene and never silently promote the baseline. |
| **Forest and marks** | Fixed 10,000-tree seeded placement and camera path. Compare all-mesh versus measured LOD/instancing/impostors with the same visibility and camera. Target at least 30% lower p95 GPU frame time versus forced mesh on the named GPU where the baseline fits, with comparable silhouettes, stable transitions, and no missing shadow/reflective contributors. Add 10,000 stamp requests to exercise pooling and tile caps, record retained decals/bytes and prove replay after eviction. |
| **Physics CPU** | Warm 60 Hz reference host. Start with p95 ≤2 ms for 1,000 active 2D bodies and ≤3.5 ms for 500 active 3D bodies plus 5,000 sleeping, each with fixed shapes, overlap rate, world bounds and seed. Publish p99, candidate pairs, active islands, CCD calls, solver/substep configuration, event capacity and steady-state allocations. Include a dense overlap stress case and expose budget exhaustion. |
| **Object integrity** | Assert visual/collider agreement and exact authored undo across create/resize/reparent, mesh/material swap, deletion or stale completion. Include failpoints between staging and commit, view/backend reset, current-contact invalidation and pre-fractured split. Verify zero authored changes when preview stops. |
| **Regression evidence** | Pin SDK/app/backend, build, fixture hash, resolution, driver, physics provider and host. Run clean installs, CPU/software fixtures and one working GPU lane first. Save traces and independently read rendered/output artifacts. Promote Simply capability records only for the features actually exercised. |


## Sources and baselines

- **Simply** `c14d8729` · [project catalog][projects] · [implementation map][implementation-map] · [delivery table][delivery] · [capability registry][registry] · [tests][tests] · [shared API plan][shared-ports] · [engineering plan][engineering-plan]
- **Simple SDK** `release/1.0.0` at `e7167b8d` · [source baseline][sdk] · [universal platform WPs][universal] · [game plan][game-plan]
- **Simple IDE** `6ba1b518` · [source baseline][ide] · [workbench kernel plan][ide-plan] · [repo ownership][ide-ownership]
- **Simple Media Editor** `e61be9a5` · [main][media-main] · [project plan][media-plan]
- **Simple Engineering** `beba2913` · [repo snapshot][engineering]
- **Prior plans** · [IDE/Office/Caret hardening][ide-library] · [Adaptive UI and shared WM][adaptive] · [Application startup and pretask][pretask] · [Game qualification][game-library]

[simply]: https://github.com/ormastes/simply/tree/c14d8729e940da2d58f9836ccf22655307e77a4e
[projects]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/projects.sdn
[implementation-map]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/doc/plan/implementation_map.md
[delivery]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/software_delivery_plan.sdn
[registry]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/registry.sdn
[tests]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/data/tests.sdn
[shared-ports]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/doc/plan/shared_infrastructure_api_and_repository_plan.md
[engineering-plan]: https://github.com/ormastes/simply/blob/c14d8729e940da2d58f9836ccf22655307e77a4e/doc/plan/engineering_factory_and_physical_emulation_plan.md
[sdk]: https://github.com/ormastes/simple/tree/e7167b8d59e772499d603197a3e516270f386b4d
[diagram-cli]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/app/diagram/main.spl
[md-diagram]: https://github.com/ormastes/simple/tree/e7167b8d59e772499d603197a3e516270f386b4d/src/app/md_diagram_update
[draw-ext]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/editor/extensions/builtin/draw_sdd_ext.spl
[vector]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/common/drawing/vector_shapes.spl
[raster-doc]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/common/drawing/document.spl
[raster-tool]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/nogc_async_mut/drawing/tool_app.spl
[designer-ext]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/editor/extensions/builtin/designer_ext.spl
[model-cli]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/app/model3d/main.spl
[atlas]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/app/spritesheet/main.spl
[mesh-edit]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/nogc_async_mut/engine/mesh_authoring/mesh_edit.spl
[scene-author]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/nogc_sync_mut/editor/scene_authoring.spl
[studio]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/editor/extensions/builtin/game_studio_ext.spl
[game-cli]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/app/game/main.spl
[game-templates]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/src/app/game/templates.spl
[game-plan]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/doc/03_plan/app/game_platform/game_platform_master_plan.md
[universal]: https://github.com/ormastes/simple/blob/e7167b8d59e772499d603197a3e516270f386b4d/doc/03_plan/app/universal_platform/simple_universal_software_infrastructure_plan_2026-12-08.md
[interaction]: https://github.com/ormastes/simple/tree/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/common/engine/interaction
[render-scene]: https://github.com/ormastes/simple/tree/e7167b8d59e772499d603197a3e516270f386b4d/src/lib/common/render_scene
[ide]: https://github.com/ormastes/simple-ide/tree/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4
[ide-read]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/README.md
[ide-draw]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/src/ide/draw_sdd_sanity.spl
[slides-shape]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/src/office/slides/shapes.spl
[ide-profile]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/src/editor/profile_plan.spl
[ide-host]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/src/ide/gui_native_host.spl
[ide-plan]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/doc/03_plan/app/ide_extension_kernel/parallel_agent_shared_foundation_plan.md
[ide-ownership]: https://github.com/ormastes/simple-ide/blob/6ba1b518d4ad76d90f231c846dd75c5817a2a3d4/AGENTS.md
[media-main]: https://github.com/ormastes/simple-media-editor/blob/e61be9a50a327b389f21c31e8fbfc94a83b453e2/src/main.spl
[media-plan]: https://github.com/ormastes/simple-media-editor/blob/e61be9a50a327b389f21c31e8fbfc94a83b453e2/doc/03_plan/simple_media_editor_research_and_implementation_plan.md
[engineering]: https://github.com/ormastes/simple-engineering/tree/beba29133e9f9ae0263998b408b0d755ad0c0485
[unity]: https://github.com/ormastes/simple_game/blob/main/README.md
[qt]: https://doc.qt.io/qt-6/graphicsview.html
[blender]: https://docs.blender.org/manual/en/latest/interface/window_system/workspaces.html
[godot]: https://docs.godotengine.org/en/stable/tutorials/scripting/resources.html
[usd]: https://openusd.org/dev/intro.html
[gltf]: https://www.khronos.org/gltf/

[engine-mat]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/render/material3d.spl#L23-L56
[engine-soft]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/render/renderer3d.spl#L136-L174
[engine-rhi]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/render/backend3d.spl#L70-L114
[engine-graph]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/render/graph_ir3d.spl
[engine-vk]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_sync_mut/engine/render/vulkan_backend3d.spl
[engine-surface]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/render/surface_layer.spl#L1-L18
[engine-game]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/game3d/game3d_host.spl
[engine-phys2]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/physics/world2d.spl#L161-L205
[engine-phys3]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/physics/world3d.spl#L178-L255
[engine-collision]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/doc/03_plan/app/game_engine/collision_physics_plan.md
[engine-resize]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/game3d/scene3d.spl#L192-L205
[engine-damage]: https://github.com/ormastes/simple/blob/49a0a02b937f290bfb14c5da07f4215b1edde467/src/lib/nogc_async_mut/engine/physics/destruction.spl#L29-L77
[engine-gltf]: https://registry.khronos.org/glTF/specs/2.0/glTF-2.0.html
[engine-filament]: https://google.github.io/filament/Filament.html
[engine-aces]: https://docs.acescentral.com/system-components/output-transforms
[engine-planar]: https://dev.epicgames.com/documentation/en-us/unreal-engine/planar-reflections-in-unreal-engine
[engine-ssao]: https://gpuopen.com/manuals/fidelityfx_sdk/techniques/combined-adaptive-compute-ambient-occlusion/
[engine-caustics]: https://developer.nvidia.com/gpugems/gpugems/part-i-natural-effects/chapter-2-rendering-water-caustics
[engine-forest]: https://github.com/SamG-Coder/SmartImposter
[engine-bake]: https://dev.epicgames.com/documentation/en-us/unreal-engine/impostor-baker-plugin-in-unreal-engine
[engine-cull]: https://dev.epicgames.com/documentation/en-us/unreal-engine/visibility-and-occlusion-culling-in-unreal-engine
[engine-colmap]: https://colmap.github.io/tutorial.html
[engine-ink]: https://docs.blender.org/manual/en/3.6/grease_pencil/modes/draw/stroke_placement.html
[engine-inklayers]: https://docs.blender.org/manual/en/latest/grease_pencil/properties/layers.html
[engine-pointer]: https://www.w3.org/TR/pointerevents3/
[engine-decals]: https://dev.epicgames.com/documentation/en-us/unreal-engine/decal-materials-in-unreal-engine
[engine-sync]: https://docs.vulkan.org/guide/latest/synchronization_examples.html
[engine-box2d]: https://box2d.org/documentation/md_simulation.html
[engine-jolt]: https://jrouwe.github.io/JoltPhysics/
[engine-chaos]: https://dev.epicgames.com/documentation/en-us/unreal-engine/destruction-overview
[engine-occt]: https://occt3d.com/dev/doc/overview/html/occt_user_guides__mesh.html
