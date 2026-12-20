# Simple game framework — API reference, architecture and implementation plan

**Final design proposal · 6 December 2026 · ormastes/simple · release/1.0.0 · [26a5d1f480f3](https://github.com/ormastes/simple/commit/26a5d1f480f3746cb6360a6e0b668bc5db5b7941)**

**Recommendation.** Deliver two first-party projects that work immediately after installation. Coin Garden is a side-scrolling platformer with three coins and a score-gated exit. Sky Steps is a third-person 3D obstacle course with a checkpoint-gated finish. A beginner can extend either level by duplicating a prefab. An experienced author can replace one rule with a typed Simple function or reach the low-level engine for custom work.

**Evidence and scope.** The current API inventory is based on the release source. Each linked source file and directory was checked against commit `26a5d1f480f3`. Roblox Creator Hub supplies the platform reference and the Rust API Guidelines supply design precedents. The public SDK tables and the two complete Simple projects below specify proposed behavior. Previous browser tests validated their gameplay rules in a separate implementation. Native starter compilation, installed-SDK playthroughs and provider benchmarks remain release gates.

**Contents** · [Current Simple APIs](#current-simple-apis) · [Roblox crosswalk](#roblox-api-crosswalk) · [Proposed API](#public-api-to-implement) · [Runtime design](#architecture-and-implementation-boundaries) · [Example games](#example-games) · [Implementation and tests](#implementation-backlog-and-release-gates)

## What to implement first

| Priority | Creator-visible result | Engineering decision |
|---|---|---|
| First playable 2D project | Create a project outside the compiler checkout, hold a key, see the character move, collect a coin and close the window. | Repair the installed CLI and continuous frame loop. Route the public asset helpers through real image and sound providers. |
| One reusable platform | Duplicate a platform, change its width and jump onto the new edge. | Give the existing prefab store typed component recipes. Compile each instance into render and collision data from the same dimensions. |
| First playable 3D project | Spawn, climb a step, reach a checkpoint, fall and respawn with the camera following. | Complete the capsule motor, collision queries and camera rig on one authoritative physics world. Keep score and checkpoint rules shared with 2D. |
| A game another person can run | Edit a level, export it, and play the exported game on a clean host. | Use one scene loader in the editor, CLI, replay and packaged runtime. Require the same author-facing acceptance tests across these entry points. |

## Current Simple APIs

### Current 2D game-author API

The table uses the explicit exports from the no-GC game2d package root and the selected implementation behind them. Rows marked *module* require a lower-level import. This distinction matters when deciding which features a beginner should see in completion. [Public exports](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/__init__.spl)

| Surface | Current symbols or call signatures | Behavior relevant to migration |
|---|---|---|
| Application and configuration | `App.load()`, `update(dt: f32)`, `fixed_update(step: f32)`, `draw(ctx: Canvas)`; `run(app: App, title: text, w: i32, h: i32)`, `run_config(app: App, config: GameConfig)`; `WindowConfig`, `RuntimeConfig` | Both branches of run_config call load and advance one frame at a constant delta. Adapt windowed mode to open, poll, step, present and close. Preserve the bounded replay entry. [Run](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/app/run.spl) |
| Drawing and coordinates | `Vec2`, `Rect`, `Color`, `Transform2D`, `DrawMode`; `Canvas.clear(color)`, `draw(image, pos)`, `draw(image, transform)`, `rect(mode, rect, color)`, `circle(mode, center, radius, color)`, `line(a, b, color)`, `text(content, pos, color)` | Commands cover primitives, text and sprites. The transformed sprite overload uses translation and scaled dimensions but leaves rotation out of the command. The null-image path deliberately divides by zero. Move asset failure to typed loading and retain Canvas for custom rendering. [Canvas](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/render/canvas.spl) |
| Input and time | `Key`, `MouseButton`, `InputSnapshot`; `input.key_down(k)`, `key_pressed_this_frame(k)`, `mouse_pos()`, `mouse_down(b)`; `time.now()`, `seed_random(seed)`, `random_f64()` | Accessors read a module-level current snapshot. Bind a snapshot to each running world, then map physical input to named actions. This lets editor preview and local clients sample different inputs. [Input](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/input/api.spl) · [Time](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/time/det_guard.spl) |
| Image, font and audio | `Image`, `Font.load(path: text, size: i64) -> Result<Font, RenderError>`, `Font.default_font()`, `Sound`, `play(s: Sound) -> Result<i64, AudioError>` | In this facade, Image.new accepts any nonempty path and builds a zero-size image with an invalid texture ID. Font.load derives an ID from path length and size. play always returns GAME-AUDIO-001. Gate new release claims on decoded image pixels, real font metrics if custom fonts are promised, and nonzero audio samples through the selected provider. [Image](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/render/image.spl) · [Font](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/render/font.spl) · [Audio](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/audio/__init__.spl) |
| Manifest and batching (*modules*) | `load_assets(path) -> Result<AssetTable, AssetError>`, `AssetTable.image(key)`, `sound(key)`, `font(key)`, `image_id(key)`, `sound_id(key)`; `SpriteBatch.add(...)`, `flush(buf)`; `TextureAtlas2D.pack(...)`, `lookup(tid)` | Reuse typed IDs and lookup diagnostics. Put decoding, upload, cache ownership and batching behind stable author-facing handles. [Asset table](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/asset/table.spl) · [Sprite batch](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/render/sprite_batch.spl) |
| Physics and sensors (*modules*) | `PhysicsWorld2D.create(config)`, `add_static_body(node, x, y)`, `add_box_collider(node, ...)`, `get_position(node)`, `step(dt)`; `TriggerZone.circle(...)`, `TriggerZone.rect(...)` | Breakout manually places bodies, reads their positions and converts world coordinates into pixels. Build a single authored platform that creates both render and collision components. Use world-space units in gameplay and viewport-space pixels in the HUD. [Breakout](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/examples/11_advanced/game2d/breakout/main.spl) · [Triggers](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/physics/trigger.spl) |

One specific compatibility test should compile the package-root convenience functions. The root defines `vec2`, `image`, and `sound` outside the explicit export list, and its sound helper calls `Sound.new` and `Sound.null`. The sound type inspected here declares `sfx`, `music`, `spatial_sfx`, `is_null`, and `with_volume`. Exercise these paths through an installed SDK before documenting the convenience methods as working. [Root](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/__init__.spl) · [Sound](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game2d/audio/sound.spl)

### 3D APIs available in the release source

Signatures below list selected game-author and integration entry points. The module matters because more than one subsystem defines `Engine3D` or `PhysicsWorld3D`.

| Layer | Current symbols and calls | Practical meaning for the framework |
|---|---|---|
| Gameplay host | `Engine3D.create(title, width, height)`, `create_with_config(..., physics_config, audio_config)`, `create_node(name) -> NodeId`, `get_node(id) -> Node3D?`, `attach_component(node_id, component)`, `create_mesh_node(name, mesh, material) -> NodeId`, `destroy()` | Reuse this aggregate as a host. Mesh-node creation attaches visual geometry. A spawnable platform still needs a matching physics body and collider. [Source](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/core/engine3d.spl) |
| Scene identity and transforms | `NodeStore3D.create_node`, `get_node`, `destroy_node`, `set_parent(child_id, parent_id)`, `set_position(id, Vec3)`, `set_rotation(id, Quaternion)`, `set_scale(id, Vec3)`, `get_world_transform_3d(store, id)` | Node lookup already compares the slot generation. Wrap this handle in dimension- or component-specific types and check scene ownership. Keep serialized instance IDs separate. [Source](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/scene/node3d.spl) |
| Components and cameras | `Component3D.Mesh`, `Light`, `Camera`; `ComponentRegistry3D.attach`, `detach_all`, `get_mesh`, `get_light`, `get_camera`; `Camera3DData.perspective(fov, aspect, near, far)`, `orthographic(size, aspect, near, far)` | The camera projection exists. Add a runtime follow target, input bindings and obstruction response to deliver a third-person rig. [Registry](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/component/registry3d.spl) · [Camera](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/component/camera3d.spl) |
| Loop | `GameLoop3D.create(fixed_timestep: Seconds)`, `run(engine, callbacks) -> bool`, `pause()`, `unpause()`, `stop()`; callbacks `on_init`, `on_update`, `on_physics_update`, `on_late_update`, `on_render`, `on_destroy` | The loop polls input, steps physics, copies transforms and presents. Register defaults for a starter. Leave explicit hooks for advanced games. [Source](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/core/game_loop3d.spl) |
| Physics used by the gameplay host and Rollball | `engine.physics.world3d.PhysicsWorld3D.add_dynamic_body(node_id,x,y,z,mass) -> i64`, `add_static_body`, `add_sphere_collider`, `add_box_collider(node_id,hx,hy,hz)`, `step(dt: f64)`, `events() -> [ContactEvent3D]`, `apply_force(node_id,fx,fy,fz)`, `get_position`, `get_velocity` | The box API takes **half extents**. Convert author-facing full size at one adapter boundary. Consume buffered Begin/Stay/End contacts after each fixed tick. [Source](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/physics/world3d.spl) |
| Alternate physics implementation | `engine.physics.simple.world3d.PhysicsWorld3D.add_kinematic_body`, `add_capsule_collider`, `set_sensor`, `set_position`, `set_velocity`, `apply_impulse`, `remove_body`, `step(dt: Seconds)`; `physics_raycast_3d(world, origin, direction, max_distance: Distance)` | Its narrow phase covers sphere–capsule. Capsule–box falls through, and the inspected nearest-hit raycast checks spheres and axis-aligned boxes. Specify capsule/rotated-box sweep, start-overlap recovery, query filtering and sensor semantics before shipping characters or camera collision. Run one authoritative physics world per scene. [World](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/physics/simple/world3d.spl) · [Query](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/physics/simple/query3d.spl) |
| Rendering | `ForwardRenderer3D.render_scene(nodes, components, camera_node_id) -> DrawStats`, `get_pixels()`, `get_stats()`; Rollball separately uses `std.gpu.engine3d.engine.Engine3D.create(width,height)`, `set_camera(view,proj)`, `begin_frame()`, `submit_triangle(...)`, `end_frame()` | Make the public author work with meshes and materials. Render adapters consume a scene snapshot. Keep the triangle path available for custom rendering and use Rollball's occlusion fixture for adapter checks. [Renderer](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/engine/render/renderer3d.spl) · [Rollball usage](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/app/game.rollball/game.spl) |
| Lower-level game3d utilities | `set_fixed_update_callback(fn(f32))`, `set_input_callback(fn(i32,i32,f32))`, `get_event_queue()`; `GameEvent.collision(...)`, `GameEvent.trigger(a,b,entered)`; `ComponentRegistry.add(entity_id,tag,data_id)` | These use integer IDs and global callback registration. Adapt existing consumers at the boundary. The public scene API needs typed identity and independent concurrently running scenes. [Loop](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_async_mut/game3d/game_loop.spl) · [Events](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_async_mut/game3d/event.spl) · [Registry](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_async_mut/game3d/component.spl) |
| Editor | `OrbitCamera.looking_at`, `orbit`, `dolly`, `focus_on`; `Gizmo3D.begin_drag`, `update_drag`, `end_drag() -> GizmoDelta3D`; `EditorEngineController.new_3d`, `EngineBridge.tick(wall_dt_ns) -> i32` | Turn a gizmo delta into an undoable scene edit; give preview a separate scene instance. The editor bridge returns a fixed-step count; integration must actually step the preview world, render it and tear it down. [Viewport](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/editor/viewport3d.spl) · [Gizmo](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/editor/gizmo3d.spl) · [Bridge](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/editor/engine_bridge.spl) |

### SDK and profile integration

| Area | What the pinned code shows | Consequence for design |
|---|---|---|
| Project CLI | new copies a repository-relative example or emits a no-op fallback. run invokes a relative bin/simple. test launches fixed repository-relative 2D specs, several now under an engine subdirectory. | Test the installed executable from an empty directory. Resolve its own runtime, bundle templates, discover project tests, and propagate diagnostics for failed writes or launches. [Scaffold](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/app/game/new.spl) · [Run](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/app/game/run.spl) · [Test](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/app/game/test.spl) |
| Multiplayer | game_net contains input buffering, prediction, reconciliation, interpolation, interest management, loopback and UDP modules. | Exercise these through a two-player starter before promising multiplayer as a framework feature. [Network library](https://github.com/ormastes/simple/tree/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_sync_mut/game_net) |
| Library ownership | Selected nogc_async_mut entry points for the 2D runner, 3D engine, and prefabs currently re-export nogc_sync_mut implementations. | If the no-GC async profile is to own game logic, move one tested owner at a time. Keep stable exports for existing callers and check import direction after each move. [Runner facade](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_async_mut/game2d/app/run.spl) · [Engine facade](https://github.com/ormastes/simple/blob/26a5d1f480f3746cb6360a6e0b668bc5db5b7941/src/lib/nogc_async_mut/engine/core/engine3d.spl) |

## Roblox API crosswalk

Roblox combines parts, characters, input, and an editable scene into a game that plays as soon as it opens. Its engine simulates a 3D world. For Simple's native 2D games, preserve the same *author tasks* using sprites, tiles, orthographic cameras, and 2D collision. Roblox's on-screen UI is a reference for HUDs and menus. [Roblox templates](https://create.roblox.com/docs/experiences) · [Roblox data model](https://create.roblox.com/docs/projects/data-model)

| Author task | Concrete Roblox API | Design decision for Simple |
|---|---|---|
| Create, duplicate, remove | `Instance.new("Part")`, `Parent`, `Clone()`, `Destroy()` | Spawn a typed prefab into a scene in one call. Validate its components before publishing the handle. Scene teardown owns children and subscriptions. [Instance](https://create.roblox.com/docs/reference/engine/classes/Instance) |
| Place a solid and move a model | `Part.Size`, `BasePart.Anchored`, `BasePart.CanCollide`, `PVInstance:PivotTo(CFrame)` | A platform preset derives mesh and collider from one size. A prefab instance has a local transform and explicit parent. Use an atomic teleport operation to update a simulated body. [BasePart](https://create.roblox.com/docs/reference/engine/classes/BasePart) · [Pivots](https://create.roblox.com/docs/reference/engine/classes/PVInstance) |
| React to a pickup | `BasePart.Touched:Connect(fn)`, `TouchEnded`, connection `Disconnect()` | Raw contact is part-to-part. Offer a higher-level player-entered event with collider coalescing and scene-owned cleanup. Specify how spawning inside, teleporting, and removing an overlapping actor affect delivery. [BasePart](https://create.roblox.com/docs/reference/engine/classes/BasePart) · [Events](https://create.roblox.com/docs/scripting/events) |
| Add a character and checkpoint | `Humanoid:Move()`, `WalkSpeed`, `Jump`, `SpawnLocation`, `Player.RespawnLocation`, `Player.CharacterAdded` | Bundle movement, grounding, jump and animation selection. Track the player separately from the replaceable avatar so score and active checkpoint survive a fall. [Humanoid](https://create.roblox.com/docs/reference/engine/classes/Humanoid) · [Player](https://create.roblox.com/docs/reference/engine/classes/Player) |
| Follow a player | `Workspace.CurrentCamera`, `Camera.CameraSubject`, `Camera.CameraType`, `Camera.CFrame` | Install an orthographic follow camera for 2D and an orbit rig with obstruction recovery for 3D. Allow overrides at scene load. [Camera](https://create.roblox.com/docs/workspace/camera) |
| Map devices and interact | `InputContext`, `InputAction`, `InputBinding`, `ProximityPrompt.Triggered` | Bind keyboard, controller, and touch to typed move/jump/interact actions. Prompt picks the active device glyph. A menu context can consume a button before gameplay sees it. [Input Action System](https://create.roblox.com/docs/input/input-action-system) · [Prompts](https://create.roblox.com/docs/ui/proximity-prompts) |
| Query space and select content | `Workspace:Raycast(origin, direction, params)`, `RaycastResult`, `CollectionService:GetTagged()`, `GetInstanceAddedSignal()` | Offer dimension-specific casts with a hit/miss result. Resolve authored references at load. Bound camera casts by the intended distance and exclude the player. Expose optional tag queries for repeated content. [Raycasts](https://create.roblox.com/docs/workspace/raycasting) · [CollectionService](https://create.roblox.com/docs/reference/engine/classes/CollectionService) |
| Schedule gameplay | `RunService.PreSimulation`, `PostSimulation`, `PreRender` | Make input sampling, fixed-step changes, post-physics events and frame rendering explicit. A replay records fixed-tick input and gameplay effects. [RunService](https://create.roblox.com/docs/reference/engine/classes/RunService) |
| Put score, sound and animation on screen | `ScreenGui`, `TextLabel.Text`, `Sound:Play()`, `Animator:LoadAnimation()`, `AnimationTrack:Play()`, `TweenService:Create()` | Bind one HUD field to game state, play a named cue, and select a character animation state. Keep presentation independent of authoritative score updates. [UI](https://create.roblox.com/docs/ui/on-screen-containers) · [Sound](https://create.roblox.com/docs/reference/engine/classes/Sound) · [Animator](https://create.roblox.com/docs/reference/engine/classes/Animator) · [TweenService](https://create.roblox.com/docs/reference/engine/classes/TweenService) |
| Reuse and test content | Studio packages, Test Here, Server & Clients | Use versioned SDN prefab sources with instance overrides. Run project files, the editor preview, the deterministic replay, and the exported game through the same scene loader. [Packages](https://create.roblox.com/docs/projects/assets/packages) · [Studio testing](https://create.roblox.com/docs/studio/testing-modes) |
| Save and play together | `DataStoreService:GetDataStore()`, `UpdateAsync()`, `RemoteEvent:FireServer()`, `OnServerEvent` | Provide a versioned local save slot first. In network games the server validates player intents, commits shared pickups and owns persistence. Roblox data stores are a hosted facility with server-side in-game access. A Simple desktop save has different availability and ownership. [Data stores](https://create.roblox.com/docs/cloud-services/data-stores) · [Remote events](https://create.roblox.com/docs/scripting/events/remote) |

### Rust-style usability translated into Simple

Adopt semantic types for IDs, units and options that can be confused. Give the usual case one named constructor and put advanced choices in a named configuration value or builder. Surface recoverable asset and project errors as typed results with context. Use an optional result for an expected lookup miss. Explicitly scope subscriptions and resources to their world, so these lifetime guarantees work across supported Simple memory profiles. Rust's API Guidelines recommend newtypes, meaningful parameter types, and builders for complex values. Its book documents recoverable errors through `Result`. These are precedents for the public contract. The implementation can use Simple's existing type system. [Rust API Guidelines](https://rust-lang.github.io/api-guidelines/type-safety.html) · [Recoverable errors](https://doc.rust-lang.org/book/ch09-02-recoverable-errors-with-result.html)

## Public API to implement

The following is a proposed SDK contract. Method notation in the tables abbreviates Simple declarations. The 2D canvas API remains available. A creator can move from editing a template to adding a behavior, then to writing custom physics or rendering code one feature at a time.

### Shared author API

| Proposed owner | Calls or values | What has to be implemented |
|---|---|---|
| Project and game host | `Game2D.open(path) -> Result<Game2D, GameError>`, corresponding `Game3D.open`, `app.run() -> Result<(),GameError>` | Load the project, validate the startup scene, build a world and install its presets. Open the window on the owning thread. Return meaningful errors for schema, asset, provider or presentation failures. |
| Author events | `app.on_pickup(fn(Player,Pickup))`, `on_checkpoint(fn(Player,Checkpoint))`, `on_goal(fn(Player,Goal))` | A registration made before run replaces the corresponding template rule for this app. A second registration records a setup error. Because registration returns no result, `app.run()` reports that error before the first tick. Give audiovisual observers a separate read-only post-commit channel. |
| Player and progress | `pickup.claim(player) -> bool`, `player.score.add(points)`, `player.score.value() -> Points`, `player.checkpoints.activate(mark) -> bool`, `player.finish(goal)` | Claims, score changes, checkpoint activation and finish are staged together in the callback. Claims fail harmlessly on repeats. A life belongs to the avatar. The player owns level progress across respawns. |
| Common input | `Actions.move() -> Axis2`, `pressed(Jump) -> bool`, `held(Interact) -> bool`, `InputContext.Gameplay`, `InputContext.Menu` | Define the logical action map once in the project. Profiles translate physical key codes, gamepad axes and touch controls into tick-indexed actions. Consume a press edge once even if a rendered frame spans several simulation ticks. |
| Scene and prefabs | `scene.spawn(prefab, placement) -> Result<Handle<T>,SpawnError>`, `scene.require(id) -> Result<Handle<T>,SceneError>`, `scene.despawn(handle) -> Result<(),HandleError>` | Infer the object type from a typed prefab or reference. Match objects by persistent ID, including after an editor rename. Validate world, kind and generation. Keep structural changes queued during dispatch. During a callback, spawn returns a reserved handle. The instance becomes visible to other code on commit. Rollback invalidates the reservation before any slot can be reused. |
| HUD and feedback | Score, lives, checkpoint and finish bindings in SDN; `audio.play(cue) -> Result<Voice,AudioError>`; `hud.show(message, duration)` | HUD subscribes to committed progress. Immutable cue assets can be shared, voices are owned by a world. A failed optional cue leaves the collected item and score intact. |
| Assets | `assets.require(ImageKey) -> Result<Handle<Image>,AssetError>`; corresponding sound, model and clip keys; async preload group at scene load | Resolve typed IDs to decoded content and provider resources. Include asset path, expected type and provider in errors. Required starter assets fail startup visibly. Optional cosmetics can declare an explicit fallback. |
| Persistence | `SaveSlot.load() -> Result<LoadOutcome,SaveError>`, `SaveSlot.commit(snapshot) -> Result<(),SaveError>` on I/O task | Serialize schema version, scene ID, checkpoint ID, per-player progress and collected authored IDs. Use atomic replacement locally. Return `NewGame` for an absent slot and `Loaded(SaveState)` for a valid one. Report a corrupt or unsupported version as a typed error. Repeated saves carry revisions so an older completion cannot overwrite newer state. |
| Test host | `GameTest.open(project)`, `step(action_frame)`, `advance(ticks)`, `snapshot()`, `capture()` | Drive the same scene, physics, event dispatch and progress code as live play. The harness controls clock, actions, seed and render resolution. A snapshot returns semantic state. Image checks cover visible effects. |
| Optional multiplayer | `Session.host(config)`, `Session.join(endpoint)`, typed input messages, replicated score and checkpoint views | Server validates movement and claims, owns score and saves. Local and hosted sessions run the same game rules. Use existing game_net loopback for tests before shipping a transport. |

### 2D and 3D authoring surfaces

| Task | 2D proposal | 3D proposal | First implementation and test |
|---|---|---|---|
| Place visible geometry | `Platform2D.rect(Size2)`, `Sprite2D.from_image(ImageKey)` | `Part3D.box(Size3)`, `Part3D.sphere(Radius)`, `Model3D.from_asset(ModelKey)` | Positive full dimensions, defined pivot, stable material defaults. One geometry recipe creates both display geometry and collider where the preset promises a solid. Test half-extents conversion with an asymmetric platform. |
| Spawn and movement | `Player2D.platformer()`, later `Player2D.top_down()`, `Spawn2D` | `Character3D.third_person()`, `Spawn3D` | Bind Move/Jump, choose an initial spawn, create body, and expose grounded state. In 3D use a swept capsule, slope/step rules and moving-platform support. |
| Camera | `Camera2D.follow(player)`, `with_bounds(Rect2)` | `CameraRig3D.follow(player)`, `with_distance(Distance)`, `with_pitch_limits(AngleRange)` | Follow an interpolated render pose. Clamp orthographic view to level bounds. In 3D sweep toward desired eye, exclude avatar and triggers, move inward immediately and recover outward smoothly. |
| Triggers and interactions | `Trigger2D.rect(Size2)`, `circle(Radius)` | `Trigger3D.box(Size3)`, `sphere(Radius)` | Filters distinguish player, world and sensor. Add pickup, checkpoint, hazard, goal and interact-prompt prefabs. Share rules with the 3D/2D counterpart. |
| World query | `world.raycast(Ray2, Filter) -> Hit2?` | `world.raycast(Ray3, Filter) -> Hit3?`, `sweep_capsule(Capsule, Motion3, Filter)` | Hit carries typed handle, point, surface normal and distance. A miss is ordinary. Reject invalid query configuration when constructing the query. Test starting inside, edge grazing and sorted nearest-hit selection. |
| Level assets and animation | `TileLayer.from_tileset(TileSetKey)`, sprite clip/state bindings | Prefab model import, `Animator.play(ClipKey)`, idle/walk/jump state bindings | Decode one tileset and a textured mesh first. Add one rigged GLB with a known animation. Preserve instance overrides on reimport. |
| Custom rendering | Existing Canvas plus optional world draw hook | Mesh/material submission and optional render hook | Custom drawing is opt-in. Preserve the simple physics demo and Rollball image oracles while exercising the public host on each supported provider. |

Types such as `Size3`, `Distance`, `Points` and `Handle<T>` describe proposed public semantics. Reuse existing engine units and implement thin boundary types only where there is an actual ambiguity. Let expected parameter types accept checked literal values in source or SDN. Completion should suggest a small set of presets from `Game2D` or `Game3D`. Avoid requiring an application-wide builder, a generic parameter on every callback, or knowledge of the solver's storage layout.

### Ownership and usage in Simple

| Situation | Author sees | Runtime guarantee |
|---|---|---|
| Required level reference is missing | A typed startup error naming file, object and field | A world with missing required references is never published. |
| Ray hits empty space | Optional hit | Normal control flow. No special integer means “miss.” |
| Avatar changes after a fall | Callback receives a scene-scoped `Player` with stable progress | The old avatar handle expires. Reusing its slot cannot move the new avatar through an old handle. |
| Script wants to act later | Store a typed handle or queue a typed command | A callback's mutable view cannot cross an await. A later action resolves world and generation again. If a compiler profile cannot enforce that lifetime, pass a short-lived checked token and diagnose use after expiry. |
| Several systems observe a pickup | One mutating rule, read-only notifications after commit | Validate participants, reserve the claim, stage score and removal, then commit once. A failed validation at commit discards the staged effects of that callback. Starter handlers return unit. The engine reports validation failures with the handler and object IDs. Reentrant world edits wait for the next safe boundary. |
| Creator adds their first mechanic | Duplicate a built-in prefab or supply one ordinary Simple function | Default behavior, editor binding, and source registration use the same checked signature. No new parser extension is required. |

**Example using the proposed API.** This is the full gameplay decision for a coin worth one point. The registered pickup handler receives contacts already resolved to a player. Placing a second coin uses the same function.

```simple
use std.game.{Player, Pickup}

fn collect_coin(player: Player, pickup: Pickup):
    if pickup.claim(player):
        player.score.add(1)
```

**Current low-level equivalent of a 3D platform, on the physics side.** The following calls follow Rollball's current types. A renderable platform also needs a visual node or explicit mesh submission. The proposed prefab eliminates this duplicate setup, including the half-size conversion.

```simple
val config = default_physics_config_3d()
var world = PhysicsWorld3D.create(config)
val floor = NodeId(raw: 0)
world.add_static_body(floor, 0.0, 0.0, 0.0)
world.add_box_collider(floor, 12.0, 0.5, 4.0)
```

### One platform, three authoring paths

A Roblox creator can insert a Part in Studio or write the following Luau. In this example the part's size drives the visible primitive and its collision shape. The values use Roblox's own world units. [Part](https://create.roblox.com/docs/reference/engine/classes/Part) · [BasePart](https://create.roblox.com/docs/reference/engine/classes/BasePart)

```lua
local platform = Instance.new("Part")
platform.Name = "Rest Deck"
platform.Size = Vector3.new(5, 1, 3)
platform.Anchored = true
platform.Position = Vector3.new(0, 0.25, -9)
platform.Parent = workspace
```

The proposed Simple code-first form uses a typed recipe. A gameplay author who already holds a 3D scene can construct the same object without adding a new SDN file. This example adds a static-box preset, gives it a stable authored ID and returns a typed handle. The size constructor checks positive, finite dimensions. The scene validates uniqueness and rolls back a partially created platform on failure. `SpawnError` includes the invalid-size case so the first error can propagate from this helper.

```simple
use std.game.{Handle, ObjectId, SpawnError}
use std.game3d.{Platform3D, Scene3D, Size3, Placement3}

fn add_rest_deck(scene: Scene3D) -> Result<Handle<Platform3D>, SpawnError>:
    val size = Size3.metres(5, 1, 3)?
    val platform = Platform3D.box(size)
    val placement = Placement3.at_metres(0, 0.25, -9).named(ObjectId.literal("rest_deck"))
    scene.spawn(platform, placement)
```

`Platform3D.box` is the named static-platform recipe built on the generic `Part3D.box` primitive. `ObjectId` here identifies an authored object within one scene. The loader qualifies it with the scene asset ID. The third path is to drag the same preset into the editor and edit its size in the inspector. All three values in the inspector, the SDN and the code-first recipe represent the full size. A beginner should only need the editor path. A procedural level generator can use the code path and receive the same diagnostics.

## Architecture and implementation boundaries

```mermaid
flowchart TD
    Edit["Editor and SDN"] --> Compile["Validate scene and prefab recipes"]
    Code["Typed Simple constructors"] --> Compile
    Compile --> World["Owned scene instance"]
    Input["Live or recorded actions"] --> Tick["Fixed simulation and game rules"]
    World --> Tick
    Tick --> Snap["Read-only scene snapshot"]
    Snap --> Present["2D or 3D renderer and HUD"]
    Tick --> Save["Committed progress and saves"]
```

**Example from author edit to runtime.** A designer changes the Sky Steps rest deck from 5 m to 7 m wide. The editor records one property change against `rest_deck`. The scene compiler validates the value, builds a 7 m mesh and sends 3.5 m half-width to the box-collider adapter. A test ray at 3.0 m from the center should switch from miss to hit, while one at 3.6 m must still miss. Save, reopen and export the scene. Run those same two queries in the packaged game. This checks units, serialization and provider integration in a single author story.

**Scene loader.** Parse using the existing SDN implementation and map into a versioned scene description. Resolve prefab, asset and behavior names once. Validate dimensionality, units, valid spawn point, supported collision shapes, duplicate IDs, circular references and required dependencies. Instantiate into a staging world in two passes, creating identities first and resolving cross-references second. Publish after required assets, physics shapes and callbacks are ready. A half-built level releases all staged resources. The editor and CLI report the same field paths.

**Runtime representation.** Keep the existing generational node stores. A runtime reference includes the world identity and node generation, with a typed facade for the promised component set. A persistent reference uses scene ID + authored object ID. Undo, respawn, reimport and save loading use those stable identities. Use a separate owned-instance relation for prefab teardown. The inspected 3D node destruction reparents children, so deleting one node cannot serve as a prefab unload operation. Remove owned components, bodies, subscriptions, queued callbacks and child instances in dependency order.

**Frame order.** Poll once per presentation frame. Map raw state to action frames, distribute edge transitions by tick, advance the authoritative simulation at the project fixed rate, gather contacts, resolve them to gameplay objects, run behaviors, and commit commands. Capture a read-only snapshot. Update camera and animation presentation from that snapshot and render. Cap catch-up work per frame and expose lag counters. Replay consumes recorded tick inputs without wall-clock-dependent tick dropping. Never advance both the editor clock and the game clock for the same world.

**Contact identity.** Maintain overlap counts per player and trigger. Emit entered on 0→1 and exited on 1→0. An initial overlap emits one entered event at the first completed tick. Teleport applies the old exits and new enters at the next simulation boundary. Unloading a world cancels pending callbacks. Sort simultaneous candidates by stable simulation tick, authored trigger and player ID. Dispatch checkpoint/pickup changes before goals in the same tick. A finish volume whose condition changes while occupied is re-evaluated on progress updates so an author cannot create a permanently missed finish. Backend events carry body indices; translate them before recycling a body slot.

**3D collision.** Choose the host's current physics world as the default implementation and retain its buffered events. Implement a filtered sweep and sensor overlap interface there, porting tested geometry routines from the alternate implementation where their supported pairs match. Require capsule–box including rotated ramps, capsule–plane and moving kinematic platforms. Validate depenetration when loading inside geometry, stable standing at edges, slope thresholds, maximum step height and jump clearance. Carry a standing character by the support's transform delta, then apply player motion. Sweep the camera separately. A world config selects exactly one physics provider for authoritative state.

**Rendering and media.** Let the gameplay host publish poses, visible mesh/sprite handles, materials, lights and camera. The rendering adapter owns provider-specific uploads, culling and batching. Measure CPU/GPU time separately. Decode content asynchronously, share immutable decoded assets, and apply swaps on frame boundaries. Resolve a missing required texture at load time. Retain a CPU image path for stable pixel checks and use tolerant region checks on real GPUs. For sound, test decoded PCM, volume, mix completion and an actual output provider separately.

**Library profiles.** Put new shared contracts and units in common pure modules and the authoritative implementation in `nogc_async_mut`. Keep facade forwards for existing imports in all supported profiles. For each existing reverse forward, move the body with its tests, switch the old owner to forward to the new one, and verify the import graph has no cycle. Keep I/O asynchronous at boundaries and the fixed-step mutation synchronous within its owned world. An importer, optional multiplayer library, editor, and GPU providers should each have a distinct link boundary so a tiny 2D game can ship without them.

**Editor and export.** Store changes as versioned edits against authored IDs. A gizmo drag previews many transforms but commits one undo operation. Play Here materializes an isolated instance with the same content hash. Export resolves the dependency closure of scenes, prefabs, scripts and assets, adds the selected providers, and emits a manifest with content hashes. Validate by moving the project aside and launching the exported directory under a clean account. Rebuild a changed prefab and confirm unrelated asset hashes are stable.

**Diagnostics that matter to a creator.** If `goal.requires_checkpoint` refers to a deleted object, select the goal and highlight that field. If the collider is larger than the displayed platform, show authored full size and computed physics half extents in the inspector. If a 3D backend cannot run a required query or import a GLB feature, fail before spawning the character and name the missing capability. Route all three through CLI, editor and LSP using the same structured error.

## Example games

Each project below includes all four authored files. Copy the four listings under the indicated project directory to reconstruct the proposed SDK fixture. Required assets are built-in primitives. Use these same project files as public regression fixtures when the SDK entry points land.

**Verification performed.** A previously tested browser implementation used the Simple fixtures’ platform dimensions and object positions. Headless Chromium loaded it as a local file, rendered both games, processed keyboard and emulated touch input, and ran scripted completions in desktop and mobile viewports. The 2D route collected three coins; the 3D route activated the checkpoint. A separate simulation exercised locked goals, restart and checkpoint respawn. This verifies the browser implementation. Running these projects on Simple is a native SDK release gate.

### Coin Garden · 2D

**Play.** Move and jump across four platforms, collect three unique coins, and reach the gate. The midway checkpoint preserves score across a fall. Entering with two coins keeps play active. The source below contains all three rule overrides and the game host setup. Rendering, action maps and contact bookkeeping belong to the template.

**Project directory** · `coin_garden_2d/`

**`src/main.spl`**

```simple
use std.game.{GameError, Player, Pickup, Checkpoint, Goal}
use std.game2d.{Game2D}

fn collect_coin(player: Player, coin: Pickup):
    if coin.claim(player):
        player.score.add(1)

fn record_checkpoint(player: Player, mark: Checkpoint):
    val _ = player.checkpoints.activate(mark)

fn finish_course(player: Player, goal: Goal):
    if player.score.value() >= 3:
        player.finish(goal)

fn start_game() -> Result<(), GameError>:
    var app = Game2D.open("data/game.sdn")?
    app.on_pickup(collect_coin)
    app.on_checkpoint(record_checkpoint)
    app.on_goal(finish_course)
    app.run()


fn main() -> i64:
    match start_game():
        case Ok(_):
            return 0
        case Err(err):
            print "{err}"
            return 1
```

**`simple.toml`**

```toml
[package]
name = "coin_garden_2d"
version = "0.1.0"

[entry]
main = "src/main.spl"
```

**`data/game.sdn`**

```sdn
game:
  schema_version: 1
  title: "Coin Garden"
  dimension: 2
  startup_scene: "data/course.sdn"
  fixed_step_hz: 60
  input_preset: "platformer"
  player_preset: "platformer"
  camera_preset: "side_follow"
  hud_preset: "score_goal"
  fall_below: -5.0
```

**`data/course.sdn`**

```sdn
scene:
  schema_version: 1
  objects:
    meadow: { prefab: "Platform2D", position: [0.0, -0.5], size: [8.0, 1.0] }
    ledge: { prefab: "Platform2D", position: [6.0, 0.0], size: [2.0, 1.0] }
    garden: { prefab: "Platform2D", position: [11.0, 0.25], size: [6.0, 1.0] }
    finish_bank: { prefab: "Platform2D", position: [17.0, -0.5], size: [4.0, 1.0] }
    start: { prefab: "Spawn2D", position: [-2.0, 0.1] }
    coin_1: { prefab: "Pickup2D", position: [1.0, 0.8] }
    coin_2: { prefab: "Pickup2D", position: [6.0, 1.3] }
    coin_3: { prefab: "Pickup2D", position: [12.0, 1.55] }
    midway: { prefab: "Checkpoint2D", position: [10.0, 0.8] }
    gate: { prefab: "Goal2D", position: [17.0, 0.1] }
```

**Creator edit.** Duplicate a coin in the SDN object map with a fresh object ID and change its position. To require four coins, change the comparison in finish_course to 4. For larger games, a typed objective with a target count would let a level designer change that requirement independently of code.

### Sky Steps · 3D

**Play.** Jump between five elevated platforms, touch the midway flag and enter the finish. Falling restores the most recent spawn. The finish prefab points at the authored checkpoint ID. The loader verifies its type and the game dispatches eligible finish entries to the callback.

**Project directory** · `sky_steps_3d/`

**`src/main.spl`**

```simple
use std.game.{GameError, Player, Checkpoint, Goal}
use std.game3d.{Game3D}

fn record_checkpoint(player: Player, mark: Checkpoint):
    val _ = player.checkpoints.activate(mark)

fn finish_course(player: Player, goal: Goal):
    # Scene validation binds the goal's required checkpoint to its typed ID.
    # The runtime dispatches eligible entries to this replacement handler.
    player.finish(goal)

fn start_game() -> Result<(), GameError>:
    var app = Game3D.open("data/game.sdn")?
    app.on_checkpoint(record_checkpoint)
    app.on_goal(finish_course)
    app.run()


fn main() -> i64:
    match start_game():
        case Ok(_):
            return 0
        case Err(err):
            print "{err}"
            return 1
```

**`simple.toml`**

```toml
[package]
name = "sky_steps_3d"
version = "0.1.0"

[entry]
main = "src/main.spl"
```

**`data/game.sdn`**

```sdn
game:
  schema_version: 1
  title: "Sky Steps"
  dimension: 3
  startup_scene: "data/course.sdn"
  fixed_step_hz: 60
  input_preset: "third_person"
  player_preset: "third_person"
  camera_preset: "third_person_orbit"
  hud_preset: "checkpoint_goal"
  fall_below: -5.0
```

**`data/course.sdn`**

```sdn
scene:
  schema_version: 1
  objects:
    start_deck: { prefab: "Platform3D", position: [0.0, -0.5, 0.0], size: [6.0, 1.0, 5.0] }
    first_step: { prefab: "Platform3D", position: [1.0, 0.0, -5.0], size: [3.0, 1.0, 3.0] }
    rest_deck: { prefab: "Platform3D", position: [0.0, 0.25, -9.0], size: [5.0, 1.0, 3.0] }
    left_step: { prefab: "Platform3D", position: [-2.0, 0.5, -13.0], size: [3.0, 1.0, 3.0] }
    goal_deck: { prefab: "Platform3D", position: [0.0, 0.0, -17.0], size: [5.0, 1.0, 3.0] }
    start: { prefab: "Spawn3D", position: [0.0, 0.1, 0.0] }
    midway: { prefab: "Checkpoint3D", position: [0.0, 0.8, -9.0] }
    finish: { prefab: "Goal3D", position: [0.0, 0.55, -17.0], requires_checkpoint: "midway" }
```

A designer can widen the middle platform by changing the first number in the `rest_deck.size` field. Its visible mesh and collider must both follow that edit.

The object-map keys are persistent IDs. The editor stores a display label separately. Position is in metres, positive Y is up, forward in 3D is negative Z. The size array contains full extents. A 5 m platform spans 2.5 m on either side of its center. Spawn and checkpoint markers represent the avatar's feet. The starter supplies visible primitives, camera and action bindings with no external assets.

| File | Contract |
|---|---|
| `simple.toml` | Declares the package and `src/main.spl` as its entry point. |
| `src/main.spl` | Opens the game, registers optional rule overrides, runs it and turns a startup/runtime error into a nonzero exit status. |
| `data/game.sdn` | Declares dimension, startup scene, simulation rate, input, character, camera and HUD presets, and fall threshold. |
| `data/course.sdn` | Defines stable object IDs, typed prefab names, dimension-correct transforms, full sizes and references. Built-in primitive prefabs ship with the SDK. |

Proposed installed workflow:

```sh
simple game new sky-steps --template obstacle-course-3d
cd sky-steps
simple game run
simple game test --headless
simple game export --target desktop
```

For Coin Garden the template name is `platformer-2d`. An author's very first edit is to move one platform. A second edit adds a coin or checkpoint. Creating an original game then becomes a sequence of these edits and small gameplay rules.

## Implementation backlog and release gates

Implement in vertical slices. Each row ends with something an author can run. Paths below are relative to the repository. New library locations describe proposed ownership, and should follow the repository's module/export conventions.

| Order | Code owner or integration point | Increment | Evidence before enabling by default |
|---|---|---|---|
| 0. Baseline and SDK CLI | `src/app/game/{new,run,test,inspect}.spl`, packaged resources | Add dimension/template selection, install templates as resources, read entry from manifest, resolve the launching executable, discover project tests, forward exit status and diagnostics. Stage project files before publishing success. Keep existing command forms. | Run inside and outside the source tree, including a path with spaces. Reject a nonempty destination without modifying it. Intentionally introduce a failed project test and verify process exit and test name. |
| 1. Real 2D run loop | `game2d/app/run`, `loop/driver`, backend, input snapshot | Extract a world-owned step driver. Windowed adapter opens, polls, steps, presents, releases handles and exits on close. Add explicit frame budget to the headless host. Consolidate physical-to-logical key translation and per-world input. | Hold/release movement, minimize/restore and close in an installed build. Two concurrent previews receive independent inputs. Compare repeated 120-tick replays with different presentation rates. |
| 2. Shared scene and first complete 2D game | `engine/scene/{prefab,node}`, proposed `game/scene`, `game/rules`, `game2d` adapters | Implement checked prefab recipe + stable IDs, four core progress operations, platformer motor, score HUD and collision/shown geometry ownership. Package Coin Garden. Resolve one real PNG and one audio cue through existing providers. | Play from title to finish, refuse an early finish, respawn without rescoring. Detect a bad SDN field before world publication. Verify decoded pixel dimensions and recorded sound samples. |
| 3. First complete 3D game | `engine/core/{engine3d,game_loop3d}`, `engine/physics/world3d`, `engine/render`, proposed `game3d` host | Build the 3D platform recipe and scoped object-event translation. Add the shape pairs, character sweeps, movement and camera needed by Sky Steps. Integrate exactly one authoritative world and the same progress service as 2D. | Finish Sky Steps using real actions. Stand on, step onto, and ride a platform. Jump under a ceiling. Pan against a wall, fall and respawn. Verify the same checkpoint rule through live and headless hosts. |
| 4. Authoring loop and assets | `editor/{engine_bridge,viewport3d,gizmo3d,panels}`, `engine/resource`, shared SDN schema | Bind hierarchy, inspector, drag/duplicate/snap, gizmo, undo, Play Here and asset reimport to one schema. Implement a documented static GLB subset, then one character skin/clip path. Add readable capability failures. | Edit a platform's size once and test its visual edge and collider edge. Save/reopen/reimport with stable overrides. Stop preview and compare the authored content hash. |
| 5. Distributable desktop SDK | Game CLI export plus engine build/asset pipeline | Add `game export --target desktop` and capability reporting; package only used providers/assets. Migrate old exports with compatibility checks. Use Linux x86-64 with the CPU renderer and windowed presentation as the proposed first CI target. Add a GPU provider and additional desktop OSes as their installed-package tests pass. | Move project aside, launch exported game on a clean host, collect a coin, save/restart and finish. Verify a required missing provider causes an actionable error. |
| 6. Network extension and scale | `game_net/{input_buffer,reconciler,interest,loopback,udp_transport}`, game host | Add optional authoritative session service and editor two-client runner. Record bandwidth, frame time, allocation and load-time baselines. Integrate mobile touch and web builds only as each provider passes its capability suite. | Two clients claim the same coin under latency; exactly one receives the shared award. Disconnect/rejoin and verify durable progress. Cover networked games with the same gameplay tests used offline. |

### SSPEC and measurable acceptance

Maintain one acceptance spec per author story. Trace each spec to the public entry point it exercises. A private solver unit test and a public starter playthrough answer different questions.

| Suggested spec | Input and observation |
|---|---|
| Installed project CLI | New project from an unrelated working directory. A real project test fails and appears in the command output. Export launches from a clean directory. |
| Asset and canvas | Load a known 2×3 image, render at a nonzero angle, verify colored corner positions. Reject a corrupt file with its path. Capture PCM after playing a short cue. |
| Input across devices | Record equivalent jump actions from keyboard, controller, and touch. Feed identical tick actions through both hosts and compare apex height, landing tick and score. |
| Prefab validity and lifetime | Reject a missing prefab dependency and cyclic parent graph. Unload while a callback is queued, reuse its node slot, and verify it cannot receive the old event. Reopen the level and check subscriptions return to baseline. |
| Coin Garden | Cross the same coin with two colliders, fall after claiming, and return. Check score is exactly one. Reach goal with two coins, remain active; enter again with three and finish once. |
| Sky Steps | Start over a box, cross staggered platforms, activate midway, fall and respawn. Enter the finish before midway and verify it remains locked. Resize a platform and probe the physical and visible edge. |
| Simulation and editor parity | Replay identical tick input on CLI and Play Here with the same scene hash. Compare authoritative checkpoints at chosen ticks. Compare selected image regions against an allowed tolerance. |
| Load, save, migration | Interrupt a save between temporary write and replace. Load the previous complete slot. Enforce monotonic revisions. Rename display labels and verify saved IDs still resolve. Offer a project migration if authored IDs themselves change. |
| Profile closure | Compile a small client against each supported public profile and compile a mixed-dimension negative example. Detect reverse profile edges and dependencies on the editor/network from the minimal game. |
| Performance | Named machine, provider and resolution; warm up, record p50/p95/p99 simulation and render time, allocations per tick, load time and peak RSS. Use a repeated-platform scene and one animated character; publish the baseline before setting platform-specific budgets. |

Proposed usability targets: five minutes from a fresh installation to controllable play, two minutes to add and test a checkpoint, and fifteen minutes to export a desktop game. Record novice task completion and time spent fixing setup or searching docs. These are design targets, not measurements.

### Native acceptance example

Use the installed project and the public test host for this scenario. The harness records its inputs by fixed tick and emits the first mismatching tick on failure.

| Step | Action | Expected observation |
|---|---|---|
| Given | Open Coin Garden with the initial seed and no saved slot. | One player at `start`, score 0, three available pickups. |
| When | Move through `coin_1` and stay in contact for two more steps. | Exactly one successful claim. Score 1. The coin is hidden and its sensor disabled. |
| When | Activate `midway`, fall below −5 m and return to the former coin position. | Spawn at `midway` with cleared velocity. Score remains 1 and the coin remains claimed. |
| When | Reach the gate with two coins, then collect the third and enter again. | The first entry leaves play active. The second commits victory exactly once. |
| Then | Run the recorded actions through the live host at another presentation rate. | Same claim IDs, score, active checkpoint and terminal simulation tick. |

### Migration and sequencing decision

Preserve existing seed examples and public package imports as compatibility fixtures. Mark new APIs supported only after the installed example, headless spec and at least one real provider pass. This lets advanced users keep the low-level interfaces while new authors start with a complete game.
