# Simple Game SDK benchmark and coverage audit

20 December 2026 KST · 80 published reference games across eight planned categories

## Verdict

**The eight-game lineup is sufficient for first-release SDK qualification once six missing API contracts and eight category-specific exercises are added.** It already exercises windowed 2D/3D, the software and GPU routes, event ownership, replay, editor, and multiplayer. Its earlier descriptions were too thin to qualify traversal feel, layered navigation, encounter behavior, puzzle rule separation, race systems, and sustained dense play. Keep all eight games. Add the exercises below to them, then require shipped-game acceptance evidence for the expanded requirements.

The 10 titles per category are a curated top-reference shortlist. Selection emphasizes recognized examples and features that distinguish each lane, including adjacent genres where useful. This is a design-coverage audit, without a common sales or review ranking across these custom categories. The benchmark reviews publisher, developer, and storefront materials. It includes proposed fixtures, without direct playtesting or timing of the 80 games. As a cross-check on the prominent-platformer selection, see [PC Gamer’s platformer shortlist](https://www.pcgamer.com/best-platformers/).

## What to add to the SDK

| Requirement | Missing contract to add | Minimum acceptance owners |
|---|---|---|
| A19 · Movement feel and assists | Typed avatar/controller tuning, jump buffering, coyote time, acceleration/deceleration, camera look-ahead, fast retries and an assist preset. Keep timing windows in simulation ticks. | G1 and G4. Measure the first accepted jump tick and checkpoint reset. Run with assist, keyboard, controller and touch where supported. |
| A20 · Traversal and progression graph | Versioned rooms/checkpoints, revisitable gates, height-aware navigation, explicit occlusion and interaction masks, and a small persisted objective graph. | G1, G2 and G4. Test two reachable routes, two stacked floors, room exit/re-entry and saved gate state. |
| A21 · Encounters and dense populations | Seedable encounter phases, typed target state, abstract hits, telegraphs, bounded entity/pool lifecycle, wave scheduling, and limited run upgrades. Separate gameplay events from cosmetic budgets. | G3 and G8. Verify timing, scoring, no-hit/blocked outcomes, and deterministic seeds under load and device recovery. |
| A22 · Puzzle simulation and editing | Typed graph commands, validity/preview, atomic edits, step/run/pause and undo/redo. Keep author history separate from runtime world history and persist a versioned solution/replay. | G5. Reject invalid connections, cancel without commit, undo across mode changes, and replay the solution from a clean load. |
| A23 · Vehicle and race systems | Typed vehicle controller, grip/assist presets, grounded/airborne state, ordered gate/lap timing, track reset, revisioned ghosts, and local view assignment. | G6. Validate a missed gate, duplicate crossing, track-invalid ghost and two local view/controller mappings. |
| A24 · Shared-session cooperation and recovery | Lobby/readiness, player/role/device binding, shared objective and winning outcome, input sequence contract, explicit disconnect/reconnect/resync and practice/assist path. | G7, with G6 for local view separation. Fault-inject loss, delay, reorder and role swaps. Exercise local play, seeded loopback, and LAN separately. |

Minimum scope is one finishable level with a clear teach–practice–mastery sequence per game, one secondary route or difficulty variant where applicable, restart/retry, audio and visual feedback, device hints and accessible scaling. A short mandatory level can establish engine correctness. The benchmark adds targeted cases using the same APIs. Large content catalogs, ranked matchmaking, live-service programs, massive worlds, and exact parity with reference games are outside first-release qualification.

## 80 references and feature exercises

### G1 · Right-scrolling 2D platformers

Responsive traversal, varied level rhythm, recoverable mistakes and optional mastery. Build an irrigation terrace with a movable water lift. Valve state alters traversal, so the short route and optional upper route use original mechanics and geometry.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Super Mario Bros. Wonder | Level events and accessible co-play | Trigger an original water-level change and continue on a reachable route. | [Game page](https://play.nintendo.com/news-tips/game-releases/super-mario-bros-wonder-available-now/) |
| Celeste | Precision movement and fast retries | Verify jump buffering, coyote time, variable-height jump and checkpoint reset from a recorded edge sequence. | [Game page](https://store.steampowered.com/app/504230/Celeste/) |
| Hollow Knight | Connectivity and ability-gated routes | Use an optional maintenance passage unlocked by a fixture-specific ability flag. | [Game page](https://store.steampowered.com/app/367520/Hollow_Knight/) |
| Ori and the Will of the Wisps | Chained traversal and visual readability | Chain a swing fixture and moving lift while the camera maintains landing visibility. | [Game page](https://www.xbox.com/ko-KR/games/ori-will-of-the-wisps) |
| Rayman Legends | Animations, flowing obstacle sequences and local play | Synchronize moving obstacles to an original accessibility-friendly cue cadence. | [Game page](https://www.ubisoft.com/en-gb/games/rayman-legends) |
| Donkey Kong Country: Tropical Freeze | Moving-stage variety and assisted play | Verify a moving platform carries the avatar in normal and assist modes. | [Game page](https://www.nintendo.com/en-gb/games/oms/dkc-tf/on_switch.html) |
| Shovel Knight: Treasure Trove | Distinct move sets and stage challenges | Swap a typed movement profile on restart and preserve compatible scene triggers. | [Game page](https://www.yachtclubgames.com/press/shovel-knight-treasure-trove/) |
| Sonic Mania | Momentum, branching routes and camera look-ahead | Use fast and cautious routes across the same streaming boundary without tunneling or camera jumps. | [Game page](https://www.nintendo.com/us/store/products/sonic-mania-switch/) |
| The Messenger | Ability-led traversal and revisitable areas | Unlock a return route and verify scene transitions carry the correct input and progress state. | [Game page](https://themessengergame.com/) |
| Super Meat Boy | Precision hazards and retry loops | Fail repeatedly in an original hazard room and verify repeatable reset state and latency. | [Game page](https://www.nintendo.com/us/store/products/super-meat-boy-switch/) |

### G2 · Top-down 3D and 2.5D adventure

Readability where art, occlusion, walkable height and interaction graphs disagree. Build a municipal lantern-repair route over two stacked levels. Reroute light through switches and deliver a mechanical tool to a workshop. Layout, props, characters and presentation are original.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Tunic | Isometric exploration and hidden connections | Use a two-level courtyard with one optional route visible from a different angle. | [Game page](https://finji.co/games/tunic/) |
| Death's Door | Isometric navigation and readable encounters | Reveal foreground blockers when they obscure the actor and keep interaction selection consistent. | [Game page](https://www.playdeathsdoor.com/) |
| The Legend of Zelda: Link’s Awakening | Top-down rooms, tools and linked puzzles | Carry one repair tool through a room transition and open a state-checked service gate. | [Game page](https://zelda.nintendo.com/links-awakening/) |
| The Legend of Zelda: Echoes of Wisdom | Objects used as puzzle tools | A typed movable crate changes 3D navigation and triggers while retaining authored identity. | [Game page](https://www.nintendo.com/us/store/products/the-legend-of-zelda-echoes-of-wisdom-119253/) |
| Hades | Isometric rooms, transitions and readable effects | Run a timed original lantern event without effects covering the exit or its hit target. | [Game page](https://www.supergiantgames.com/blog/hades-faq/) |
| Diablo IV | Isometric crowds, progression and interaction prompts | Keep multiple interaction prompts stable under overlapping props and moving decorative actors. | [Game page](https://www.xbox.com/en-us/games/diablo-iv) |
| The Ascent | Layered isometric scenes and effects | Pick the appropriate floor under bridges, roof fades and particles at multiple DPI settings. | [Game page](https://store.steampowered.com/app/979690/The_Ascent/) |
| Darksiders Genesis | Top-down action and cooperative readability | Give a second local marker an independent highlight without changing the active target. | [Game page](https://www.nintendo.com/us/store/products/darksiders-genesis-switch/) |
| Cocoon | Linked world state and spatial puzzles | Toggle an original gate in one room, return by another route and verify state persists. | [Game page](https://annapurnainteractive.com/games/cocoon) |
| Path of Exile | Build/state persistence and dense scene feedback | Verify two saved tool configurations and distinct feedback when the view becomes busy. | [Game page](https://store.steampowered.com/app/238960/Path_of_Exile/?curator_clanid=42882080&l=english) |

### G3 · First-person 3D shooting

Stable camera feel, clear hit and miss feedback, goal logic, and predictable target behavior. Run a gallery of holographic geometric shapes. Light pulses charge a circuit and solve a timing route. Use fictional effects and original environments, markers and score rules.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| DOOM Eternal | Fast pacing and readable effect states | Check a moving target's readable active and inactive states while traversing an original gallery. | [Game page](https://www.xbox.com/en-US/games/doom-eternal) |
| Half-Life 2 | Object interaction and environment-driven objectives | Move a hologram blocker and verify both light-pulse hits and a route puzzle respond. | [Game page](https://www.half-life.com/en/halflife2) |
| Halo: Combat Evolved Anniversary | First-person campaign flow and controller feel | Measure controller dead zones, sensitivity and camera recentering on an original aim course. | [Game page](https://news.xbox.com/en-us/2020/03/03/halo-combat-evolved-anniversary-available-now-for-pc-with-the-master-chief-collection/) |
| Titanfall 2 | Movement-led first-person level flow | Traverse a practice room while maintaining view continuity and target visibility. | [Game page](https://www.ea.com/games/titanfall/titanfall-2) |
| Destiny 2 | Objective HUD and readable progression | Restore an objective marker on restart and complete a timed station with visible feedback. | [Game page](https://help.bungie.net/hc/en-us/articles/44229874536468--1-Getting-Started-with-Destiny-2) |
| Team Fortress 2 | Readable role and action feedback | Choose between two clearly signaled, fictional pulse behaviors and verify both input bindings. | [Game page](https://store.steampowered.com/app/440) |
| Deep Rock Galactic | Team objectives and in-world feedback | Use a configurable marker to guide a partner-observer to the same original target. | [Game page](https://store.steampowered.com/app/548430/DeepRockGalactic/) |
| SUPERHOT | Distinct feedback and time as a pacing device | Run an optional cue-paced training variant and verify rendering clocks preserve the fixed simulation rules. | [Game page](https://www.playstation.com/en-us/games/superhot/) |
| Quake | Fast first-person motion, arenas and low-latency feel | Replay rapid view changes and discrete pulse inputs at several presentation rates. | [Game page](https://store.steampowered.com/app/2310/Quake/) |
| Counter-Strike 2 | Clear round state and consistent input feedback | Gate scoring by the active round and match outcomes across input schedules and render backends. | [Game page](https://store.steampowered.com/app/730/COUNTERSTRIKE_2/) |

### G4 · Third-person 3D obstacle courses

Camera, movement, platform geometry, recoverability and optional mastery. Grow the existing starter into a floating maintenance scaffold with wind gates, a timed cargo platform and a camera-sensitive bridge. Add a forgiving route and a mastery route.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Super Mario Odyssey | Explorable spaces and optional collectibles | Check an optional high route and readable return path from a main checkpoint. | [Game page](https://supermario.nintendo.com/explore/) |
| Astro Bot | Readable 3D traversal and varied set pieces | Verify a platform sequence teaches, combines and then tests a single original interaction. | [Game page](https://www.teamasobi.com/games/astro-bot) |
| Ratchet & Clank: Rift Apart | Continuous presentation through scene changes | Switch between two original platform segments while async loads and camera pose stay coherent. | [Game page](https://www.playstation.com/en-us/games/ratchet-and-clank-rift-apart/) |
| Psychonauts 2 | Themed platform mechanics and navigational clarity | Use separate practice and advanced segments with distinct cues and accessible restart. | [Game page](https://www.doublefine.com/games/psychonauts-2?platform=all) |
| A Hat in Time | 3D movement with changing mission demands | Test the same obstacle with two declared goals and no duplicate callback registration. | [Game page](https://www.gog.com/en/game/a_hat_in_time?countryCode=US&currencyCode=USD) |
| Sackboy: A Big Adventure | Clear obstacles and co-play camera readability | Keep a local preview player marker in frame through pinch points and elevated paths. | [Game page](https://store.steampowered.com/app/1599660/Sackboy_A_Big_Adventure/) |
| Crash Bandicoot 4: It’s About Time | Precision jumps, timing and retries | Verify a landing on a moving platform at step and slope limits, then reset instantly. | [Game page](https://www.playstation.com/en-us/games/crash-bandicoot-4-its-about-time/) |
| New Super Lucky’s Tale | Accessible 3D controls and varied path styles | Switch a corridor from guided to free camera while keeping consistent movement directions. | [Game page](https://playfulstudios.com/new-super-luckys-tale/) |
| Spyro Reignited Trilogy | Collection routes and 3D navigation | Track one primary and one optional objective across level reload and camera obstruction. | [Game page](https://www.activision.com/games/spyro/spyro-reignited-trilogy) |
| Super Mario 3D World + Bowser’s Fury | Structured courses and free-roaming sections | Transition from a bounded scaffold to an open practice deck with reliable camera reset. | [Game page](https://supermario3dworld.nintendo.com/bowsers-fury/) |

### G5 · Native 2D puzzles, routing and builders

A clean editing transaction, readable validity, replayable solutions and bounded simulation. Players route inspection carts through an original workshop using one movable turntable, timed signal lights and a preview/commit switch. The route rules and puzzle layouts are independently authored.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Baba Is You | Rule clarity and reversible puzzle moves | Expose a typed puzzle rule outcome before commit and verify step-wise undo. | [Game page](https://store.steampowered.com/app/736260/Baba_Is_You/) |
| Patrick’s Parabox | Layered puzzle state and reversible moves | Use an original two-layer service board and verify undo across board transitions. | [Game page](https://www.patricksparabox.com/press/) |
| Sokobond | Local constraints and compact puzzle states | Reject a connection that violates a typed adjacency rule without mutating the board. | [Game page](https://www.sokobond.com/) |
| Railbound | Routing edits and ordered dispatch | Preview routes and show why an invalid crossing fails before any cart moves. | [Game page](https://www.nintendo.com/us/store/products/railbound-switch/) |
| Mini Metro | Readable graph edits under simulation | Pause a running network, reroute one branch and resume at a defined tick. | [Game page](https://dinopoloclub.com/press/mini-metro/) |
| Mini Motorways | Growing route demand and flow management | Seed a burst of new carts and verify backpressure and deterministic arrival order. | [Game page](https://dinopoloclub.com/press/mini-motorways/) |
| Opus Magnum | Build, execute, inspect and optimize | Step one simulation tick at a time and replay a saved, original solution. | [Game page](https://www.zachtronics.com/opus-magnum/) |
| shapez | Continuous graph/entity updates | Stress incremental updates after changing one connection in a larger fixture. | [Game page](https://store.steampowered.com/app/1318690/shapez/Shapez) |
| Bonfire Peaks | Spatial constraints from an adjacent puzzle style | Show an explicit invalid placement marker with transformed hit testing and recoverable undo. | [Game page](https://bonfirepeaks.com/press/) |
| A Monster’s Expedition | Discoverable routes spanning connected puzzles | Preserve board state across adjacent rooms and replay only puzzle commands. | [Game page](https://www.monsterexpedition.com/) |

### G6 · 3D arcade racing and time trials

Controllable vehicle motion, authoritative checkpoint timing, track recovery and per-view presentation. Race compact survey vehicles along a rail-guided storm-monitoring route. Gates measure independent timing sectors, and a ramp segment rewards smooth steering. Use original vehicles, track shapes, sounds and HUD.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Mario Kart 8 Deluxe | Local split-screen and driving assists | Verify independent controls and optional steering assistance with two local views. | [Game page](https://www.nintendo.com/en-gb/Games/Nintendo-Switch-games/Mario-Kart-8-Deluxe-1173281.html) |
| Forza Horizon 5 | Accessible car handling and varied driving events | Test two parameterized handling presets with the same timing gate contract. | [Game page](https://www.xbox.com/en-US/games/forza-horizon-5) |
| Trackmania | Time-trial timing and track challenges | Replay a ghost keyed to track revision and reject an out-of-order checkpoint. | [Game page](https://www.ubisoft.com/en-us/games/trackmania) |
| Burnout Paradise Remastered | High-speed readability and collisions | Cross thin trigger geometry at peak speed and recover after a collision. | [Game page](https://www.ea.com/games/burnout/burnout-paradise-remastered) |
| Need for Speed Hot Pursuit Remastered | Readable high-speed chase and race state | Keep race flags and camera feedback readable throughout the highest-speed sector. | [Game page](https://www.playstation.com/en-us/games/need-for-speed-hot-pursuit-remastered/) |
| Hot Wheels Unleashed 2: Turbocharged | Unusual ramps and fast track geometry | Use an original banked ramp to test grounded/airborne transitions and reset. | [Game page](https://hotwheelsunleashed.com/) |
| Crash Team Racing Nitro-Fueled | Drift/boost feel and time trials | Tune a distinct steering curve and measure exactly-once boost and ghost samples. | [Game page](https://blog.playstation.com/?p=207229) |
| Wreckfest | Vehicle contact and handling under collisions | Run two local vehicles into a soft track boundary and verify consistent recovery. | [Game page](https://store.steampowered.com/app/228380/Wreckfest/) |
| Sonic & All-Stars Racing Transformed | Handling variation by surface or vehicle mode | Switch grip on a marked original surface and preserve gate/lap timing state. | [Game page](https://store.steampowered.com/app/212480/Sonic__AllStars_Racing_Transformed/) |
| F-Zero GX | High-speed control and track legibility | Verify look-ahead, checkpoint readability and timing accuracy at a large speed delta. | [Game page](https://www.nintendo.com/en-gb/Games/Nintendo-GameCube/F-Zero-GX-267972.html) |

### G7 · 2D cooperative games

Understandable shared goals, per-player controls, social recovery and authority boundaries. Two technicians route a portable signal battery through a clockwork greenhouse. Either player can take either role, and alternating pressure plates change an original set of gate rules.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Overcooked! 2 | Shared tasks and local/online participation in a related perspective | Both players act on one original objective with visible ownership and exactly one commit. | [Game page](https://www.team17.com/games/overcooked-2) |
| Unravel Two | Two-player traversal and role cooperation | Two players jointly enable a gate while retaining independent movement and assist prompts. | [Game page](https://www.ea.com/games/unravel/unravel-two) |
| Cuphead | Two-player action with readable patterns | An original shared timed obstacle offers clear cues, restart and a recovery opportunity. | [Game page](https://studiomdhr.com/what-kind-of-game-is-cuphead/) |
| Lovers in a Dangerous Spacetime | Role switching in a common playfield | Swap task ownership mid-round without swapping player identity or input devices. | [Game page](https://www.loversinadangerousspacetime.com/) |
| Spelunky 2 | Cooperative play with seeded variation | Replay a generated original room seed with two action streams and matching objective outcome. | [Game page](https://www.mossmouth.com/spelunky2/) |
| Full Metal Furies | Role-specific contributions and team dependencies | Verify two distinct controls can be rebound, with either player completing either role. | [Game page](https://press.cellardoorgames.com/sheet.php?p=full_metal_furies) |
| Enter the Gungeon | Shared playfield action and co-op recovery | Preserve both players' visible state when one misses a checkpoint and rejoins. | [Game page](https://www.nintendo.com/us/store/products/enter-the-gungeon-switch/) |
| Teenage Mutant Ninja Turtles: Shredder’s Revenge | Multiple-player readability in busy 2D scenes | Resolve device assignments and on-screen markers when action and feedback overlap. | [Game page](https://tributegames.com/presskit/sheet.php?p=TMNT+Shredder%27s+Revenge) |
| Terraria | Shared progression and persistent world state | Reconnect after shared state changes and verify a versioned snapshot reconciles correctly. | [Game page](https://505games.com/games/terraria/) |
| ibb & obb | Two-player coordination and shared spatial puzzles | Exercise a paired timing window and a retry where both players regain control together. | [Game page](https://ibbandobb.com/) |

### G8 · Dense 2D action and survival

High entity counts with intentional pacing, visual clarity and deterministic outcomes. Guide pollinator-like lights through irrigation gates against a timed weather system. Choose equipment upgrades between waves. Keep hazards, scoring, patterns, effects and iconography distinctive.

| Reference game | Capability to benchmark | Original Simple acceptance exercise | Source |
|---|---|---|---|
| Vampire Survivors | Horde pacing and run upgrades | Ramp the live entity count and confirm a seeded upgrade choice changes subsequent rules predictably. | [Game page](https://store.steampowered.com/app/1794680/Vampire_Survivors/) |
| Brotato | Wave boundaries and build tradeoffs | Advance through preparation, live wave and reward phases with no timer drift. | [Game page](https://store.steampowered.com/app/1942280brotato/Brotato/) |
| Halls of Torment | Large crowds with readable progression | Monitor clarity of gameplay markers and enforce a reusable entity budget under peak load. | [Game page](https://www.xbox.com/en-US/games/store/Halls-of-Torment/9NMNMS626R59) |
| 20 Minutes Till Dawn | Aimed action layered over survival pacing | Preserve aim edges and directional feedback while optional effects saturate their budget. | [Game page](https://store.steampowered.com/app/1966900/20_Minutes_Till_Dawn/) |
| Nova Drift | Systemic builds and momentum | Stack two typed upgrades and verify deterministic composition and dense collision behavior. | [Game page](https://store.steampowered.com/app/858210/Nova_Drift) |
| Geometry Wars 3: Dimensions Evolved | Fast arcade scoring and dense effects | Separate gameplay scoring triggers from GPU cosmetic events under queue pressure. | [Game page](https://www.activision.com/games/geometry-wars/geometry-wars-3-dimensions) |
| Nex Machina | Dense twin-stick arenas and readability | Exercise a strong foreground/action contrast and measure response with rendering saturated. | [Game page](https://housemarque.com/news/nex-machina-from-housemarque-is-finally-here) |
| Risk of Rain Returns | 2D encounter scaling and stage objectives | Run a fixed-seed escalating timer and verify launch-to-stage transitions and completion rules. | [Game page](https://www.nintendo.com/us/store/products/risk-of-rain-returns-switch/) |
| Nuclear Throne | Rapid runs with readable close-range feedback | Run repeated original compact arenas, confirm bounded resources and fast restart. | [Game page](https://www.nuclearthrone.com/) |
| Assault Android Cactus+ | Arcade waves with clear core feedback and co-op | Cap effects under two action streams while preserving gameplay edges and outcome. | [Game page](https://www.nintendo.com/en-gb/Games/Nintendo-Switch-download-software/Assault-Android-Cactus-1517335.html?nsuid=70010000010912) |

## Original designs and release-name checks

Treat reference games as evidence for capabilities. Design original rules, rule combinations, progression, levels, puzzle solutions, spatial layouts, characters, animations, story, interface, marketing and sound. Use independently written code and original or licensed content. Record the origin, creator, license, attribution obligations, permitted use and approval for bundled art, fonts, music, and third-party code. Keep reference screenshots, extracted files and branding out of the shipped assets. Review the look, interaction sequence and combination of distinctive elements before external release.

In the United States, the Copyright Office distinguishes game ideas and methods of play from protected expression. Trademark clearance is a separate check. The Korean Supreme Court’s 2017다212095 decision says that creative selection, arrangement and combination of game elements may matter to copyright protection and similarity. A change of title, palette or assets alone cannot establish clearance for a similar overall design. [U.S. Copyright Office](https://www.copyright.gov/register/tx-games.html) · [Korean Supreme Court ruling](https://www.law.go.kr/LSW/precInfoP.do?precSeq=208504) · [USPTO clearance guidance](https://www.uspto.gov/trademarks/search/comprehensive-clearance-search-similar-trademarks) · [WIPO on game IP](https://www.wipo.int/en/web/copyright/activities/video_games)

| Internal game ID | Working title | Preliminary public-title check | Release decision |
|---|---|---|---|
| G1 | Coin Garden | An Android game has that title. [Public listing](https://apprecs.com/android/com.WorkTIC.CoinGarden/coin-garden) | Choose a different public title. |
| G2 | Lantern Borough | A playable web strategy game uses the exact title. [Public game](https://games.hellokeyboard.com/games/roll-town-build/) | Choose a different public title. |
| G3 | Prism Range | No credible exact-match game surfaced in the sampled web queries. | Keep internal pending formal search. |
| G4 | Sky Steps | A published building and climbing game uses the exact title. [Public game](https://www.quackgames.net/sky-steps) | Choose a different public title. |
| G5 | Switchyard Workshop | No credible exact-match game surfaced in the sampled queries. Similar switchyard game names exist. [Public listing](https://play.google.com/store/apps/details?id=com.wonderlo.switchyardaccord) | Keep internal pending formal search. |
| G6 | Cloud Circuit | An existing racing title uses the phrase in its name. [Public game](https://www.jabali.ai/game/8dd76e4d-7ddf-4cff-955b-334a8149b83f/3d-racing/cloud-circuit-sky-riders/) | Choose a different public title. |
| G7 | Signal Relay | Multiple published web games use the exact title. [Public game](https://akihirof.itch.io/ld59) | Choose a different public title. |
| G8 | Swarm Garden | A playable web game uses the exact title. [Public game](https://gekro.com/games/swarm-garden/) | Choose a different public title. |

This is a public-web screen, without a trademark search or legal clearance on any title. Keep repository fixture IDs stable during naming. Before a public release, search the proposed wordmarks and logos in the intended markets, including KIPRIS for Korea and the USPTO for the U.S., alongside storefronts and ordinary web searches. Check similar spellings, pronunciations, translations and applicable game/software categories. Obtain a qualified review when a similar result or distinctive borrowed design remains. [KIPRIS](https://www.kipris.or.kr/khome/main.do) · [USPTO clearance guidance](https://www.uspto.gov/trademarks/search/comprehensive-clearance-search-similar-trademarks)

## Quality benchmark and original acceptance slices

The 80 titles establish feature coverage. The slices below establish what good play, visuals and response should look like in Simple. Each slice combines a repeatable trace, a visual capture, and an observed player task. Unreal Engine is the separate comparator for real-time rendering and performance. Game descriptions and developer accounts inform the test design. They do not supply timing claims about Simple or ratings for completed Simple games.

### Benchmark evidence for the eight Simple games

| Game | Quality principle and original slice | Player and instrumented acceptance |
|---|---|---|
| G1 · Right-scrolling 2D | Teach the jump at a safe first ledge, then combine moving lift, original water valve and optional high route. Apply forgiving controls as an intentional tuneable envelope. [Celeste developer account](https://maddymakesgames.com/articles/celeste_and_forgiveness/index.html) | Uncoached players can read the landing, clear the opening terrace and retry. SSpec checks coyote/jump-buffer boundaries at one tick before, on and after each limit at 30/60/120 Hz presentation. Motion capture shows stable atlas edges and camera look-ahead. Record ready-for-input time after restart, with an initial p95 target of ≤500 ms for a warm checkpoint retry. |
| G2 · 2.5D | Show foreground roofs, stacked bridges and stairs, and three interactable lanterns. Use clear depth layering and make a return visit test objective memory. [Xbox objective clarity](https://learn.microsoft.com/en-us/xbox/accessibility/xbox-accessibility-guidelines/109) | Ask players to select the intended lantern without prompting and resume the route after pausing. Verify exact target IDs in the scripted floor/roof/zoom/DPI grid, including click-through settings. Capture the floor transition and verify the correct focus ring, contact lighting and continuous roof fade. |
| G3 · First-person arcade | Teach aim, an original light-pulse target and an occluded case independently before the timed gallery. Distinguish inactive, active, blocked and completed holograms with a consistent shape and audio hierarchy. [Godot camera interpolation and mouse-look](https://docs.godotengine.org/en/latest/tutorials/physics/interpolation/advanced_physics_interpolation.html) · [Riot game clarity](https://www.leagueoflegends.com/en-us/news/dev/clarity-in-league/) | Test physical input-to-visible response, stick dead zone and sensitivity, pause and resume, and high-frequency pointer movement across display rates. Players correctly identify target state under muted audio and reduced effects. Verify one score per committed pulse, depth occlusion for covered targets, and clean interpolation/history resets after camera discontinuities. |
| G4 · Third-person obstacles | Teach a traversal move, let the player practice it, then add an intentional variation on the scaffold. Use distinct approach lighting, platform edge cues and an optional mastery route. [Koichi Hayashida on level design](https://www.gamedeveloper.com/design/the-secret-to-i-mario-i-level-design) | Observe the first successful landing and recovery from falling. Check camera clearance and destination visibility at planned approaches, moving-platform carry, stable foot placement and clipped geometry, plus a frame-by-frame respawn capture with no visible streak. Apply the G1 warm-retry target on the software and GPU paths. |
| G5 · Puzzle and editor | Provide an explicit preview step, visibly invalid route states and a one-command undo. Distinguish pending and committed graph states with both color and shape/text. [Patrick Traynor’s GDC puzzle design talk](https://www.gdcvault.com/play/1034415/System-Centric-Puzzle-Design-in) | Ask players to predict a move, explain why it fails, and recover without hints. Complete the same puzzle with pointer drag and with keyboard/select-then-place. Require deterministic board and graph hashes after undo/redo/replay, no mutation after preview cancellation, and registered edges that align with pixels at enlarged text and DPI. |
| G6 · Arcade racing | Create a route with readable gate signage, visible recovery points and credible grip differences across two surfaces. Provide a ghost independent of both local input streams. [Trackmania track guidance](https://doc.trackmania.com/play/what-is-totd/) · [Trackmania replay documentation](https://doc.trackmania.com/play/watch-replays/) | Observe braking and checkpoint recognition from both split-screen views. Reset from every gate and verify count, order and times against the fixed-tick trace. Check LOD/texture streaming at speed, shadow popping, viewport-legible HUD, separate player device focus and physical steering response. |
| G7 · Cooperative relay | Make role readiness and handoff obvious in both HUDs. Use a forgiving timed option and an original joint gate sequence. [Team17 assist-option examples](https://www.team17.com/news/overcooked-all-you-can-eat-updated-faqs) | Observe independent first-time pairs complete a handoff, then invoke rejoin at a controlled point. Both HUDs report the same authoritative role and objective within the declared network deadline after resync. A role change emits one accepted cue per player. Verify sound-off and captions where required, accessible timing options, and deterministic local/loopback vs LAN semantic outcomes. |
| G8 · Dense action | Use clear spawn regions, visible objectives, optional VFX and a measured wave-intensity curve. Build a three-step load fixture: typical play, declared release peak, and overload. [Housemarque designer account](https://www.gamedeveloper.com/design/game-design-deep-dive-maintaining-tension-in-i-nex-machina-i-) · [Epic effects scalability](https://dev.epicgames.com/documentation/unreal-engine/scalability-and-best-practices-for-niagara) | At typical and release-peak load, verify visibility of movement, hazards, exits and score cues during an actual playthrough. Force reduced effects, overload, queue saturation and seeded fallback. Protect gameplay queues and compare exact commit traces across modes. Measure frame pacing and visual cue response while noncritical particles are shed. |

### Unreal comparison fixture set

Author each fixture once using Simple-owned or appropriately licensed assets, and import the same source assets and camera/input data into both comparators. Fix replay/event ordering seeds and trace version. Keep art styles original. Use the same resolution of comparison unit across engines and report absent techniques transparently.

| Fixture | Matched-workload scene | High/Epic reference questions | Required output |
|---|---|---|---|
| R01 · 2D scroll and HUD | G1 scrolling atlas/tilemap with identical layers, alpha, camera path, animated units and overlay coverage. Use Paper 2D or an equivalent simple Unreal setup for shared 2D work. | Do sprite edges, parallax, font rendering and UI/scene composite remain crisp during motion and after resolution/scale changes? | Native viewport-only run plus actual installed Simple Web window run. For end-to-end comparison give Unreal an equivalent overlay workload. [Unreal Paper 2D](https://dev.epicgames.com/documentation/unreal-engine/2d-in-unreal-engine?lang=en-US) |
| R02 · Material courtyard | G2 multi-height orthographic scene with matching mesh input, roughness/metalness, lights, cascaded shadows, alpha mask and full camera path. | Are material response, indirect light, contact shadow, translucent layers and masked geometry stable through roof fades? | Authored light/material manifest, target/depth masks, reference stills and moving roof clips. |
| R03 · Fast pan and target | G3 moving geometric target, opaque blocker, particles, moving camera and equal periods of scripted aim input. | Does the target remain legible in fast motion without conspicuous ghosting, disocclusion trails or exposure flicker? | Event-to-handler and physical-response trace, camera/target replay, depth/ID and post-processed clips. |
| R04 · Animated obstacle | G4 moving platform, original skinned mesh, light/shadow transitions and a repeatable camera path through a narrow corridor. | Do skinned motion, camera clearance and dynamic shadows look stable through contact, jump and respawn? | Pose/lighting captures, camera continuity trace, dynamic-light settings and shader-first-use timing. |
| R05 · Track and split view | G6 track with matched vehicle/mesh instances, two cameras, controlled texture/mesh load, and single/split-view checkpoints. | How visible are LOD/shadow changes at speed and when does the second view become the dominant frame cost? | Single and split captures, LOD/residency trace, CPU/RHI/GPU scopes, and streaming/first-use frame chart. |
| R06 · Dense effects | G8 deterministic object/event counts, comparable blend modes, covering percentage, LOD and effect lifetimes. Distinguish render-only from gameplay+render. | Under peak effects, are player, hazard and objective cues still prominent? How much frame-time headroom does effect shedding recover? | Exact event/commit parity, typical/peak/overload traces, and a split of opaque, transparent and compute costs. |
| R07 · Window shell | Menu→settings→remap→pause→resume→finish/retry with equal update cadence, visible text count and an equivalent comparable overlay. | Is focus clearly visible and restored, text stable under scaling, and input handled with no visual/UI/game-frame interference? | Actual desktop window screenshots and clips, accessibility tree and manual keyboard/controller/screen-reader task reports. |

Use the thresholds in the implementation plan. For the 3D High/Epic reference, pair the same camera and assets with published camera settings and documented quality/lighting feature differences. Use Unreal’s high-quality presets as real-time references. Report each engine’s internal resolution and presented resolution, actual visual feature settings, and whether any technique is missing. Use the separate matched-workload profile for performance ratios. [Epic Lumen performance guide](https://dev.epicgames.com/documentation/unreal-engine/lumen-performance-guide-for-unreal-engine?lang=en-US) · [Epic scalability reference](https://dev.epicgames.com/documentation/unreal-engine/scalability-reference-for-unreal-engine) · [AMD Unreal benchmark guide](https://gpuopen.com/learn/unreal-engine-performance-guide/)

### Review and measurement method

- **Playability.** Run first-time participants from launch to the first meaningful goal without coaching. Observe where they hesitate, misread a cue or cannot recover. Then use targeted tasks for assist, remap, pause/retry and recovery. Repeat a failed task with fresh participants after a revision. Use raw counts and completion times. Keep subjective control, challenge, visual appeal, feedback and objective clarity separate. If collecting formal PXI scores, use the instrument and scoring as published. [Player Experience Inventory](https://playerexperienceinventory.org/docs) · [Formative usability sample sizes](https://www.nngroup.com/articles/5-test-users-qual-quant/)
- **Visual review.** Name review regions and a fixed capture ID for each scene. Pin color space, display transfer, exposure and temporal warmup; use matched host and settings for renderer regressions. Inspect exact interaction masks and critical semantic checks separately from images. Test temporal quality with repeatable motion clips and compare failures against their fixed capture IDs. For a reviewer rating of 1–5, use **1** blocked/unreadable, **2** frequent distracting faults, **3** playable with visible inconsistencies, **4** clean and coherent during normal and peak play, and **5** clean during edge conditions with refinements that improve legibility or feel. For comparative scoring, blind engine labels and shuffle clip order. Keep separate notes per lighting/material, silhouette, movement, effects and UI axis. [Epic screenshot tool](https://dev.epicgames.com/documentation/unreal-engine/screenshot-comparison-tool-in-unreal-engine?lang=en-US)
- **Accessibility and audio.** Test keyboard and gamepad-only flows, alternate interactions, 200% shell text/zoom, handheld text legibility, correct device prompts, objective review, touch interactions, captions and reduced motion. Measure contrast against gameplay backgrounds with the UI's actual backing/outline behavior. Use visual and sound channels for crucial cues and repeat with audio disabled. Before a playtest, scan representative captured sequences and combined peak effects for flash and pattern risk. Verify a 30-minute reference audio soak with zero per-buffer underruns and zero clipped/nonfinite output samples, record measured AV cue offset when synchronization matters, and keep game state correct after output-device changes. [WCAG 2.2](https://www.w3.org/TR/WCAG22/) · [Xbox motion and photosensitivity guidance](https://learn.microsoft.com/en-us/gaming/accessibility/xbox-accessibility-guidelines/118) · [Godot on audio synchronization](https://docs.godotengine.org/en/stable/tutorials/audio/sync_with_audio.html)
- **Performance and fault handling.** Pair and alternate packaged runs after recording CPU/GPU/RHI/driver, display mode, frame IDs and metrics. Snapshot capture adds a separate diagnostic lane. Record cold first-use, warmed intervals, shader/asset transition stalls, simulation times, displayed cadence and physical response separately. Include no-device startup, swapchain recreation, GPU loss with queued events, and provider switching. Keep exact event IDs and once-only commit semantics across fallbacks. Time to a usable software frame is recorded separately when recovery applies. Report injected and observed real faults as different evidence. [Unreal Timing Insights](https://dev.epicgames.com/documentation/unreal-engine/timing-insights-in-unreal-engine) · [Vulkan lost device](https://docs.vulkan.org/spec/latest/chapters/devsandqueues.html#devsandqueues-lost-device)

**Quality status at this revision.** Sources and proposed acceptance conditions are recorded. The new visual comparisons, blind participant playtests, measured rendering/latency parity and physical-device runs have not been executed. All eight games remain sufficient for the first-release scope with these additions. Qualification requires runtime traces, visual captures and observed play. Keep each acceptance record tied to Q01–Q08 in the implementation plan.

## Release check

Every A01–A24 contract needs a public entry point, an original game or fixture exercise, and a passing SSpec or native trace. Every title also needs its Q01–Q08 quality evidence, with the applicable R01–R07 Unreal comparison results identified by build and profile. The first milestone remains G1 and G4 playing from an installed Simple Web window without GPU exposure. Add G2 and G3 for layered picking and first-person input, G5 and G6 for authoring and race semantics, and G7 and G8 for session recovery and sustained load. On GPU-capable hosts check target ID, selected handler, order, score and commit count against the CPU path. On no-GPU hosts complete the same actual courses with the software provider. Package original assets and clear public names before publishing the games.
