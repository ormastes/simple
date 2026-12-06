# TUI / HUD & Diagnostic Design — Simple Game Framework

**Date:** 2026-12-06  
**Status:** Active  
**Design Companion:** [simple_game_framework_carbon_architecture_v1.md](simple_game_framework_carbon_architecture_v1.md)

## 1. Built-In HUD Presets (`data/game.sdn`)

- **`score_goal` (Coin Garden · 2D):**
  ```text
  +----------------------------------------------------------+
  | COIN GARDEN          Coins: 2 / 3      Checkpoint: midway|
  |                                                          |
  |   [2D orthographic playfield — world-space units]        |
  |                                                          |
  | Status: Collect 3 coins to unlock the gate!              |
  +----------------------------------------------------------+
  ```
- **`checkpoint_goal` (Sky Steps · 3D):**
  ```text
  +----------------------------------------------------------+
  | SKY STEPS            Checkpoint: active    Goal: UNLOCKED|
  |                                                          |
  |   [3D third-person viewport — ForwardRenderer3D]         |
  |                                                          |
  | Prompt [Space] Jump   [E] Interact (device-glyph matched)|
  +----------------------------------------------------------+
  ```

## 2. Structured CLI / Editor / LSP Diagnostics

All schema, asset, and capability diagnostics emit one structured triple (`code`, `file_path`, `object_id`, `field_path`, `message`):
- `GAME-SCENE-003` (`data/course.sdn :: objects.finish.requires_checkpoint`): missing target checkpoint `midway`.
- `GAME-SIZE-001` (`objects.rest_deck.size`): non-positive or non-finite dimension; inspector displays authored full `Size3` alongside computed collider half-extents (`size / 2.0`).
- `GAME-ASSET-002` / `GAME-CAP-001`: missing/corrupt asset path or unsupported 3D/GLB capability surfaced before character spawn.
