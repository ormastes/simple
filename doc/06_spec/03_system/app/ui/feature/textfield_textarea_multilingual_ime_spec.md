# TextField, TextArea & Multilingual IME System Specification

**Executable Spec:** [textfield_textarea_multilingual_ime_spec.spl](../../../../../../test/03_system/ui/textfield_textarea_multilingual_ime_spec.spl)  
**Design & Plan:** [textfield_textarea_ime_multilingual_carbon_plan_2026-12-27.md](../../../../../03_plan/release/1.0.0/textfield_textarea_ime_multilingual_carbon_plan_2026-12-27.md)

## Overview

Verifies end-to-end Pure-Simple (`Engine2D` + TrueType SFNT AA + zero Electron/Tauri) multilingual typography, editing, IME composition, candidate suggestions, and RTL BiDi selection inside `StudioTextFieldState` and `StudioTextAreaState` across all four Studio themes (`liquid_dark`, `liquid_light`, `aqua_light`, `aqua_dark`).

## Scenarios Verified

1. **Multilingual TrueType (`glyf`) Rendering Across All 4 Themes**:
   - Resolves verified TrueType (`glyf` + `loca`) script fonts (`hangul`, `cjk_jp`, `cjk_sc`, `arabic` including Presentation Forms-A/B `U+FB50..U+FDFF` and `U+FE70..U+FEFF`, and Fullwidth `U+FF00..U+FFEF`).
   - Renders English, Korean (`한국어`), Japanese (`日本語`), Chinese (`中文`), and connected Arabic RTL (`اللغة العربية المتصلة مع لا 125`) inside `StudioTextAreaState` and confirms non-zero glyph ink pixels in every script band with zero tofu boxes.
2. **Korean 2-Bulsik Composition & Right-Edge Atomic Commit**:
   - Feeds 2-Bulsik keystrokes triggering compound *dokkaebibul* (`닭 + ㅏ -> 달 + 가`).
   - Verifies pointer click flushes the trailing preedit syllable atomically at the caret and increments `ime_commit_epoch` without dropping or duplicating characters.
3. **Japanese Kana-Kanji *Bunsetsu*, Chinese Pinyin & Studio Glass Candidate Popup**:
   - Converts Romaji `"nihongonobunshou"` into multi-clause *bunsetsu* `"日本語の文章"` with active clause range and renders `StudioImeCandidatePopup` onto `Engine2D`.
   - Segments Chinese Pinyin with apostrophe disambiguation (`"xi'an" -> "西安"`) and verifies candidate commit.
4. **Arabic Contextual Shaping, Harakat-Peel Backspace & Split BiDi Selection**:
   - Shapes all 36 Arabic/Persian/Urdu letters and 4 mandatory Lam-Alef ligatures (`بلا` -> `U+FEFC`).
   - Peels combining Harakat (`U+0650`) on Backspace while preserving the base letter (`بِس -> بس`).
   - Resolves UAX #9 BiDi visual clusters for mixed `"السعر 125 USD"` (`para_is_rtl == true`) and emits disjoint multi-rectangle split selection highlights across RTL/LTR boundaries.

## Verified 4-Theme Visual Captures (`textfield_ime_lab.spl`)

| Theme | Capture Artifact |
|-------|------------------|
| `liquid_dark` | `doc/06_spec/image/03_system/app/ui/feature/textfield_textarea_multilingual_ime_spec/textfield_ime_lab_liquid_dark.png` |
| `liquid_light` | `doc/06_spec/image/03_system/app/ui/feature/textfield_textarea_multilingual_ime_spec/textfield_ime_lab_liquid_light.png` |
| `aqua_light` | `doc/06_spec/image/03_system/app/ui/feature/textfield_textarea_multilingual_ime_spec/textfield_ime_lab_aqua_light.png` |
| `aqua_dark` | `doc/06_spec/image/03_system/app/ui/feature/textfield_textarea_multilingual_ime_spec/textfield_ime_lab_aqua_dark.png` |
