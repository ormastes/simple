# Domain Research & Algorithmic Specification: TextField, TextArea & Multilingual Input (Korean, Japanese, Chinese, Arabic)

**Date:** 2026-12-27  
**Companion Local Audit:** [textfield_textarea_ime_multilingual.md](../local/textfield_textarea_ime_multilingual.md)  
**Companion Execution Plan:** [textfield_textarea_ime_multilingual_carbon_plan_2026-12-27.md](../../03_plan/release/1.0.0/textfield_textarea_ime_multilingual_carbon_plan_2026-12-27.md)  
**Visual & Typography Authorities:** [gui_guide.md](../../07_guide/ui/gui_guide.md), [icon_guide.md](../../07_guide/ui/icon_guide.md)

---

## 1. Korean (Hangul) Input Specialties & Right-Edge Composition Semantics

### 1.1 Unicode Hangul Encodings & Canonical Arithmetic

Unicode represents modern Korean Hangul across three primary blocks that an editor and IME must interoperate across seamlessly:

1. **Precomposed Hangul Syllables (`U+AC00..U+D7A3`, 11,172 codepoints)**:
   - Ordered lexicographically by `(L, V, T)` where:
     - `L` (*Choseong* / leading consonant): `19` values (`0..18`: `ᄀ ᄁ ᄂ ᄃ ᄄ ᄅ ᄆ ᄇ ᄈ ᄉ ᄊ ᄋ ᄌ ᄍ ᄎ ᄏ ᄐ ᄑ ᄒ`)
     - `V` (*Jungseong* / medial vowel): `21` values (`0..20`: `ᅡ ᅢ ᅣ ᅤ ᅥ ᅦ ᅧ ᅨ ᅩ ᅪ ᅫ ᅬ ᅭ ᅮ ᅯ ᅰ ᅱ ᅲ ᅳ ᅴ ᅵ`)
     - `T` (*Jongseong* / trailing consonant): `28` values (`0` = none, `1..27`: `ᆨ ᆩ ᆪ ᆫ ᆬ ᆭ ᆮ ᆯ ᆰ ᆱ ᆲ ᆳ ᆴ ᆵ ᆶ ᆷ ᆸ ᆹ ᆺ ᆻ ᆼ ᆽ ᆾ ᆿ ᇀ ᇁ ᇂ`)
   - **Canonical Composition Formula (Unicode Standard §3.12)**:
     $$S = \text{0xAC00} + ((L \times 21) + V) \times 28 + T$$
   - **Canonical Decomposition Formula**:
     $$\Delta = S - \text{0xAC00}, \quad L = \lfloor \Delta / 588 \rfloor, \quad V = \lfloor (\Delta \bmod 588) / 28 \rfloor, \quad T = \Delta \bmod 28$$
2. **Hangul Compatibility Jamo (`U+3131..U+3163`)**:
   - Standalone display forms (`ㄱ..ㅎ` `U+3131..U+314E`, `ㅏ..ㅣ` `U+314F..U+3163`) used whenever a user has typed only an isolated consonant (`S1: ㄱ`) or standalone vowel (`S6: ㅏ`) before a syllable can form.
3. **Hangul Conjoining Jamo (`U+1100..U+11FF`, Extended-A `U+A960..U+A97F`, Extended-B `U+D7B0..U+D7FF`)**:
   - NFD decomposed sequences (common on macOS HFS+/APFS paths and clipboard pastes!).
   - **UAX #29 Grapheme Cluster Rules `GB6–GB8`**: `(L* V+ T*)` or `(L* LV T*)` or `(L* LVT T*)` MUST be treated as a single extended grapheme cluster for cursor Left/Right navigation, and NFC-normalized on paste/input when targeting precomposed UI fonts.

### 1.2 2-Bulsik (두벌식) Deterministic Finite Automaton & Dokkaebibul (도깨비불) Splitting

Standard Korean 2-Bulsik places consonants on the left hand (`ㅂㅈㄷㄱㅅ ㅁㄴㅇㄹㅎ ㅋㅌㅊㅍ`, plus `Shift` tensified `ㅃㅉㄸㄲㅆ`) and vowels on the right hand (`ㅛㅕㅑㅐㅔ ㅗㅓㅏㅣ ㅠㅜㅡ`, plus `Shift` `ㅒㅖ`).

#### Compound Transition Tables
- **7 Compound Vowels (`겹모음`, `combine_vowel(v1, v2) -> Option<v_comp>`)**:
  - `ㅗ (8) + ㅏ (0) -> ㅘ (9)`
  - `ㅗ (8) + ㅐ (1) -> ㅙ (10)`
  - `ㅗ (8) + ㅣ (20) -> ㅚ (11)`
  - `ㅜ (13) + ㅓ (4) -> ㅝ (14)`
  - `ㅜ (13) + ㅔ (5) -> ㅞ (15)`
  - `ㅜ (13) + ㅣ (20) -> ㅟ (16)`
  - `ㅡ (18) + ㅣ (20) -> ㅢ (19)`
- **11 Compound Jongseong (`겹받침`, `combine_jong(t1, c_next) -> Option<t_comp>`)**:
  - `ᆨ (1) + ㅅ -> ᆪ (3)`
  - `ᆫ (4) + ㅈ -> ᆬ (5)`, `ᆫ (4) + ㅎ -> ᆭ (6)`
  - `ᆯ (8) + ㄱ -> ᆰ (9)`, `ᆯ (8) + ㅁ -> ᆱ (10)`, `ᆯ (8) + ㅂ -> ᆲ (11)`, `ᆯ (8) + ㅅ -> ᆳ (12)`, `ᆯ (8) + ㅌ -> ᆴ (13)`, `ᆯ (8) + ㅍ -> ᆵ (14)`, `ᆯ (8) + ㅎ -> ᆶ (15)`
  - `ᆸ (17) + ㅅ -> ᆹ (18)`
  - *(Note: `ㄸ`, `ㅃ`, `ㅉ` cannot be Jongseong `T`; typing them in state `L+V` commits `LV` and starts a new `S1(L)` syllable!)*

#### 7-State Automaton & Dokkaebibul Phenomenon
```mermaid
stateDiagram-v2
    [*] --> S0_Empty
    S0_Empty --> S1_L : Consonant(L)
    S0_Empty --> S6_V : Vowel(V1)
    S6_V --> S6_VV : combine_vowel(V1, V2)
    S1_L --> S2_LV : Vowel(V1)
    S1_L --> S1_L : Consonant -> commit(Compat(L_prev)), L=L_new
    S2_LV --> S3_LVV : combine_vowel(V1, V2)
    S2_LV --> S4_LVT : ValidJong(T1)
    S3_LVV --> S4_LVT : ValidJong(T1)
    S4_LVT --> S5_LVTT : combine_jong(T1, C2)
    S4_LVT --> S2_LV : Vowel(V_next) [Dokkaebibul: commit(L,V,0), new(jong_to_cho(T1), V_next)]
    S5_LVTT --> S2_LV : Vowel(V_next) [Dokkaebibul: commit(L,V,T1), new(jong_to_cho(C2), V_next)]
```

- **도깨비불 (*Dokkaebibul* / "Will-o'-the-wisp") Rule**:
  1. **Single Jongseong + Vowel (`S4_LVT + V_next`)**: User types `ㅎ` -> `ㅏ` (`하`) -> `ㄴ` (`한`) -> `ㅏ`:
     - `ㄴ` (`T1 = 4`) detaches from `한`, committing `하` (`U+D558`) and immediately forming preedit `나` (`L = ㄴ(2), V = ㅏ(0)` -> `U+B098`)!
  2. **Compound Jongseong + Vowel (`S5_LVTT + V_next`)**: User types `ㄷ` -> `ㅏ` -> `ㄹ` (`달`) -> `ㄱ` (`닭`) -> `ㅏ`:
     - `ᆰ` (`T = 9`) splits back into `(T1 = ᆯ(8), C2 = ㄱ)`; `달` (`U+B2EC`) commits immediately, and `C2` promotes to `L = ᄀ(0)` with `V_next = ㅏ(0)` to form preedit `가` (`U+AC00`) -> `"닭" + "ㅏ" = "달가"`!

### 1.3 Backspace During Composition vs. Post-Commit

| State Before Backspace | Action | Resulting Preedit / Committed Buffer |
|------------------------|--------|--------------------------------------|
| `S5_LVTT` (e.g., composing `닭`) | Peel `C2` (`ㄱ`) off `겹받침` | Still composing `달` (`S4_LVT`) |
| `S4_LVT` (e.g., composing `달`) | Peel `T1` (`ㄹ`) | Still composing `다` (`S2_LV` or `S3_LVV`) |
| `S3_LVV` (e.g., composing `과`) | Peel `V2` (`ㅏ`) off `겹모음` | Still composing `고` (`S2_LV`) |
| `S2_LV` (e.g., composing `가`) | Peel `V1` (`ㅏ`) | Still composing `ㄱ` (`S1_L`, Compat Jamo `U+3131`) |
| `S1_L` or `S6_V` (e.g., composing `ㄱ`) | Clear preedit -> `S0_Empty` | Preedit empty; committed text untouched |
| `S0_Empty` (post-commit `달가\|`) | Delete 1 full committed grapheme cluster | Deletes whole syllable `가` -> `달\|` |

### 1.4 "Korean Right Composite" — Right-Edge, Focus, Click, Arrow & Drag Commit Invariant

The classic Korean desktop UI bug ("korean right composite" / trailing-syllable drop or jump) occurs because **the final syllable of every Korean word remains in `Ime::Preedit` until the next non-composing action occurs**! Unlike English (where every keystroke commits immediately) or Japanese/Chinese (where the user explicitly presses `Space`/`Enter` before leaving preedit), a Korean user typing `"한글"` leaves `"글"` in active **preedit** (`"한" + [preedit: "글"]`) and immediately:
- clicks a **"Search" / "Send" / "Go" button**,
- clicks **another position** inside the same text field or starts a **mouse drag selection**,
- clicks **another text field** or outside to blur, or
- presses **Enter, Tab, Home, End, Left, Right, Up, or Down**.

**Mandatory Atomic Commit Protocol (`flush_preedit_before_navigation`):**
1. **Anchor Invariant**: While composing, `preedit_text` is anchored at `cursor_cp` (having already deleted any prior `[sel_anchor_cp, cursor_cp)` selection on the first non-empty preedit transition). It is rendered **inline at `cursor_cp`** with a subtle composing block tint (`rgba(accent, 0.18)`) and `2px` bottom composition bar, and the caret / OS `set_ime_cursor_area` sits on the composing syllable block (`[x_start .. x_end]`, width = syllable advance, typically `13–15px`).
2. **Order-of-Operations on Click / Drag / Blur / Navigation Key / Submit**:
   - **Step A**: If `preedit_text != ""` (from either host OS `GUI_EVT_IME_PREEDIT` or built-in `Hangul2BulsikAutomaton`), **immediately commit `preedit_text` at the current `cursor_cp`**, advancing `cursor_cp` by `cp_len(preedit_text)`, clearing `preedit_text = ""`, and incrementing `ime_commit_epoch`.
   - **Step B**: Reset the IME engine state (`automaton.reset()`; on host OS IME, toggle `renderer.set_ime_allowed(false)` followed by `set_ime_allowed(true)` if focus stays in an input field, and suppress any asynchronous duplicate `Ime::Commit(same_text)` arriving within the flushed epoch).
   - **Step C**: **Only AFTER Step A commits** at the old caret, compute the new mouse-click hit index `click_at_x` (using the post-commit text advances!), start drag selection, execute `Enter` submit (so `"한글"` is submitted, NEVER `"한"`!), or move focus to the next field!

---

## 2. Japanese (Kana-Kanji) Input Specialties & Suggestion UI

### 2.1 Romaji-to-Kana & Multi-Clause Bunsetsu (文節) Conversion Lifecycle

Japanese input proceeds through three distinct visual and interactive phases inside the text widget:

1. **Phase A — Raw Kana Input (Pre-Conversion Preedit)**:
   - User types Romaji (`"kyouha"` -> `"きょうは"`, `"nihongo"` -> `"にほんご"`).
   - Sokuon (`っ`): doubled consonant (`kk`, `tt`, `ss`, `pp`, `cc`) emits `っ` + consonant stem (`"kitte"` -> `"きって"`).
   - Syllabic `ん`: `"nn"` or `"n'"` or `"n"` before a non-vowel/non-`y` consonant (`"kanji"` -> `"かんじ"`, while `"kani"` -> `"かに"`).
   - Rendered inline at `cursor_cp` with a **1px dotted/thin primary-text underline**; caret sits at `ime_cursor_end`.
2. **Phase B — Multi-Clause (*Bunsetsu* / 文節) Conversion & Clause Resizing**:
   - Pressing **`Space`** (or `Henkan`) segments the kana string into phonological/grammatical clauses (*bunsetsu*), e.g., `"きょうはいいてんき"` -> Clause 0: `[今日は]` (active) + Clause 1: `[いい天気]` (inactive).
   - In `winit::event::Ime::Preedit(text, Some((byte_start, byte_end)))`:
     - When `byte_start < byte_end`, `[cp_start .. cp_end)` designates the **active conversion clause**!
     - **Visual Rendering Contract**:
       - `[0 .. cp_start)` and `[cp_end .. preedit_cp_len)`: **1px muted secondary underline** (`text_secondary`), separated by a `2px` horizontal break at clause boundaries.
       - `[cp_start .. cp_end)` (active clause): **2px solid `--color-accent` underline** + subtle clause background highlight (`rgba(accent, 0.16)`).
     - **Keyboard Controls During Conversion**:
       - `Space` / `ArrowDown` / `ArrowUp`: open & cycle candidate suggestions for the active clause.
       - `ArrowLeft` / `ArrowRight`: move active focus between clauses.
       - `Shift+ArrowLeft` / `Shift+ArrowRight`: shrink or expand the active clause boundary by 1 mora and re-query candidates for both affected clauses.
       - `F6` -> force Hiragana (`きょうは`), `F7` -> Full-width Katakana (`キョウハ`), `F8` -> Half-width Katakana, `F9`/`F10` -> Full/Half-width Romaji.
       - `1..9`: immediately select candidate `#k` on the current page.
       - `Enter`: commit **all** clauses into the text buffer and return to `Idle`.
       - `Escape`: revert conversion back to Phase A raw Hiragana preedit; pressing `Escape` in Phase A cancels preedit completely.
3. **Phase C — Candidate Suggestion Window Positioning**:
   - For **Host OS IME** (macOS Kotoeri/JapaneseIM, Windows MS-IME, Linux IBus-Mozc/Fcitx5): every frame that `focused == true`, update `renderer.set_ime_cursor_area(clause_screen_x, line_bottom_y, max(2, clause_w), line_h)` in physical window coordinates so the native OS candidate popup tracks the active clause seamlessly without overlapping the text line.
   - For **Pure-Simple / SimpleOS Built-in Fallback IME**: render `StudioImeCandidatePopup` directly in `Engine2D` at `(clause_x, line_bottom_y + 4)` (flipping above `line_top_y - popup_h - 4` when near the bottom edge of the window).

---

## 3. Chinese (Pinyin / Zhuyin / Wubi) Input Specialties & Candidate Bar

### 3.1 Syllable-Segmented Pinyin Preedit & Fuzzy Matching

1. **Syllable Segmentation & Apostrophe Disambiguation**:
   - Continuous lowercase input (`"nihaoshijie"`) segments greedily/Viterbi over valid Mandarin Pinyin syllables into `"ni'hao'shi'jie"`, displayed in the inline preedit span as `ni hao shi jie` (or `ni'hao`) with a `1px` composition underline while the candidate suggestion bar updates live on every keystroke (no initial `Space` press required to show candidates, unlike Japanese!).
   - Explicit `'` disambiguates vowel-initial syllables (`"xian"` -> `xian` `先/现`, vs `"xi'an"` -> `xi'an` `西安`).
   - **Initial-Only Prefix / Abbreviation Matching**: `"nh"` matches multi-syllable phrase `"你好"` (`ni hao`); `"zggcd"` / `"jsj"` (`ji suan ji` -> `计算机`) matches phrase initials.
   - **Optional Fuzzy Pinyin Equivalences**: `z <-> zh`, `c <-> ch`, `s <-> sh`, `n <-> l`, `an <-> ang`, `en <-> eng`, `in <-> ing`.
2. **Multi-Page Candidate Suggestion Bar (`5–9` Candidates per Page)**:
   - Displays phrase + single-character candidates ranked by unigram/bigram frequency + user recency:
     `[ 1. 你好  2. 拟好  3. 你  4. 尼  5. 泥   ‹ 1/4 › ]`
   - **Key Bindings**:
     - `Space`: select highlighted candidate (default `#1`). If selecting a single-syllable candidate (`#3 你`) when multi-syllable Pinyin (`ni'hao`) remains, commit/lock `你` and immediately display candidates for remaining `hao` (`好`, `号`, `毫`)!
     - `1..9`: directly commit/select candidate `1..9` on the visible page.
     - `-` / `=` (and `,` / `.` or `PageUp` / `PageDown`): previous / next candidate page.
     - `ArrowUp` / `ArrowDown` (or `Tab`): move highlight slot within the current page.
     - `Enter`: commit the raw ASCII Pinyin letters (`"nihao"`) directly without Chinese conversion!
     - `Escape`: cancel preedit and close candidate bar.
     - **Mouse Click on Candidate `k`**: selects candidate `k` without blurring the focused TextField/TextArea!
3. **Full-Width / Half-Width CJK Punctuation Mapping**:
   - When Chinese mode + Full-Width Punctuation (`Ctrl+.`) is active outside ASCII quotes/URLs:
     `,` -> `，` (`U+FF0C`), `.` -> `。` (`U+3002`), `?` -> `？` (`U+FF1F`), `!` -> `！` (`U+FF01`), `:` -> `：` (`U+FF1A`), `;` -> `；` (`U+FF1B`), `(` / `)` -> `（` / `）`, `[` / `]` -> `【` / `】`, `<` / `>` -> `《` / `》`, `\` -> `、` (`U+3001`), alternating `"` -> `“` / `”` and `'` -> `‘` / `’`.
4. **Selection-Before-Composition Invariant (Shared Across KR / JP / ZH)**:
   - If the user drag-selected `"world"` (`[6..11)`) in `"hello world"` and begins typing an IME composition:
     - Snapshot `replaced_selection: Option<text> = Some("world")` and delete `[6..11)` at composition start so the preedit displays cleanly at index `6` (`"hello [你好]"`).
     - If composition **commits**, clear `replaced_selection = None`.
     - If composition is **canceled via `Escape`** (returning to empty preedit with zero committed chars), restore `"world"` and selection `[6..11)` (or leave clean deletion if user explicitly pressed Backspace).

---

## 4. Arabic Input Specialties: UAX #9 BiDi, Contextual Shaping & RTL Editing

### 4.1 Unicode Bidirectional Algorithm (UAX #9) & Base Paragraph Direction

1. **Logical vs. Visual Order**:
   - Text is **always stored in logical (typing/reading) order** in `StudioTextBuffer`: index `0` is the first character typed (`م`, then `ر`, then `ح`, then `ب`, then `ا` for `"مرحبا"`).
   - Display order is computed per line via UAX #9 (`src/lib/nogc_sync_mut/text_layout/text_bidi.spl` `text_bidi_resolve_levels` + `text_bidi_line_visual_order`).
2. **Paragraph Direction Modes (`TextDirectionPolicy`)**:
   - `AutoFirstStrong` (UAX #9 Rules `P2/P3`, default for `StudioTextFieldState` and per-paragraph in `StudioTextAreaState`): inspects the first strong directional codepoint (`L` -> base level `0` LTR, left-aligned; `R`/`AL` -> base level `1` RTL, **right-aligned** in the input viewport!).
   - `ExplicitLtr` (base level `0`) and `ExplicitRtl` (base level `1`).
3. **Mixed Arabic + Latin + Numbers**:
   - Under RTL base level `1`, Arabic letters (`AL` -> `R`) resolve to embedding level `1` (drawn right-to-left), while embedded English words (`L`) and **both ASCII digits (`0..9`, `EN` -> `AN` after `AL` via `W2`) and Arabic-Indic digits (`٠..٩`, `U+0660..U+0669`, `AN`) resolve to even embedding level `2` (drawn left-to-right!)**.
   - Example: logical `"السعر 125 USD"` renders visually from right to left as: `"السعر"` (rightmost) -> `" "` -> `"125"` (left-to-right `1` then `2` then `5`!) -> `" "` -> `"USD"` (leftmost, `U-S-D`).

### 4.2 Contextual Arabic Shaping & Mandatory Lam-Alef Ligatures

Every Arabic letter in logical order resolves its joining form **before** visual L2 reversal, skipping transparent marks (`Joining_Type = T`, Harakat `U+064B..U+065F`, `U+0670`, `U+0610..U+061A`, `U+06D6..U+06ED`):

1. **Joining Type Classification (`ArabicShaping.txt`)**:
   - **Right-Joining Only (`R`)**: Alef family (`ا أ إ آ ٱ`, `U+0627, 0x0623, 0x0625, 0x0622, 0x0671`), Dal/Thal (`د ذ`, `U+062F..0x0630`), Reh/Zain (`ر ز`, `U+0631..0x0632`), Waw (`و ؤ`, `U+0648, 0x0624`), Teh Marbuta (`ة`, `U+0629`), Alef Maksura (`ى`, `U+0649`), plus Urdu/Persian extensions (`ڑ ڈ ژ ے`). Only has `Isolated (0)` and `Final (3)` forms; **never joins to the following (leftward) letter**.
   - **Dual-Joining (`D`)**: `ب ت ث ج ح خ س ش ص ض ط ظ ع غ ف ق ك ل م ن ه ي ئ` (plus `پ چ گ ک ی`). Has all 4 positional forms: `Isolated (0)`, `Initial (1)`, `Medial (2)`, `Final (3)`.
   - **Join-Causing (`C`)**: Tatweel / Kashida (`ـ`, `U+0640`) and `ZWJ` (`U+200D`) — causes neighbor to take joining form without emitting a visible letter (or stretches baseline for Tatweel).
   - **Non-Joining (`U`)**: Standalone Hamza (`ء`, `U+0621`) and `ZWNJ` (`U+200C`, breaks cursive connection intentionally, e.g., Persian plural `می‌خواهم`).
2. **Mandatory Lam-Alef (`لا`) Ligatures**:
   - Whenever logical `Lam` (`ل`, `U+0644`) is immediately followed (ignoring transparent Harakat marks on `Lam`) by `Alef` (`ا` `U+0627`), `Alef with Hamza Above` (`أ` `U+0623`), `Alef with Hamza Below` (`إ` `U+0625`), or `Alef with Madda Above` (`آ` `U+0622`), they **MUST** form a single Lam-Alef ligature glyph:
     - `ل + آ` -> Isolated `U+FEF5` (`ﻵ`) / Final `U+FEF6` (`ﻶ`) (when `Lam` joins to previous letter)
     - `ل + أ` -> Isolated `U+FEF7` (`ﻷ`) / Final `U+FEF8` (`ﻸ`)
     - `ل + إ` -> Isolated `U+FEF9` (`ﻹ`) / Final `U+FEFA` (`ﻺ`)
     - `ل + ا` -> Isolated `U+FEFB` (`ﻻ`) / Final `U+FEFC` (`ﻼ`)
   - **Cluster Mapping Rule**: The single ligature glyph records `logical_start = idx_lam`, `logical_len = (idx_alef + marks) - idx_lam`. Caret navigation steps cleanly across the cluster (or mid-ligature `advance / 2` if cursor sits between `ل` and `ا`), and **Backspace** after `لا` deletes only `ا` (`U+0627`), immediately reshaping `ل` back into its standalone/final form!

### 4.3 Harakat Diacritics, Grapheme Clusters & RTL Visual Selection Geometry

1. **Zero-Advance Combining Harakat & Asymmetric Backspace/Delete**:
   - Harakat marks (`Fathatan..Sukūn` `U+064B..U+0652`, `Maddah/Hamza` `U+0653..U+0655`, `Superscript Alef` `U+0670`) have `0px` horizontal advance in the prefix-advance table and share their base letter's visual cluster X-span.
   - **`ArrowLeft` / `ArrowRight`**: move by **whole grapheme cluster** (base letter + all attached Harakat).
   - **`Backspace`**: deletes the **last single logical codepoint** when the preceding cluster ends with a combining Harakat mark (so pressing Backspace on `بَ` removes the Fatha `◌َ` leaving `ب`, and pressing Backspace a second time removes `ب`!), whereas **`Delete` (forward)** deletes the entire forward grapheme cluster.
2. **Visual Caret, Arrow Keys & Multi-Segment BiDi Selection Rectangles**:
   - Each visual cluster `v` on a line stores `(logical_cp_start, logical_cp_end, x0_px, x1_px, is_rtl_run)`.
   - **Hit-Testing (`click_at_x` / `pointer_drag`)**: Given `target_x`, binary-search visual cluster `[x0_px .. x1_px]`:
     - In an **LTR cluster** (`is_rtl_run == false`): left half (`target_x <= (x0 + x1)/2`) maps to `logical_cp_start`; right half maps to `logical_cp_end`.
     - In an **RTL cluster** (`is_rtl_run == true`): **right half** (`target_x >= (x0 + x1)/2`) maps to `logical_cp_start` (before the Arabic letter); **left half** maps to `logical_cp_end` (after the Arabic letter)!
   - **Visual Arrow Keys**:
     - On an RTL paragraph (`para_level == 1`), `ArrowLeft` advances forward in reading direction (`logical +1` inside RTL runs) and `ArrowRight` moves backward (`logical -1` inside RTL runs), matching visual screen motion.
   - **Multi-Segment Selection Highlight Extraction (`O(visual_clusters)`)**:
     - For logical selection `[s0, s1)` (`s0 < s1`), scan visual clusters `v = 0 .. V-1`: mark every cluster whose `[logical_cp_start, logical_cp_end)` overlaps `[s0, s1)`, coalesce adjacent marked visual clusters `[x0_px .. x1_px]`, and emit **1 to 3 non-overlapping highlight rectangles** per line. Selecting across `"مرحبا Simple عالم"` renders clean, pixel-exact split selection bands with zero overshoot!

---

## 5. Cross-Cutting Shared `StudioTextField` & `StudioTextArea` Architecture

```mermaid
flowchart TD
    Winit["spl_winit (Keyboard, Text, Ime::Preedit/Commit, Mouse, Clipboard R/W)"] --> GR["GuiRenderer (Bulk UTF-8 Event Copy, set_ime_allowed/cursor_area/purpose, Clipboard Bridge)"]
    GR --> IME["StudioImeController (Host OS IME + Pure-Simple 2-Bulsik / Kana-Kanji / Pinyin + Right-Edge Auto-Commit)"]
    GR --> Drag["StudioSelectionDragController (Press, Drag + 60Hz Edge Auto-Scroll, Double/Triple Click, Cmd/Ctrl+C/X/V/A/Z)"]
    IME --> Core["StudioTextBuffer (UTF-8 + Cached CP/Line Offsets + UAX #29 Clusters + Coalesced Undo/Redo)"]
    Drag --> Core
    Core --> Layout["StudioLineLayoutCache (UAX #9 BiDi + Arabic Shaping + Script Font Routing + Cached SFNT Bitmap/Advances)"]
    Layout --> TF["StudioTextFieldState (Single-Line, Opaque Input Well, Caret + Split Selection + Preedit Clause Underlines)"]
    Layout --> TA["StudioTextAreaState (Multi-Line Soft/Hard Wrap, Line Cache, V/H Scroll, Preferred-X Up/Down)"]
    IME --> Popup["StudioImeCandidatePopup (Liquid/Aqua Glass Popover, 1..9 / Space / Paging / Mouse Select)"]
    TF --> Dirty["Dirty-Rect Partial Repaint (< 1.5 ms via Engine2D Sub-Rect + stage_blit_rect)"]
    TA --> Dirty
    Popup --> Dirty
```

### 5.1 Performance & Visual Design Invariants ([gui_guide.md](../../07_guide/ui/gui_guide.md))

1. **Golden Material Layering Law**:
   - `StudioTextFieldState` and `StudioTextAreaState` render inside `100%` opaque `--app-content-well` / `input_bg` (`0px` backdrop blur behind editable text; `>= 7.0:1` WCAG AAA foreground contrast).
   - Floating `StudioImeCandidatePopup` is peripheral chrome: elevated `liquid_*` (`14px` squircle, subtle `1px` Fresnel specular rim, 2-layer achromatic drop shadow) or `aqua_*` (`10px` micro-satin rounded rect, dual hairline border), `>= 7.0:1` candidate text contrast.
2. **Incremental Complexity Budgets**:
   - **UTF-8 & Line Lookup**: `O(1)` line lookup via `line_start_bytes: [i64]` + `line_start_cps: [i64]`; `O(line_len)` local update on single-line edit.
   - **Caret Move / Blink / Selection Drag**: `O(1)` layout cache hit (zero SFNT outline re-rasterization, zero `studio_prefix_advances_px` recomputation) + `< 1.5 ms` dirty-rect `stage_blit_rect` window present (`< 4.0 ms` [gui_guide.md](../../07_guide/ui/gui_guide.md) §4 budget).
   - **Cross-Platform Accelerators**: `val primary_accel = (mods & (HOST_MOD_CTRL | HOST_MOD_META)) != 0` so `Cmd+C/X/V/A/Z` on macOS and `Ctrl+C/X/V/A/Z` on Windows/Linux/SimpleOS behave identically.
