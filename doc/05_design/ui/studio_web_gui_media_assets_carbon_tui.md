# TUI Design & Terminal CSS Token Export — 24-Bit Studio Companion (Carbon Edition)

**Baseline:** `origin/release/1.0.0` at `d76bcb30f138`  
**Owner Modules:** `src/lib/common/ui/wm_theme_css.spl`, `src/lib/common/ui/app_icon_registry.spl`, `src/app/ui.tui/*`

---

## 1. Shared Semantic CSS-to-TUI Token Mapping

The TUI consumes the exact same semantic CSS custom properties (`--wm-bg`, `--wm-fg`, `--wm-accent`, `--wm-surface`, `--wm-surface-hover`, `--wm-error`) and Studio plate tokens (`grad_top`, `glyph`, `accent`) via `app_icon_tui_badge_ansi(app_id, theme_id)`:

| Token / Surface | `liquid_dark` | `liquid_light` | `aqua_light` | `aqua_dark` |
|---|---|---|---|---|
| `--wm-bg` (Canvas) | `#0D1322` (`13,19,34`) | `#F3F6FA` (`243,246,250`) | `#F5F5F7` (`245,245,247`) | `#1E1E20` (`30,30,32`) |
| `--wm-surface` (Panel/Bar) | `#121A2D` (`18,26,45`) | `#FCFDFE` (`252,253,254`) | `#FFFFFF` (`255,255,255`) | `#252528` (`37,37,40`) |
| `--wm-fg` (Primary Text) | `#F1F5F9` (`>= 7.0:1`) | `#0F172A` (`>= 7.0:1`) | `#1D1D1F` (`>= 7.0:1`) | `#F5F5F7` (`>= 7.0:1`) |
| `--wm-accent` (Focus/Active) | `#38BDF8` | `#0071E3` | `#007AFF` | `#0A84FF` |
| `--wm-error` (Close/Alert) | `#F87171` | `#DC2626` | `#DC2626` | `#F87171` |
| Badge RGB Delta | `ΔRGB=(0,0,0)` | `ΔRGB=(+6,+6,+6)` | `ΔRGB=(+4,+4,+4), Sat=-6%` | `ΔRGB=(-3,-3,-3), Sat=-8%` |

---

## 2. 24-Bit TrueColor Box-Drawing Mockup (`liquid_dark` & `aqua_light`)

```text
╭─ Simple Studio TUI · theme: liquid_dark · 24-bit TrueColor ──────────────────────╮
│ [Wb] Browser   [{}] IDE   [Ed] Editor   [>_] Terminal   [Fd] File Vault   [Ai] │
│ [Ld] LLM Dash  [Lo] Loader  [oo] IceMan  [*o] Spark  [^o] Crest  [8_] Link     │
├─ Active Pane: Caret / Media Catalog ─────────────────────────────── [─][□][×] ───┤
│ > Search: loader                                  | Format Policy   │ Provenance │
│   [Lo] loader         (Prism Azure)    20/24px OK | GIF89a  decode  │ direct     │
│   [Ld] llm_dashboard  (Prism Violet)   20/24px OK | JXL Mod decode  │ scalar/simd│
│   [oo] iceman         (Prism Azure)    20/24px OK | PNG     decode  │ gpu_full   │
├─ Actions (216 IDs, integer-aligned 2-cell / 1-cell glyphs) ──────────────────────┤
│ [< Back] [> Fwd] [R Reload] [^ Home] [? Search] [* Bookmark] [# Shield] [✓ Pass] │
╰─ keys: Tab focus · Enter activate · q quit ─── p95 key-to-flush: 2.1ms ──────────╯
```

---

## 3. Deterministic Terminal Degradation Ladder (`TrueColor -> 256 -> 16 -> Mono`)

| Mode | Detection / Override | Badge Rendering | Action Glyph | Contrast Guarantee |
|---|---|---|---|---|
| **24-bit TrueColor** | `COLORTERM=truecolor\|24bit` | `\x1b[48;2;R;G;Bm\x1b[38;2;R;G;Bm XX \x1b[0m` | Unicode crisp (`‹ › ↻ ⌂ ⌕ ⚑ ⛨ ✓`) | Exact Studio plate & `>= 7.0:1` focal |
| **256-Color** | `TERM=*256color*` | Nearest `6x6x6` cube index (`48;5;N` / `38;5;M`) | Unicode crisp | Pairwise min contrast `>= 7.0:1` enforced |
| **16-Color ANSI** | Standard `TERM=xterm`/`vt100` | Nearest high-contrast ANSI background + bright FG (`37`/`30`) | ASCII safe (`< > R ^ ? * # v`) | Zero dark-on-dark / light-on-light pairs |
| **Monochrome** | `NO_COLOR=1` or `TERM=dumb` | `[XX]` bracketed reverse-video `\x1b[7m` for active focus | ASCII safe (`[XX]`, `[]`, `<>`) | `100%` legible with `0` escape-sequence drift |

### 3.1 TUI Behavioral Guarantees
- Every 2-char `tui_badge` uses strictly ASCII printable pairs (`len == 2`, display width `2`, zero wide emoji, zero tofu `□`).
- `loader` (`"Lo"`) and `llm_dashboard` (`"Ld"`) are verified distinct in `theme_scale_matrix.spl`.
- Animated GIF/JXL icons never spin continuously in standard character terminals; TUI displays the static semantic badge and optional `[ANIM]` status tag.
