"use strict";
// Token table for the four configs. Order of values: [liquid_dark, liquid_light, glass_dark, glass_light].
// Source: doc/05_design/theme_pro_four_config.md sections 5, 6, 10.2.
const T = {};
const q = (name, ld, ll, gd, gl) => { T[name] = [ld, ll, gd, gl]; };
const all = (name, v) => q(name, v, v, v, v);
const fam = (name, l, g) => q(name, l, l, g, g);

// ---- colour and material (6.1) ----
q("--ui-bg", "#060a18", "#eef4fc", "#0b0c10", "#f3f3f5");
// Both liquid themes have a shell that carries plain labels, so the plate is transparent and its geometry zero.
// The plate tokens stay: a theme with a thinner shell can switch them on again.
q("--ui-label-plate-padding", "0px", "0px", "0px", "0px");
q("--ui-text-plate-padding", "0px", "0px", "0px", "0px");
q("--ui-chip-shell-plain", "var(--ui-control-background)", "var(--ui-control-background)", "var(--ui-control-background)", "var(--ui-control-background)");
q("--ui-chip-shell-info", "var(--ui-chip-info)", "var(--ui-chip-info)", "var(--ui-chip-info)", "var(--ui-chip-info)");
q("--ui-chip-shell-success", "var(--ui-chip-success)", "var(--ui-chip-success)", "var(--ui-chip-success)", "var(--ui-chip-success)");
q("--ui-chip-shell-warning", "var(--ui-chip-warning)", "var(--ui-chip-warning)", "var(--ui-chip-warning)", "var(--ui-chip-warning)");
q("--ui-chip-shell-error", "var(--ui-chip-error)", "var(--ui-chip-error)", "var(--ui-chip-error)", "var(--ui-chip-error)");
// Liquid: the clear shell cannot carry --ui-dim (below 4.5:1 over the worst backdrop); it carries a small step below the text colour.
q("--ui-dim-on-shell", "#dde4f1", "#1c2740", "var(--ui-dim)", "var(--ui-dim)");
q("--ui-color-scheme", "dark", "light", "dark", "light");
q("--ui-fg", "#f3f7ff", "#0a1428", "#eeeef1", "#111318");
q("--ui-dim", "#c6d0e2", "#2b3850", "#c2c6cf", "#353a46");
q("--ui-accent", "#62c6ff", "#0a6ae6", "#9ba8ff", "#4450d0");
q("--ui-accent-rgb", "98,198,255", "10,106,230", "155,168,255", "68,80,208");
q("--ui-accent-dim", "rgba(98,198,255,0.14)", "rgba(10,106,230,0.14)", "rgba(155,168,255,0.16)", "rgba(68,80,208,0.12)");
q("--ui-accent-cta", "#62c6ff", "#0858c8", "#4f5bd5", "#4450d0");
q("--ui-accent-cta-hover", "#86d4ff", "#1466d8", "#5c68de", "#505cda");
q("--ui-accent-cta-pressed", "#45b2f2", "#084fb4", "#434ec2", "#3943ba");
q("--ui-accent-fg", "#7fd1ff", "#0046a8", "#aab5ff", "#323cae");
q("--ui-accent-text", "#04121f", "#ffffff", "#ffffff", "#ffffff");
q("--ui-border-control", "rgba(255,255,255,0.40)", "rgba(10,20,40,0.50)", "rgba(255,255,255,0.38)", "rgba(17,19,24,0.50)");
// The control edge above 1 and below 1.5 device pixels per px (110 %, 125 %, 133 %): a rounded 1 px edge is anti-aliased there and the sides
// between device pixels lose about a third of their contrast (measured 1.80 to 2.06:1). The weakest value that keeps every side at 3:1.
// From 1.5 up the edge is as strong as at 1x (measured at 1.5, 1.75, 1.9 and 2), so those scales keep the value above.
q("--ui-border-control-fractional", "rgba(255,255,255,0.57)", "rgba(10,20,40,0.77)", "rgba(255,255,255,0.60)", "rgba(17,19,24,0.85)");
all("--ui-surface-active", "var(--ui-accent-dim)");
q("--ui-error", "#ffb9b9", "#9c0f1a", "#ff8a8a", "#a1161d");
q("--ui-warning", "#ffc861", "#703d00", "#f5c063", "#784400");
q("--ui-success", "#4be3a4", "#005a3a", "#4fd6a0", "#0a6040");
all("--ui-info", "var(--ui-accent-fg)");
q("--ui-error-fill", "#ff6b6b", "#b3261e", "#c5343b", "#c62828");
q("--ui-error-fill-hover", "#ff8585", "#9a1f18", "#ac2a30", "#aa2020");
q("--ui-error-fill-pressed", "#f25c5c", "#7f1813", "#8f2127", "#8a1a1a");
q("--ui-on-error", "#1f0306", "#ffffff", "#ffffff", "#ffffff");
q("--ui-error-tint", "rgba(255,185,185,0.08)", "rgba(156,15,26,0.08)", "rgba(255,138,138,0.08)", "rgba(161,22,29,0.08)");
q("--ui-chip-info", "rgba(127,209,255,0.16)", "rgba(0,70,168,0.16)", "rgba(170,181,255,0.16)", "rgba(50,60,174,0.16)");
q("--ui-chip-success", "rgba(75,227,164,0.16)", "rgba(0,90,58,0.16)", "rgba(79,214,160,0.16)", "rgba(10,96,64,0.16)");
q("--ui-chip-warning", "rgba(255,200,97,0.16)", "rgba(112,61,0,0.16)", "rgba(245,192,99,0.16)", "rgba(120,68,0,0.16)");
q("--ui-chip-error", "rgba(255,185,185,0.16)", "rgba(156,15,26,0.16)", "rgba(255,138,138,0.16)", "rgba(161,22,29,0.16)");
q("--app-bg", "#0f1629", "#edf3fb", "#16181d", "#e8eaf0");
q("--app-surface", "rgba(12,18,36,0.74)", "rgba(244,249,255,0.66)", "rgba(30,33,41,0.84)", "rgba(232,234,240,0.78)");
q("--glass-surface", "rgba(12,18,36,0.74)", "rgba(244,249,255,0.66)", "rgba(30,33,41,0.84)", "rgba(232,234,240,0.78)");
q("--app-content-well", "rgba(4,8,18,0.40)", "rgba(255,255,255,0.70)", "rgba(8,9,12,0.42)", "rgba(255,255,255,0.50)");
q("--app-content-well-secondary", "rgba(4,8,18,0.52)", "rgba(255,255,255,0.50)", "rgba(8,9,12,0.21)", "rgba(255,255,255,0.25)");
q("--app-surface-elevated", "rgba(20,27,48,0.84)", "rgba(248,251,255,0.78)", "rgba(41,45,56,0.94)", "rgba(252,252,253,0.86)");
// A menu is small and stands over text: in liquid its fill is nearly opaque, so that no line of the page shows through.
q("--ui-menu-surface", "rgba(20,27,48,0.94)", "rgba(248,251,255,0.94)", "var(--app-surface-elevated)", "var(--app-surface-elevated)");
q("--app-surface-hover", "rgba(255,255,255,0.07)", "rgba(255,255,255,0.80)", "rgba(255,255,255,0.16)", "rgba(255,255,255,0.85)");
// Hover of an unselected tab, segment or pill: a calm tonal step, clearly seen on the tray and unlike the accent fill of the selected one.
q("--ui-tab-hover", "rgba(132,144,168,0.22)", "rgba(8,88,200,0.10)", "rgba(255,255,255,0.08)", "rgba(68,80,208,0.14)");
// A pressed tab, segment or pill: a second calm tonal step in the same direction as hover.
// Focus of a field: one accent ring (the border plus one pixel outside). It reaches 3:1 against every surface in all four.
q("--ui-field-focus-shadow", "0 0 0 1px var(--ui-focus-ring)", "0 0 0 1px var(--ui-focus-ring)", "0 0 0 1px var(--ui-focus-ring)", "0 0 0 1px var(--ui-focus-ring)");
// Dark configs: a weaker tint than hover and never darker than rest, with an edge; light configs: a darker step, tinted like the hover.
q("--ui-tab-pressed", "rgba(132,144,168,0.11)", "rgba(8,88,200,0.22)", "rgba(255,255,255,0.045)", "rgba(68,80,208,0.31)");
q("--ui-tab-pressed-border", "var(--ui-border-control)", "transparent", "var(--ui-border-control)", "transparent");
// A pressed plain button: in the dark configs an accent edge, so that the dark fill is not read as a text field.
q("--ui-control-pressed-border", "var(--ui-selection-border)", "var(--app-border-strong)", "var(--ui-selection-border)", "var(--app-border-strong)");
// A press happens while the pointer is over the control, so these fills are bound to :hover:active as well and win over hover.
// Pressed fill of title bar buttons and dock items, of a selected item, and of a row.
q("--ui-chrome-pressed", "rgba(3,7,15,0.50)", "rgba(10,20,40,0.13)", "rgba(0,0,0,0.34)", "rgba(17,19,24,0.18)");
q("--ui-selected-pressed", "rgba(98,198,255,0.24)", "rgba(10,106,230,0.28)", "rgba(155,168,255,0.36)", "rgba(68,80,208,0.28)");
q("--ui-row-pressed", "rgba(255,255,255,0.17)", "rgba(8,88,200,0.23)", "rgba(255,255,255,0.25)", "rgba(17,19,24,0.18)");
q("--ui-row-hover", "rgba(255,255,255,0.07)", "rgba(8,88,200,0.12)", "rgba(255,255,255,0.12)", "rgba(17,19,24,0.08)");
q("--ui-state-pressed", "rgba(0,0,0,0.18)", "rgba(10,20,40,0.10)", "rgba(0,0,0,0.20)", "rgba(17,19,24,0.08)");
q("--app-border", "rgba(255,255,255,0.10)", "rgba(10,20,40,0.10)", "rgba(255,255,255,0.11)", "rgba(17,19,24,0.10)");
q("--app-border-strong", "rgba(255,255,255,0.18)", "rgba(10,20,40,0.18)", "rgba(255,255,255,0.14)", "rgba(17,19,24,0.18)");
all("--app-shadow", "var(--ui-shadow-3)");
all("--glass-accent", "var(--ui-accent-dim)");
fam("--glass-backdrop-saturation", "160%", "125%");
q("--ui-solid-shell", "#0f1629", "#edf3fb", "#16181d", "#e8eaf0");
q("--ui-solid-well", "#0a0f1e", "#fbfdff", "#101115", "#fcfcfd");
q("--ui-solid-elevated", "#141c33", "#f6f9fe", "#22252e", "#f8f8fa");
fam("--ui-backdrop-elevated", "blur(40px) saturate(160%)", "blur(56px) saturate(120%)");
q("--ui-scrollbar-thumb", "rgba(255,255,255,0.28)", "rgba(10,20,40,0.28)", "rgba(255,255,255,0.24)", "rgba(17,19,24,0.26)");
q("--ui-text-selection", "rgba(98,198,255,0.32)", "rgba(10,106,230,0.22)", "rgba(155,168,255,0.32)", "rgba(68,80,208,0.20)");
q("--ui-focus-ring", "#9bdcff", "#083f96", "#b9c2ff", "#2a3296");
q("--ui-focus-gap", "#060a18", "#ffffff", "#0b0c10", "#ffffff");
all("--ui-focus-ring-shadow", "0 0 0 2px var(--ui-focus-gap), 0 0 0 4px var(--ui-focus-ring)");
all("--ui-focus-ring-shadow-strong", "0 0 0 2px var(--ui-focus-gap), 0 0 0 5px var(--ui-focus-ring)");
all("--ui-error-ring-shadow", "0 0 0 2px var(--ui-focus-gap), 0 0 0 4px var(--ui-error)");

// ---- wallpaper (5.3) ----
q("--app-background-image",
  "radial-gradient(circle at 16% 18%, rgba(40,110,255,0.55) 0%, rgba(40,110,255,0) 42%), radial-gradient(circle at 84% 12%, rgba(130,70,255,0.42) 0%, rgba(130,70,255,0) 38%), radial-gradient(circle at 70% 86%, rgba(0,196,170,0.36) 0%, rgba(0,196,170,0) 40%), radial-gradient(circle at 24% 92%, rgba(255,80,160,0.20) 0%, rgba(255,80,160,0) 30%), linear-gradient(160deg, #060a18 0%, #0a1230 48%, #071a2c 100%)",
  "radial-gradient(circle at 14% 16%, rgba(90,170,255,0.60) 0%, rgba(90,170,255,0) 40%), radial-gradient(circle at 86% 10%, rgba(190,150,255,0.46) 0%, rgba(190,150,255,0) 38%), radial-gradient(circle at 72% 88%, rgba(80,220,200,0.42) 0%, rgba(80,220,200,0) 40%), radial-gradient(circle at 22% 90%, rgba(255,170,130,0.36) 0%, rgba(255,170,130,0) 32%), linear-gradient(160deg, #f4f9ff 0%, #e3efff 48%, #e6f7f4 100%)",
  "radial-gradient(ellipse at 20% 0%, rgba(79,91,213,0.46) 0%, rgba(79,91,213,0) 55%), radial-gradient(ellipse at 90% 100%, rgba(213,138,79,0.24) 0%, rgba(213,138,79,0) 50%), linear-gradient(145deg, #0b0c10 0%, #11131b 55%, #0d0f14 100%)",
  "radial-gradient(ellipse at 20% 0%, rgba(99,110,230,0.44) 0%, rgba(99,110,230,0) 55%), radial-gradient(ellipse at 90% 100%, rgba(255,160,96,0.40) 0%, rgba(255,160,96,0) 50%), linear-gradient(145deg, #f4f3f0 0%, #e6e9f2 55%, #eeebf3 100%)");
all("--ui-body-background", "var(--app-background-image)");
all("--ui-desktop-background", "var(--app-background-image)");
all("--ui-body-overlay-before", "none");
all("--ui-body-overlay-after", "none");
all("--ui-body-overlay-after-blend-mode", "normal");
all("--ui-desktop-backdrop-before", "none");
q("--ui-desktop-backdrop-after",
  "linear-gradient(180deg, rgba(0,0,0,0) 62%, rgba(0,0,0,0.26) 100%)", "linear-gradient(180deg, rgba(255,255,255,0) 62%, rgba(255,255,255,0.30) 100%)",
  "linear-gradient(180deg, rgba(0,0,0,0) 62%, rgba(0,0,0,0.26) 100%)", "linear-gradient(180deg, rgba(255,255,255,0) 62%, rgba(255,255,255,0.30) 100%)");
all("--ui-desktop-backdrop-opacity", "1");

// ---- rim, glint, caustic, sheen (5.4) ----
q("--ui-rim", "rgba(255,255,255,0.18)", "rgba(255,255,255,0.80)", "rgba(255,255,255,0.14)", "rgba(255,255,255,0.85)");
q("--ui-rim-strong", "rgba(255,255,255,0.28)", "rgba(255,255,255,0.95)", "rgba(255,255,255,0.26)", "#ffffff");
q("--ui-glint", "linear-gradient(90deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.95) 22%, rgba(255,255,255,0.40) 60%, rgba(255,255,255,0) 100%)", "linear-gradient(90deg, rgba(255,255,255,0) 0%, #ffffff 22%, rgba(255,255,255,0.80) 60%, rgba(255,255,255,0) 100%)", "linear-gradient(90deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.18) 8%, rgba(255,255,255,0.18) 92%, rgba(255,255,255,0) 100%)", "linear-gradient(90deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.80) 8%, rgba(255,255,255,0.80) 92%, rgba(255,255,255,0) 100%)");
q("--ui-caustic", "linear-gradient(90deg, rgba(98,198,255,0) 34%, rgba(98,198,255,0.32) 68%, rgba(98,198,255,0) 94%)", "linear-gradient(90deg, rgba(10,106,230,0) 34%, rgba(10,106,230,0.30) 68%, rgba(10,106,230,0) 94%)", "none", "none");
q("--ui-sheen", "radial-gradient(circle at 0% 0%, rgba(255,255,255,0.03) 0px, rgba(255,255,255,0) 96px), radial-gradient(ellipse at 18% 0%, rgba(255,255,255,0.03) 0%, rgba(255,255,255,0) 60%)", "radial-gradient(circle at 0% 0%, rgba(255,255,255,0.36) 0px, rgba(255,255,255,0) 110px), radial-gradient(ellipse at 18% 0%, rgba(255,255,255,0.20) 0%, rgba(255,255,255,0) 60%)", "linear-gradient(180deg, rgba(255,255,255,0.05) 0%, rgba(255,255,255,0) 100%)", "linear-gradient(180deg, rgba(255,255,255,0.24) 0%, rgba(255,255,255,0) 100%)");
q("--ui-control-highlight", "radial-gradient(60% 36% at 30% 0%, rgba(255,255,255,0.03) 0%, rgba(255,255,255,0) 100%), linear-gradient(180deg, rgba(0,0,0,0) 62%, rgba(0,0,0,0.14) 100%)", "radial-gradient(60% 46% at 30% 0%, rgba(255,255,255,0.30) 0%, rgba(255,255,255,0) 100%), linear-gradient(180deg, rgba(20,60,130,0) 62%, rgba(20,60,130,0.07) 100%)", "none", "none");
q("--ui-glare",
  "none", "none",
  "linear-gradient(105deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.22) 50%, rgba(255,255,255,0) 100%)",
  "linear-gradient(105deg, rgba(255,255,255,0) 0%, rgba(255,255,255,0.50) 50%, rgba(255,255,255,0) 100%)");

// ---- elevation (5.5) ----
// Thin on purpose: a contact shadow, then a soft one drawn in by a negative spread. The rim, not the shadow, separates two windows.
q("--ui-shadow-1", "0 1px 2px rgba(0,0,0,0.24)", "0 1px 2px rgba(20,50,110,0.09)", "0 1px 2px rgba(0,0,0,0.22)", "0 1px 2px rgba(17,19,24,0.07)");
q("--ui-shadow-2", "0 1px 3px rgba(0,0,0,0.26), 0 6px 14px -6px rgba(2,8,24,0.34)", "0 0 0 1px rgba(20,50,110,0.08), 0 1px 2px rgba(20,50,110,0.07), 0 4px 12px -4px rgba(20,50,110,0.10)", "0 0 0 1px rgba(0,0,0,0.38), 0 3px 10px -3px rgba(0,0,0,0.32)", "0 0 0 1px rgba(17,19,24,0.14), 0 2px 8px -2px rgba(17,19,24,0.08)");
q("--ui-shadow-3", "0 2px 5px -1px rgba(0,0,0,0.28), 0 12px 28px -10px rgba(2,8,24,0.42)", "0 0 0 1px rgba(20,50,110,0.10), 0 2px 4px -1px rgba(20,50,110,0.08), 0 10px 24px -8px rgba(20,50,110,0.14)", "0 0 0 1px rgba(0,0,0,0.46), 0 8px 20px -6px rgba(0,0,0,0.40)", "0 0 0 1px rgba(17,19,24,0.18), 0 8px 20px -6px rgba(17,19,24,0.12)");
q("--ui-shadow-4", "0 4px 8px -2px rgba(0,0,0,0.30), 0 18px 44px -14px rgba(2,8,24,0.48)", "0 0 0 1px rgba(20,50,110,0.11), 0 4px 8px -2px rgba(20,50,110,0.09), 0 16px 40px -12px rgba(20,50,110,0.18)", "0 0 0 1px rgba(0,0,0,0.50), 0 14px 32px -10px rgba(0,0,0,0.46)", "0 0 0 1px rgba(17,19,24,0.20), 0 14px 32px -10px rgba(17,19,24,0.16)");

// ---- typography (6.3) ----
all("--font-main", "\"Nunito\", system-ui, sans-serif");
all("--font-code", "\"Noto Sans Mono\", monospace");
all("--font-size-base", "14px");
all("--font-weight-normal", "400");
all("--font-weight-bold", "700");

// ---- motion (10.2) ----
fam("--motion-fast", "120ms", "90ms");
fam("--motion-normal", "220ms", "160ms");
fam("--motion-slow", "360ms", "240ms");
fam("--motion-ease", "cubic-bezier(0.22, 1, 0.36, 1)", "cubic-bezier(0.2, 0.8, 0.2, 1)");
fam("--motion-exit", "cubic-bezier(0.3, 0, 0.8, 0.9)", "cubic-bezier(0.35, 0, 0.75, 0.9)");
fam("--motion-move", "cubic-bezier(0.5, 0, 0.2, 1)", "cubic-bezier(0.45, 0, 0.15, 1)");
all("--motion-color-ease", "cubic-bezier(0.3, 0, 0.2, 1)");
const SPRING = {
  press: "linear(0, 0.0495, 0.161, 0.2956, 0.4305, 0.5535, 0.6591, 0.746, 0.815, 0.8685, 0.9088, 0.9384, 0.9598, 0.9747, 0.985, 0.9918, 0.9962, 0.9989, 1.0004, 1.0012, 1.0015, 1.0015, 1.0014, 1.0012, 1)",
  pop: "linear(0, 0.046, 0.1572, 0.3007, 0.4525, 0.5967, 0.7237, 0.8287, 0.9107, 0.9708, 1.0119, 1.0372, 1.0502, 1.0543, 1.0522, 1.0464, 1.0387, 1.0305, 1.0226, 1.0156, 1.0098, 1.0052, 1.0018, 0.9995, 0.9981, 0.9973, 0.9971, 0.9971, 0.9974, 0.9979, 0.9983, 0.9987, 1)",
  morph: "linear(0, 0.0295, 0.1027, 0.2011, 0.3108, 0.4219, 0.528, 0.6247, 0.71, 0.7828, 0.8434, 0.8924, 0.931, 0.9606, 0.9824, 0.998, 1.0085, 1.015, 1.0185, 1.0199, 1.0196, 1.0184, 1.0166, 1.0144, 1.0122, 1.0101, 1.0081, 1.0063, 1.0048, 1.0035, 1.0024, 1.0016, 1)",
  settle: "linear(0, 0.0316, 0.1078, 0.2072, 0.3152, 0.4221, 0.5222, 0.6121, 0.6905, 0.7571, 0.8126, 0.858, 0.8944, 0.9231, 0.9454, 0.9624, 0.9751, 0.9844, 0.9911, 0.9958, 0.9989, 1.0009, 1.0021, 1.0027, 1.003, 1.0029, 1.0027, 1.0024, 1.0021, 1.0018, 1.0015, 1.0012, 1)",
};
// Glass has no springs; its tokens alias the plain curves so shared names resolve (see brief 10.2 change note).
fam("--motion-spring-press", SPRING.press, "var(--motion-ease)");
fam("--motion-spring-pop", SPRING.pop, "var(--motion-ease)");
fam("--motion-spring-morph", SPRING.morph, "var(--motion-ease)");
fam("--motion-spring-settle", SPRING.settle, "var(--motion-move)");

// ---- adapter tokens (6.1 second table) ----
all("--ui-line-height", "1.5");
all("--ui-focus-outline", "2px solid transparent");
all("--ui-focus-outline-offset", "2px");
all("--ui-focus-border", "var(--ui-rim-strong)");
q("--ui-focus-shadow", "0 0 0 1px rgba(98,198,255,0.22), var(--ui-shadow-3)", "0 0 0 1px rgba(10,106,230,0.18), var(--ui-shadow-3)", "var(--ui-shadow-3)", "0 0 0 1px rgba(17,19,24,0.24), 0 8px 20px -6px rgba(17,19,24,0.12)");
all("--ui-surface-text", "var(--ui-fg)");
all("--ui-surface-background", "var(--app-surface)");
all("--ui-surface-border", "var(--ui-rim)");
fam("--ui-surface-radius", "26px", "12px");
all("--ui-surface-shadow", "var(--ui-shadow-2)");
fam("--ui-surface-backdrop-filter", "blur(28px) saturate(160%)", "blur(44px) saturate(125%)");
all("--ui-surface-hover-transform", "none");
fam("--ui-panel-title-padding", "12px 20px", "8px 12px");
all("--ui-panel-title-text", "var(--ui-fg)");
all("--ui-panel-title-background", "transparent");
all("--ui-panel-title-border", "var(--app-border)");
all("--ui-panel-title-font", "700 12px/18px var(--font-main)");
fam("--ui-panel-content-padding", "16px", "12px");
fam("--ui-control-min-height", "34px", "30px");
fam("--ui-control-padding", "6px 16px", "5px 12px");
all("--ui-control-text", "var(--ui-fg)");
q("--ui-control-background", "rgba(37,40,49,0.54)", "rgba(255,255,255,0.55)", "rgba(255,255,255,0.10)", "rgba(255,255,255,0.60)");
q("--ui-control-border", "rgba(255,255,255,0.12)", "rgba(10,20,40,0.14)", "rgba(255,255,255,0.18)", "rgba(17,19,24,0.14)");
fam("--ui-control-radius", "999px", "6px");
q("--ui-control-shadow", "none", "var(--ui-shadow-1)", "none", "var(--ui-shadow-1)");
all("--ui-control-hover-text", "var(--ui-fg)");
q("--ui-control-hover-background", "rgba(58,61,69,0.56)", "rgba(230,238,250,0.92)", "var(--app-surface-hover)", "rgba(210,214,226,0.88)");
q("--ui-control-hover-border", "var(--app-border-strong)", "rgba(10,20,40,0.34)", "var(--app-border-strong)", "rgba(17,19,24,0.34)");
all("--ui-control-hover-shadow", "var(--ui-shadow-1)");
// Items on a bar (menu bar, top menu, dock, rail) keep the hover fill they had before the plain button got a stronger one in the light configs.
q("--ui-bar-hover-background", "rgba(58,61,69,0.56)", "var(--app-surface-hover)", "var(--app-surface-hover)", "var(--app-surface-hover)");
fam("--ui-interaction-transition",
  "background-color 120ms var(--motion-color-ease), border-color 120ms var(--motion-color-ease), box-shadow 120ms var(--motion-color-ease), color 120ms var(--motion-color-ease), transform 120ms var(--motion-ease)",
  "background-color 90ms var(--motion-color-ease), border-color 90ms var(--motion-color-ease), box-shadow 90ms var(--motion-color-ease), color 90ms var(--motion-color-ease), transform 90ms var(--motion-ease)");
// The focus ring is complete in its first frame: the transition of a focused control leaves box-shadow out.
fam("--ui-focus-transition",
  "background-color 120ms var(--motion-color-ease), border-color 120ms var(--motion-color-ease), color 120ms var(--motion-color-ease), transform 120ms var(--motion-ease)",
  "background-color 90ms var(--motion-color-ease), border-color 90ms var(--motion-color-ease), color 90ms var(--motion-color-ease), transform 90ms var(--motion-ease)");
all("--ui-selection-text", "var(--ui-fg)");
all("--ui-selection-background", "var(--ui-accent-dim)");
q("--ui-selection-border", "rgba(98,198,255,0.45)", "rgba(10,106,230,0.40)", "rgba(155,168,255,0.45)", "rgba(68,80,208,0.40)");
all("--ui-selection-shadow", "none");
fam("--ui-input-min-height", "34px", "30px");
fam("--ui-input-padding", "7px 14px", "6px 10px");
all("--ui-input-text", "var(--ui-fg)");
q("--ui-input-background", "rgba(4,8,18,0.66)", "rgba(255,255,255,0.70)", "rgba(0,0,0,0.28)", "rgba(255,255,255,0.55)");
all("--ui-input-border", "var(--ui-border-control)");
fam("--ui-input-radius", "999px", "6px");
all("--ui-input-shadow", "none");
all("--ui-input-backdrop-filter", "none");
all("--ui-disabled-text", "var(--ui-fg)");
all("--ui-disabled-background", "transparent");
q("--ui-disabled-border", "rgba(255,255,255,0.34)", "rgba(10,20,40,0.44)", "rgba(255,255,255,0.32)", "rgba(17,19,24,0.44)");
all("--ui-disabled-shadow", "none");
q("--ui-disabled-opacity", "0.55", "0.62", "0.55", "0.62");
// Edge of a filled secondary button: 3:1 against its own fill. Primary: glass dark alone needs one, its fill is under 3:1 on the shell.
q("--ui-button-border", "var(--ui-border-control)", "var(--ui-border-control)", "var(--ui-button-outline-border)", "var(--ui-border-control)");
q("--ui-cta-border", "transparent", "transparent", "rgba(255,255,255,0.14)", "transparent");
// Outline and text-only buttons (17.21). Own values: the edge stands on the bare shell (3:1 over the worst backdrop),
// where the field edge has a fill inside it; the hover must be seen without a fill at rest; pressed is darker than hover.
q("--ui-button-outline-border", "rgba(255,255,255,0.56)", "rgba(10,20,40,0.63)", "rgba(255,255,255,0.50)", "rgba(17,19,24,0.58)");
q("--ui-button-quiet-hover", "rgba(255,255,255,0.13)", "rgba(8,88,200,0.17)", "rgba(255,255,255,0.14)", "rgba(68,80,208,0.21)");
q("--ui-button-quiet-pressed", "var(--ui-control-pressed-background)", "rgba(8,88,200,0.26)", "var(--ui-control-pressed-background)", "rgba(68,80,208,0.36)");
all("--ui-readonly-text", "var(--ui-dim)");
all("--ui-readonly-background", "transparent");
all("--ui-readonly-border", "var(--app-border)");
all("--ui-error-text", "var(--ui-fg)");
all("--ui-error-background", "var(--ui-error-tint)");
all("--ui-error-border", "var(--ui-error)");
all("--ui-error-shadow", "0 0 0 1px var(--ui-error)");
all("--ui-table-border", "var(--app-border)");
all("--ui-window-context-group-border", "var(--app-border)");
all("--ui-progress-radius", "999px");
q("--ui-progress-track-background", "rgba(255,255,255,0.10)", "rgba(10,20,40,0.10)", "rgba(255,255,255,0.08)", "rgba(17,19,24,0.10)");
all("--ui-progress-track-border-width", "0px");
all("--ui-progress-track-border", "transparent");
q("--ui-progress-bar-background", "linear-gradient(90deg, #45b2f2 0%, #86d4ff 100%)", "linear-gradient(90deg, #0a62d8 0%, #3d8bf0 100%)", "var(--ui-accent)", "var(--ui-accent)");
all("--ui-progress-bar-shadow", "none");
all("--ui-badge-text", "var(--ui-on-error)");
all("--ui-badge-background", "var(--ui-error-fill)");
all("--ui-badge-shadow", "none");
q("--ui-toggle-halo", "rgba(98,198,255,0.24)", "rgba(8,88,200,0.16)", "rgba(170,181,255,0.22)", "rgba(68,80,208,0.15)");
q("--ui-toggle-halo-pressed", "rgba(98,198,255,0.42)", "rgba(8,88,200,0.30)", "rgba(170,181,255,0.40)", "rgba(68,80,208,0.30)");
q("--ui-dialog-overlay-background", "rgba(2,4,10,0.48)", "rgba(20,40,80,0.30)", "rgba(0,0,0,0.52)", "rgba(17,19,24,0.32)");
all("--ui-dialog-overlay-backdrop-filter", "none");
all("--ui-tree-toggle-color", "var(--ui-fg)");
all("--ui-tree-toggle-hover-color", "var(--ui-fg)");
fam("--ui-tree-label-radius", "14px", "6px");
all("--ui-tree-label-hover-background", "var(--ui-row-hover)");
fam("--ui-window-transform-origin", "50% 60%", "50% 50%");
fam("--ui-window-transition", "box-shadow 220ms var(--motion-color-ease), border-color 220ms var(--motion-color-ease)", "box-shadow 160ms var(--motion-color-ease), border-color 160ms var(--motion-color-ease)");
fam("--ui-window-state-animation", "ui-window-open 450ms var(--motion-spring-morph) both", "ui-window-open 160ms var(--motion-ease) both");
fam("--ui-titlebar-height", "40px", "36px");
fam("--ui-titlebar-padding", "6px 10px", "4px 8px");
all("--ui-titlebar-text", "var(--ui-fg)");
all("--ui-titlebar-focus-text", "var(--ui-fg)");
all("--ui-titlebar-background", "transparent");
all("--ui-titlebar-border", "var(--app-border)");
// The structural sheet draws the separator of a focused title strip in this colour with a rule that outranks the
// package rule, so it has to say what the package rule says: none in liquid, the hairline in glass.
fam("--ui-titlebar-focus-border", "transparent", "var(--app-border)");
all("--ui-titlebar-shadow", "none");
all("--ui-titlebar-focus-shadow", "none");
all("--ui-titlebar-backdrop-filter", "none");
all("--ui-titlebar-focus-background", "transparent");
all("--ui-traffic-order", "2");
fam("--ui-traffic-gap", "6px", "0px");
all("--ui-traffic-hit-size", "24px");
all("--ui-traffic-hit-margin", "0px");
fam("--ui-traffic-hit-radius", "999px", "0px");
fam("--ui-traffic-radius", "999px", "0px");
fam("--ui-traffic-border-width", "1px", "0px");
fam("--ui-traffic-border", "var(--ui-control-border)", "transparent");
all("--ui-traffic-hit-color", "var(--ui-fg)");
fam("--ui-traffic-button-background", "var(--ui-control-background)", "transparent");
all("--ui-traffic-button-shadow", "none");
all("--ui-traffic-dot-shadow", "none");
all("--ui-traffic-dot-inset", "0px");
all("--ui-traffic-glyph-inset", "0px");
all("--ui-traffic-glyph-color", "var(--ui-fg)");
fam("--ui-traffic-glyph-font", "700 14px/1 var(--font-main)", "400 14px/1 var(--font-main)");
all("--ui-traffic-glyph-opacity", "1");
all("--ui-traffic-glyph-hover-opacity", "1");
all("--ui-traffic-glyph-transform", "none");
all("--ui-traffic-glyph-hover-transform", "none");
all("--ui-traffic-hover-transform", "none");
all("--ui-traffic-hover-filter", "none");
all("--ui-traffic-command-filter", "none");
fam("--ui-traffic-glyph-transition", "opacity 120ms var(--motion-color-ease)", "opacity 90ms var(--motion-color-ease)");
fam("--ui-traffic-transition", "background-color 120ms var(--motion-color-ease)", "background-color 90ms var(--motion-color-ease)");
fam("--ui-traffic-command-animation", "ui-press-release 400ms var(--motion-spring-pop) both", "none");
fam("--ui-traffic-command-ring-animation", "ui-pulse-ring 300ms var(--motion-color-ease) both", "none");
all("--ui-traffic-command-ring-shadow", "0 0 0 0 rgba(0,0,0,0)");
all("--ui-traffic-close", "transparent");
all("--ui-traffic-minimize", "transparent");
all("--ui-traffic-maximize", "transparent");
all("--ui-traffic-close-hover", "var(--ui-error-fill)");
all("--ui-traffic-minimize-hover", "var(--app-surface-hover)");
all("--ui-traffic-maximize-hover", "var(--app-surface-hover)");
all("--ui-traffic-close-glyph", "'\\00D7'");
all("--ui-traffic-minimize-glyph", "'\\2013'");
all("--ui-traffic-maximize-glyph", "''");
all("--ui-taskbar-preview-action-background", "var(--ui-control-background)");
all("--ui-taskbar-preview-action-border", "var(--ui-control-border)");
fam("--ui-taskbar-preview-action-radius", "999px", "6px");
fam("--ui-taskbar-preview-action-transition", "background-color 120ms var(--motion-color-ease)", "background-color 90ms var(--motion-color-ease)");
all("--ui-taskbar-preview-action-hover-background", "var(--app-surface-hover)");
all("--ui-taskbar-preview-action-hover-border", "var(--app-border-strong)");
all("--ui-taskbar-preview-action-hover-transform", "none");
all("--ui-taskbar-preview-meta-color", "var(--ui-fg)");
all("--ui-taskbar-preview-status-color", "var(--ui-fg)");
fam("--ui-taskbar-bottom", "16px", "12px");
all("--ui-overlay-background", "var(--app-surface)");
all("--ui-overlay-border", "var(--ui-rim)");
all("--ui-overlay-shadow", "var(--ui-shadow-2)");
fam("--ui-overlay-backdrop-filter", "blur(28px) saturate(160%)", "blur(44px) saturate(125%)");
all("--ui-overlay-active-background", "var(--ui-accent-dim)");
all("--ui-overlay-active-border", "var(--ui-selection-border)");
all("--ui-overlay-active-shadow", "var(--ui-shadow-3)");
all("--ui-command-selection-text", "var(--ui-fg)");
all("--ui-command-selection-background", "var(--ui-accent-dim)");
all("--ui-command-selection-border", "transparent");
all("--ui-command-selection-shadow", "none");
all("--ui-resize-indicator-background", "rgba(var(--ui-accent-rgb), 0.60)");
all("--ui-resize-indicator-shadow", "none");
fam("--ui-resize-indicator-transition", "opacity 120ms var(--motion-color-ease)", "opacity 90ms var(--motion-color-ease)");
all("--ui-resize-active-transform", "none");
all("--ui-reduced-motion-animation", "none");
all("--ui-reduced-motion-transition", "opacity 80ms linear");
all("--simple-tab-pill-background", "var(--ui-accent-dim)");

// ---- composite paint tokens used by the family widget files (widget CSS defines no tokens) ----
q("--ui-well-layer", "linear-gradient(rgba(4,8,18,0.40), rgba(4,8,18,0.40))", "linear-gradient(rgba(255,255,255,0.70), rgba(255,255,255,0.70))", "linear-gradient(rgba(8,9,12,0.42), rgba(8,9,12,0.42))", "linear-gradient(rgba(255,255,255,0.50), rgba(255,255,255,0.50))");
// A card on the wallpaper (outside any shell): in glass dark its edge reaches 2:1 against the wallpaper and its fill is a little lighter.
q("--ui-card-open-rim", "var(--ui-rim)", "var(--ui-rim)", "rgba(255,255,255,0.28)", "var(--ui-rim)");
q("--ui-card-open-well", "var(--ui-well-layer)", "var(--ui-well-layer)", "linear-gradient(rgba(8,9,12,0.14), rgba(8,9,12,0.14))", "var(--ui-well-layer)");
// Hover of a chosen item or of a field with an error: a layer over its own fill, so the marks of the state stay.
q("--ui-hover-layer", "linear-gradient(rgba(255,255,255,0.07), rgba(255,255,255,0.07))", "linear-gradient(rgba(10,20,40,0.07), rgba(10,20,40,0.07))", "linear-gradient(rgba(255,255,255,0.07), rgba(255,255,255,0.07))", "linear-gradient(rgba(17,19,24,0.07), rgba(17,19,24,0.07))");
q("--ui-error-layer", "linear-gradient(rgba(255,185,185,0.08), rgba(255,185,185,0.08))", "linear-gradient(rgba(156,15,26,0.08), rgba(156,15,26,0.08))", "linear-gradient(rgba(255,138,138,0.08), rgba(255,138,138,0.08))", "linear-gradient(rgba(161,22,29,0.08), rgba(161,22,29,0.08))");
// A stroked chevron like the other icons: two short strokes, each a band across a 5 px box.
const chev = c => `linear-gradient(45deg, rgba(0,0,0,0) 40%, ${c} 40%, ${c} 60%, rgba(0,0,0,0) 60%), linear-gradient(135deg, rgba(0,0,0,0) 40%, ${c} 40%, ${c} 60%, rgba(0,0,0,0) 60%)`;
q("--ui-dropdown-chevron", chev("#f3f7ff"), chev("#0a1428"), chev("#eeeef1"), chev("#111318"));
const handle = (c, z) => `linear-gradient(45deg, ${z} 36%, ${c} 42%, ${c} 58%, ${z} 64%)`;
q("--ui-search-handle", handle("#f3f7ff", "rgba(243,247,255,0)"), handle("#0a1428", "rgba(10,20,40,0)"), handle("#eeeef1", "rgba(238,238,241,0)"), handle("#111318", "rgba(17,19,24,0)"));
const box = c => `linear-gradient(${c}, ${c}), linear-gradient(${c}, ${c}), linear-gradient(${c}, ${c}), linear-gradient(${c}, ${c})`;
q("--ui-maximize-glyph", box("#f3f7ff"), box("#0a1428"), box("#eeeef1"), box("#111318"));
// Minimise is one line, close two crossing strokes; drawn, so they centre like the box and do not depend on font metrics.
const line1 = c => `linear-gradient(${c}, ${c})`;
const cross = c => `linear-gradient(45deg, rgba(0,0,0,0) 45%, ${c} 45%, ${c} 55%, rgba(0,0,0,0) 55%), linear-gradient(135deg, rgba(0,0,0,0) 45%, ${c} 45%, ${c} 55%, rgba(0,0,0,0) 55%)`;
q("--ui-minimize-glyph", line1("#f3f7ff"), line1("#0a1428"), line1("#eeeef1"), line1("#111318"));
q("--ui-close-glyph", cross("#f3f7ff"), cross("#0a1428"), cross("#eeeef1"), cross("#111318"));
q("--ui-close-glyph-on-error", cross("#1f0306"), cross("#ffffff"), cross("#ffffff"), cross("#ffffff"));
const bar = c => `linear-gradient(${c}, ${c})`;
q("--ui-toast-bar-info", bar("#7fd1ff"), bar("#0046a8"), bar("#aab5ff"), bar("#323cae"));
q("--ui-toast-bar-success", bar("#4be3a4"), bar("#005a3a"), bar("#4fd6a0"), bar("#0a6040"));
q("--ui-toast-bar-warning", bar("#ffc861"), bar("#703d00"), bar("#f5c063"), bar("#784400"));
q("--ui-toast-bar-error", bar("#ffb9b9"), bar("#9c0f1a"), bar("#ff8a8a"), bar("#a1161d"));
const fade = (rgb, dir) => `linear-gradient(${dir}, rgba(${rgb},0.9) 0%, rgba(${rgb},0) 100%)`;
q("--ui-scroll-fade-top", fade("10,15,30", "180deg"), fade("251,253,255", "180deg"), fade("16,17,21", "180deg"), fade("252,252,253", "180deg"));
q("--ui-scroll-fade-bottom", fade("10,15,30", "0deg"), fade("251,253,255", "0deg"), fade("16,17,21", "0deg"), fade("252,252,253", "0deg"));
q("--ui-full-inner-glow", "rgba(255,255,255,0.06)", "rgba(255,255,255,0.40)", "rgba(255,255,255,0.05)", "rgba(255,255,255,0.05)");

// ---- tokens behind the inline styles of src/app/ui.render/html_widgets.spl ----
all("--ui-input-focused-border", "1px solid var(--ui-focus-ring)");
all("--ui-input-focused-outline", "2px solid transparent");
all("--ui-button-pressed-background", "var(--ui-accent-dim)");
all("--ui-button-pressed-text", "var(--ui-fg)");
// Pressed: an accent edge in the dark configs. 3:1 on screen, not only by value: the liquid press scales the button, which thins the 1 px line.
q("--ui-button-pressed-border", "rgba(98,198,255,0.96)", "rgba(10,20,40,0.88)", "rgba(185,194,255,0.90)", "var(--ui-button-outline-border)");
all("--ui-dropdown-item-text", "var(--ui-fg)");
all("--ui-dropdown-item-hover-background", "var(--ui-row-hover)");
all("--ui-dropdown-item-hover-text", "var(--ui-fg)");
all("--ui-dropdown-item-selected-background", "var(--ui-accent-dim)");
all("--ui-dropdown-item-selected-text", "var(--ui-fg)");
fam("--ui-dropdown-item-padding", "7px 14px", "5px 10px");
fam("--ui-dropdown-item-radius", "14px", "6px");
all("--ui-dropdown-item-font-size", "14px");
all("--ui-dropdown-popup-background", "var(--ui-solid-elevated)");
all("--ui-dropdown-popup-border", "1px solid var(--ui-rim)");
fam("--ui-dropdown-popup-radius", "20px", "8px");
fam("--ui-dropdown-popup-padding", "6px", "4px");
all("--ui-internal-window-background", "var(--app-surface-elevated)");
all("--ui-internal-window-border", "1px solid var(--ui-rim)");
fam("--ui-internal-window-radius", "26px", "12px");
fam("--ui-internal-window-title-padding", "10px 16px", "8px 12px");
all("--ui-internal-window-title-background", "transparent");
all("--ui-internal-window-title-text", "var(--ui-fg)");
fam("--ui-internal-window-content-padding", "8px 16px 14px 16px", "10px 12px 10px 12px");

// ---- switch (changed from the brief after rendering: see brief section 17) ----
q("--ui-switch-track-off", "rgba(10,15,30,0.45)", "rgba(10,28,60,0.13)", "var(--ui-control-background)", "rgba(17,19,24,0.15)");
q("--ui-switch-track-off-hover", "rgba(26,34,54,0.50)", "rgba(10,28,60,0.20)", "var(--ui-control-hover-background)", "rgba(17,19,24,0.22)");
q("--ui-switch-border-off", "rgba(255,255,255,0.60)", "rgba(10,20,40,0.62)", "rgba(255,255,255,0.44)", "rgba(17,19,24,0.58)");
q("--ui-switch-thumb-off", "#8493a8", "#ffffff", "#a7acb9", "#ffffff");
q("--ui-switch-thumb-border", "transparent", "#586880", "transparent", "#585d6a");

q("--ui-glint-glow", "radial-gradient(26% 100% at 28% 0%, rgba(255,255,255,0.20) 0%, rgba(255,255,255,0) 100%)", "radial-gradient(26% 100% at 28% 0%, rgba(255,255,255,0.60) 0%, rgba(255,255,255,0) 100%)", "linear-gradient(rgba(255,255,255,0), rgba(255,255,255,0))", "linear-gradient(rgba(255,255,255,0), rgba(255,255,255,0))");
q("--ui-caustic-glow", "radial-gradient(26% 100% at 70% 100%, rgba(98,198,255,0.14) 0%, rgba(98,198,255,0) 100%)", "radial-gradient(26% 100% at 70% 100%, rgba(10,106,230,0.20) 0%, rgba(10,106,230,0) 100%)", "none", "none");
q("--ui-thumb-highlight", "radial-gradient(70% 70% at 34% 26%, rgba(255,255,255,0.16) 0%, rgba(255,255,255,0) 100%)", "radial-gradient(70% 70% at 34% 26%, #ffffff 0%, rgba(255,255,255,0) 100%)", "none", "none");
q("--ui-thumb-color-on", "#04121f", "#ffffff", "#ffffff", "#ffffff");
q("--ui-field-border", "rgba(255,255,255,0.16)", "rgba(10,20,40,0.16)", "rgba(255,255,255,0.14)", "rgba(17,19,24,0.18)");
// ---- app glyphs: original 16 px line drawings as SVG data URIs (stroke = the theme's foreground) ----
const svg = (c, body) => `url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16' fill='none' stroke='%23${c}' stroke-width='1.5' stroke-linecap='round' stroke-linejoin='round'%3E${body}%3C/svg%3E")`;
const GLYPH = {
  files: "%3Cpath d='M2 4.5a1 1 0 0 1 1-1h3l1.5 1.5H13a1 1 0 0 1 1 1V12a1 1 0 0 1-1 1H3a1 1 0 0 1-1-1z'/%3E",
  terminal: "%3Crect x='2' y='3' width='12' height='10' rx='2'/%3E%3Cpath d='M5 6.5 7 8 5 9.5M8.5 10H11'/%3E",
  editor: "%3Cpath d='M4 2.5h5l3 3V13a.5.5 0 0 1-.5.5h-7A.5.5 0 0 1 4 13z'/%3E%3Cpath d='M6.5 8h3M6.5 10.5h3'/%3E",
  inspector: "%3Cpath d='M2.5 5h6M11.5 5h2M2.5 11h2M7.5 11h6'/%3E%3Ccircle cx='10' cy='5' r='1.5'/%3E%3Ccircle cx='6' cy='11' r='1.5'/%3E",
  browser: "%3Ccircle cx='8' cy='8' r='5.5'/%3E%3Cpath d='M2.5 8h11M8 2.5c-2 1.6-2 9.400 0 11M8 2.5c2 1.6 2 9.400 0 11'/%3E",
};
Object.assign(GLYPH, {
  home: "%3Cpath d='M2.5 7.5 8 3l5.5 4.500V13a.5.5 0 0 1-.5.5H3a.5.5 0 0 1-.5-.5z'/%3E%3Cpath d='M6.5 13.500V10h3v3.500'/%3E",
  search: "%3Ccircle cx='7' cy='7' r='4.5'/%3E%3Cpath d='M10.500 10.500 13.500 13.500'/%3E",
  profile: "%3Ccircle cx='8' cy='5.5' r='2.5'/%3E%3Cpath d='M3 13.500c.6-2.600 2.600-4 5-4s4.400 1.400 5 4'/%3E",
  generic: "%3Crect x='3' y='3' width='10' height='10' rx='2.5'/%3E%3Ccircle cx='8' cy='8' r='1'/%3E",
});
Object.assign(GLYPH, {
  help: "%3Ccircle cx='8' cy='8' r='5.5'/%3E%3Cpath d='M6.300 6.300a1.800 1.800 0 1 1 2.600 1.600c-.6.300-.9.700-.9 1.300M8 11.200v.1'/%3E",
  info: "%3Ccircle cx='8' cy='8' r='5.5'/%3E%3Cpath d='M8 7.300v3.500M8 5.200v.1'/%3E",
  empty: "%3Cpath d='M2.500 9.500 4.300 4a.8.800 0 0 1 .8-.5h5.800a.8.800 0 0 1 .8.500l1.800 5.500V12a.5.500 0 0 1-.5.500H3a.5.500 0 0 1-.5-.5z'/%3E%3Cpath d='M2.500 9.500h3.200l.8 1.500h3l.8-1.500h3.200'/%3E",
  star: "%3Cpath d='M8 2.500 9.700 6l3.800.5-2.800 2.600.7 3.800L8 11.100l-3.400 1.800.7-3.800L2.500 6.500 6.300 6z'/%3E",
  tag: "%3Cpath d='M2.500 3.500a1 1 0 0 1 1-1h4l6 6-5 5-6-6z'/%3E%3Ccircle cx='5.500' cy='5.500' r='.800'/%3E",
  layers: "%3Cpath d='M8 2.500 13.500 5.500 8 8.500 2.500 5.500z'/%3E%3Cpath d='M2.500 8.500 8 11.500l5.500-3M2.500 11 8 14l5.500-3'/%3E",
});
GLYPH.settings = GLYPH.inspector;
// Every label in these themes is --ui-fg in every state, so a glyph in that colour follows the text of active and inactive items alike.
const FG = ["f3f7ff", "0a1428", "eeeef1", "111318"];
for (const [k, body] of Object.entries(GLYPH)) q("--ui-glyph-" + k, ...FG.map(c => svg(c, body)));

// The Electron bridge styles MDI window titles with --ui-font-label.
all("--ui-font-label", "var(--font-main)");
q("--ui-label-plate", "rgba(0,0,0,0)", "rgba(0,0,0,0)", "rgba(0,0,0,0)", "rgba(0,0,0,0)");
q("--ui-control-selected-background", "rgba(27,55,76,0.57)", "rgba(177,208,248,0.52)", "var(--ui-accent-dim)", "var(--ui-accent-dim)");
// A pressed plain or primary-less button. Dark configs: between rest and hover, with the selection edge; the darker common fill read as a text field.
q("--ui-button-pressed-background", "rgba(47,50,59,0.55)", "var(--ui-control-pressed-background)", "rgba(255,255,255,0.13)", "var(--ui-control-pressed-background)");
q("--ui-control-pressed-background", "rgba(3,7,15,0.59)", "rgba(190,203,222,0.88)", "var(--ui-state-pressed)", "rgba(192,197,212,0.90)");
module.exports = { T, THEMES: ["liquid_dark", "liquid_light", "glass_dark", "glass_light"] };
