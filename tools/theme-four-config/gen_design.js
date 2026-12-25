"use strict";
// Writes config/themes/raw/{liquid_glass,glass}/DESIGN.md from the token table, so the documents cannot drift from base.css.
const fs = require("fs"); const path = require("path");
const repo = path.resolve(__dirname, "../..");
const { T } = require("./tokens");
const v = (name, i) => T[name][i];
function doc(family) {
  const L = family === "liquid"; const d = L ? 0 : 2, l = L ? 1 : 3;
  const ids = L ? ["liquid_dark", "liquid_light"] : ["glass_dark", "glass_light"];
  const names = L ? ["Ink drop", "Pearl drop"] : ["Graphite pane", "Porcelain pane"];
  const shape = L ? { xs: 6, sm: 10, md: 14, lg: 20, xl: 26, blur: [12, 28, 40], ior: 1490, bevel: 8, disp: 28, fres: 780, spec: 36 }
    : { xs: 4, sm: 6, md: 8, lg: 12, xl: 16, blur: [20, 44, 56], ior: 1520, bevel: 2, disp: 0, fres: 520, spec: 96 };
  const colors = i => ["--ui-bg", "--app-bg", "--ui-fg", "--ui-dim", "--ui-accent", "--ui-accent-cta", "--app-surface", "--app-content-well", "--app-surface-elevated", "--ui-error", "--ui-success", "--ui-warning", "--ui-focus-ring"]
    .map(n => `    ${n.replace(/^--/, "").replace(/-/g, "_")}: '${v(n, i)}'`).join("\n");
  return `---
name: ${L ? "Liquid" : "Glass"}
family: ${family}
design_brief: doc/05_design/theme_pro_four_config.md
variants:
  - ${ids[1]} (${names[1]})
  - ${ids[0]} (${names[0]})
optical:
  ior_milli: ${shape.ior}
  bevel_px: ${shape.bevel}
  dispersion_milli: ${shape.disp}
  fresnel_milli: ${shape.fres}
  specular_power: ${shape.spec}
  min_contrast_milli: 7000
colors:
  ${ids[1]}:
${colors(l)}
  ${ids[0]}:
${colors(d)}
typography:
  font_main: '${v("--font-main", d)}'
  font_code: '${v("--font-code", d)}'
  font_size_base: 14px
  line_height: 1.5
  font_weight_normal: 400
  font_weight_bold: 700
rounded:
  xs: ${shape.xs}px
  sm: ${shape.sm}px
  md: ${shape.md}px
  lg: ${shape.lg}px
  xl: ${shape.xl}px
  pill: 999px
spacing:
  xs: 4px
  sm: 8px
  md: 12px
  lg: 16px
  xl: 24px
blur:
  subtle: ${shape.blur[0]}px
  surface: ${shape.blur[1]}px
  elevated: ${shape.blur[2]}px
  saturation: '${v("--glass-backdrop-saturation", d)}'
motion:
  fast: ${v("--motion-fast", d)}
  normal: ${v("--motion-normal", d)}
  slow: ${v("--motion-slow", d)}
  ease: '${v("--motion-ease", d)}'
  exit: '${v("--motion-exit", d)}'
  move: '${v("--motion-move", d)}'
---

## Idea

${L
    ? "A thick, clear, tinted drop poured on the desktop. Large concentric radii, capsule controls, a chromatic tint at low alpha, and a backdrop that keeps the colour of whatever is behind it (blur 28 px, saturation 180%)."
    : "A thin, frosted, cut architectural pane. Tight radii (12 / 8 / 6), rectangular controls, a neutral tint at higher alpha, and a backdrop that turns the desktop into a slow gradient (blur 44 px, saturation 125%)."}

This file is the raw reference of the \`${ids[0]}\` and \`${ids[1]}\` packages. The normative design, with every token, state and motion track, is \`doc/05_design/theme_pro_four_config.md\`; the values above are written from the same table as \`base.css\` and \`shape.css\`.

## What makes it ${L ? "liquid" : "glass"}, without relying on blur

| Cue | ${L ? "Liquid" : "Glass"} |
|---|---|
| Geometry | ${L ? "Window and panel radius 26 px, wells 20 px, rows 14 px, controls and bars are capsules" : "Window and panel radius 12 px, dialogs 16 px, wells 8 px, controls 6 px"} |
| Rim | ${L ? "1 px white rim; an off-centre glint on the top edge that fades towards the corners; an accent caustic on the bottom edge" : "1 px white rim with a dark 1 px keyline outside it; a straight glint across the full top edge"} |
| Sheen | ${L ? "A soft radial pool of light from the top-left" : "A hard-edged diagonal glare band, on the focused surface only"} |
| Shadow | ${L ? "Soft, long, tinted by the desktop" : "Short and neutral, always with the keyline"} |
| Accent | ${L ? "Azure" : "Indigo"} (\`${v("--ui-accent", d)}\` dark, \`${v("--ui-accent", l)}\` light) |
| Window controls | ${L ? "Three separate capsules at the right end of the titlebar" : "One capsule divided into three segments at the right end of the titlebar"}; neutral fills, glyphs only, close turns to the error fill on hover |
| Motion | ${L ? "Springs with a small overshoot on position and size; pills and thumbs stretch; 120 / 220 / 360 ms" : "No overshoot; short decelerations; rigid slides; a glare sweep instead of a pulse ring; 90 / 160 / 240 ms"} |

## Material layers

| Layer | Token | ${ids[0]} | ${ids[1]} |
|---|---|---|---|
| Shell (windows, bars, dock) | \`--app-surface\` | \`${v("--app-surface", d)}\` | \`${v("--app-surface", l)}\` |
| Well (content, lists, tables) | \`--app-content-well\` | \`${v("--app-content-well", d)}\` | \`${v("--app-content-well", l)}\` |
| Secondary well (trays, headers) | \`--app-content-well-secondary\` | \`${v("--app-content-well-secondary", d)}\` | \`${v("--app-content-well-secondary", l)}\` |
| Elevated (dialogs, menus, toasts) | \`--app-surface-elevated\` | \`${v("--app-surface-elevated", d)}\` | \`${v("--app-surface-elevated", l)}\` |

Body text sits only on a well or an elevated surface, where it keeps at least 7:1 against any backdrop; labels on the shell keep at least 4.5:1. Each floating surface has exactly one backdrop filter; everything inside it has none. With reduced transparency the layers become the solid \`--ui-solid-*\` colours and the rim, glint, shadow and geometry stay.

## Rules

- Window controls are geometric capsules with neutral fills. No coloured dots.
- The dock does not magnify: hover is ${L ? "a 2 px lift and a fill change" : "a fill change"}, and neighbours do not move.
- Keyboard focus is a two-layer ring (a 2 px gap in the surface colour, then a 2 px ring), drawn as a shadow so it follows the radius.
- All motion is a function of time since its trigger, so any frame can be reproduced; reduced motion removes every transform and keeps 80 ms opacity fades.
`;
}
fs.mkdirSync(path.join(repo, "config/themes/raw/glass"), { recursive: true });
const check = process.argv.includes("--check");
let drift = 0;
for (const [rel, fam] of [["config/themes/raw/liquid_glass/DESIGN.md", "liquid"], ["config/themes/raw/glass/DESIGN.md", "glass"]]) {
  const file = path.join(repo, rel); const text = doc(fam);
  if (check) { if (fs.readFileSync(file, "utf8") !== text) { drift++; console.log("DIFFERS " + rel); } } else fs.writeFileSync(file, text);
}
if (check) { console.log(drift ? `DESIGN.md: ${drift} file(s) differ` : "both DESIGN.md files match the generator"); process.exit(drift ? 1 : 0); }
console.log("wrote DESIGN.md x2");
