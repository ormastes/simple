"use strict";
// Recomputes the contrast table of brief section 12 from base.css token values.
//   node tools/theme-four-config/contrast.js [--min]
const fs = require("fs"); const path = require("path");
const args = process.argv.slice(2);
const root = path.resolve(__dirname, "../..");
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
const WALL = { liquid_dark: ["#060a18", "#3b6fe0"], liquid_light: ["#7fb6f2", "#f4f9ff"], glass_dark: ["#0b0c10", "#4f5bd5"], glass_light: ["#9aa3ea", "#f7f6f3"] };
function tokens(theme, over) {
  const css = fs.readFileSync(path.join(root, `config/themes/${theme}/base.css`), "utf8");
  const t = {}; for (const m of css.matchAll(/^\s*(--[\w-]+)\s*:\s*(.*?);\s*$/gm)) t[m[1]] = m[2];
  Object.assign(t, over || {});
  const res = (v, d = 0) => d > 8 ? v : v.replace(/var\((--[\w-]+)\)/g, (_, n) => res(t[n] || "", d + 1));
  return n => res(t[n] || "");
}
function parse(c) {
  c = c.trim();
  let m = /^#([0-9a-f]{6})$/i.exec(c); if (m) { const n = parseInt(m[1], 16); return [n >> 16, (n >> 8) & 255, n & 255, 1]; }
  m = /^rgba?\(([^)]+)\)$/.exec(c); if (m) { const p = m[1].split(",").map(Number); return [p[0], p[1], p[2], p.length > 3 ? p[3] : 1]; }
  if (c === "transparent") return [0, 0, 0, 0];
  throw new Error("colour? " + c);
}
const over = (top, bot) => { const a = top[3]; return [0, 1, 2].map(i => top[i] * a + bot[i] * (1 - a)).concat(1); };
const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
const lum = c => 0.2126 * lin(c[0]) + 0.7152 * lin(c[1]) + 0.0722 * lin(c[2]);
const ratio = (a, b) => { const x = lum(a), y = lum(b); return (Math.max(x, y) + 0.05) / (Math.min(x, y) + 0.05); };
function sheenAlpha(v) {
  // Liquid stacks radial pools, so a label can sit under their sum; glass has one band at a time.
  const layers = v.split(/,\s*(?=(?:radial|linear)-gradient)/).map(l => Math.max(0, ...[...l.matchAll(/rgba\(255,\s*255,\s*255,\s*([\d.]+)\)/g)].map(m => Number(m[1]))));
  return v.includes("radial-gradient") ? Math.min(1, layers.reduce((a, b) => a + b, 0)) : Math.max(0, ...layers);
}

function table(theme, overrides) {
  const T = tokens(theme, overrides); const c = n => parse(T(n));
  const dark = theme.endsWith("dark");
  const cols = { worst: parse(dark ? "#ffffff" : "#000000"), wallDark: parse(WALL[theme][0]), wallBright: parse(WALL[theme][1]), reduced: null };
  const sheen = [255, 255, 255, sheenAlpha(T("--ui-sheen"))];
  const rows = [];
  const row = (name, need, fn) => rows.push({ name, need, vals: Object.fromEntries(Object.entries(cols).map(([k, bd]) => {
    const shell = bd ? over(c("--app-surface"), bd) : c("--ui-solid-shell");
    const well = bd ? over(c("--app-content-well"), shell) : c("--ui-solid-well");
    const well2 = bd ? over(c("--app-content-well-secondary"), shell) : c("--ui-solid-shell");
    const elev = bd ? over(c("--app-surface-elevated"), bd) : c("--ui-solid-elevated");
    return [k, fn({ shell, well, well2, elev })];
  })) });
  const on = (fg, bgf) => s => ratio(c(fg), bgf(s));
  const st = (layer, basef) => s => over(c(layer), basef(s));
  // The control edge is translucent: it is drawn over the surface it is compared with, so it follows the backdrop.
  const edge = bgf => s => ratio(over(c("--ui-border-control"), bgf(s)), bgf(s));
  // A label on the shell sits on its plate (transparent in glass); controls bring their own fill.
  const W = s => s.well, S = s => s.shell, E = s => s.elev, P = s => over(c("--ui-label-plate"), s.shell);
  row("Body text on reading well", 7, on("--ui-fg", W));
  row("Body text on selected row (well)", 7, on("--ui-fg", st("--ui-accent-dim", W)));
  row("Input text in field (well + input fill)", 7, on("--ui-fg", st("--ui-input-background", W)));
  row("Body text on elevated surface", 7, on("--ui-fg", E));
  row("Body text on selected item (elevated)", 7, on("--ui-fg", st("--ui-accent-dim", E)));
  row("Secondary text on well", 4.5, on("--ui-dim", W));
  row("Placeholder in field", 4.5, on("--ui-dim", st("--ui-input-background", W)));
  row("Secondary text on elevated", 4.5, on("--ui-dim", E));
  row("Label on chrome (on its plate)", 4.5, on("--ui-fg", P));
  // A status chip on the shell: on the plate in liquid, on its own tint in glass (which has no plate).
  for (const k of ["info", "success", "warning", "error"]) row(`Status chip label on chrome (${k})`, 4.5, s => ratio(c("--ui-fg"), c("--ui-label-plate")[3] > 0 ? P(s) : over(c("--ui-chip-" + k), s.shell)));
  // Status text, breadcrumbs and captions use the secondary colour on the shell, too.
  row("Secondary text on chrome (on its plate)", 4.5, on("--ui-dim-on-shell", P));
  row("Secondary text on chrome under top sheen", 4.5, s => ratio(c("--ui-dim-on-shell"), over(sheen, P(s))));
  row("Label on chrome under top sheen", 4.5, s => ratio(c("--ui-fg"), over(sheen, P(s))));
  row("Label on secondary well", 4.5, on("--ui-fg", s => s.well2));
  row("Tab label, hovered, on its tray", 4.5, on("--ui-fg", st("--ui-tab-hover", s => s.well2)));
  row("Tab label, pressed, on its tray", 4.5, on("--ui-fg", st("--ui-tab-pressed", s => s.well2)));
  // The focus ring of a field has the field fill inside and the surface it stands on outside.
  row("Field focus ring against the field fill", 3, on("--ui-focus-ring", st("--ui-input-background", W)));
  row("Field focus ring against the well", 3, on("--ui-focus-ring", W));
  // Outside the ring is its own dark edge where the theme has one, the shell otherwise.
  row("Field focus ring against what is outside it on chrome", 3, s => ratio(c("--ui-focus-ring"), /,\s*0 0 0 3px/.test(T("--ui-field-focus-shadow")) ? c("--ui-focus-gap") : s.shell));
  const SH = s => over(sheen, s.shell);
  row("Control label, rest, on chrome under sheen", 4.5, on("--ui-fg", st("--ui-control-background", SH)));
  row("Control label, hover, on chrome under sheen", 4.5, on("--ui-fg", st("--ui-control-hover-background", SH)));
  row("Control label, selected, on chrome under sheen", 4.5, on("--ui-fg", st("--ui-control-selected-background", SH)));
  row("Control label, rest, on chrome", 4.5, on("--ui-fg", st("--ui-control-background", S)));
  row("Control label, hover, on chrome", 4.5, on("--ui-fg", st("--ui-control-hover-background", S)));
  row("Control label, pressed, on chrome", 4.5, on("--ui-fg", st("--ui-control-pressed-background", S)));
  row("Control label, selected, on chrome", 4.5, on("--ui-fg", st("--ui-control-selected-background", S)));
  // A field can sit on the thin shell (a search bar on a toolbar): its own fill has to carry it.
  row("Input text in field on chrome", 7, on("--ui-fg", st("--ui-input-background", S)));
  row("Placeholder in field on chrome", 4.5, on("--ui-dim", st("--ui-input-background", S)));
  row("Field edge against the field fill, on chrome", 3, edge(st("--ui-input-background", S)));
  row("Control label, rest, on well", 4.5, on("--ui-fg", st("--ui-control-background", W)));
  row("Control label, hover, on well", 4.5, on("--ui-fg", st("--ui-control-hover-background", W)));
  row("Control label, pressed, on well", 4.5, on("--ui-fg", st("--ui-control-pressed-background", W)));
  row("Control label, rest, on elevated", 4.5, on("--ui-fg", st("--ui-control-background", E)));
  row("Control label, hover, on elevated", 4.5, on("--ui-fg", st("--ui-control-hover-background", E)));
  row("Row hover on well", 7, on("--ui-fg", st("--ui-row-hover", W)));
  row("Accent ink on well", 4.5, on("--ui-accent-fg", W));
  row("Accent ink on elevated", 4.5, on("--ui-accent-fg", E));
  row("Error text on well", 4.5, on("--ui-error", W));
  row("Error text on elevated", 4.5, on("--ui-error", E));
  row("Error text in error field", 4.5, on("--ui-error", st("--ui-error-tint", W)));
  row("Success text on well", 4.5, on("--ui-success", W));
  row("Warning text on well", 4.5, on("--ui-warning", W));
  row("Status chip label (worst of 4)", 4.5, s => Math.min(...["info", "success", "warning", "error"].map(k => ratio(c("--ui-fg"), over(c("--ui-chip-" + k), s.well)))));
  row("Control border on well", 3, edge(W));
  row("Control border on field fill", 3, edge(st("--ui-input-background", W)));
  // Outline and text-only buttons (17.21) and the pressed steps of the 2026-12-23 review (17.22).
  const edgeOf = (tok, bgf) => s => ratio(over(c(tok), bgf(s)), bgf(s));
  for (const [where, f] of [["chrome", S], ["well", W], ["elevated", E]]) {
    row(`Quiet button label, hover, on ${where}`, 4.5, on("--ui-fg", st("--ui-button-quiet-hover", f)));
    row(`Quiet button label, pressed, on ${where}`, 4.5, on("--ui-fg", st("--ui-button-quiet-pressed", f)));
    row(`Outline button edge on ${where}`, 3, edgeOf("--ui-button-outline-border", f));
  }
  row("Title button glyph and dock label, pressed, on chrome", 4.5, on("--ui-fg", st("--ui-chrome-pressed", S)));
  row("Title button glyph and dock label, pressed, on chrome under sheen", 4.5, on("--ui-fg", st("--ui-chrome-pressed", SH)));
  // The hover layer of a chosen item lies over its fill; 0.07 of the text colour's side at most.
  for (const [n, s0] of [["chrome", S], ["well", W], ["elevated", E]]) row(`Selected item label, hover, on ${n}`, 4.5, s => ratio(c("--ui-fg"), over(parse(/rgba\([^)]*\)/.exec(T("--ui-hover-layer"))[0]), over(c("--ui-accent-dim"), s0(s)))));
  row("Selected item label, pressed, on chrome", 4.5, on("--ui-fg", st("--ui-selected-pressed", S)));
  row("Selected item label, pressed, on well", 4.5, on("--ui-fg", st("--ui-selected-pressed", W)));
  row("Selected item label, pressed, on its tray", 4.5, on("--ui-fg", st("--ui-selected-pressed", s => s.well2)));
  row("Row label, pressed, on well", 4.5, on("--ui-fg", st("--ui-row-pressed", W)));
  row("Row label, pressed, on elevated", 4.5, on("--ui-fg", st("--ui-row-pressed", E)));
  for (const [where, f] of [["chrome", S], ["well", W], ["elevated", E]]) row(`Button edge on its fill, on ${where}`, 3, edgeOf("--ui-button-border", st("--ui-control-background", f)));
  for (const [where, f] of [["chrome", S], ["well", W], ["elevated", E]]) row(`Pressed button edge on its fill, on ${where}`, 3, edgeOf("--ui-button-pressed-border", st("--ui-button-pressed-background", f)));
  row("Off switch edge on chrome", 3, edgeOf("--ui-switch-border-off", S));
  row("Off switch edge on well", 3, edgeOf("--ui-switch-border-off", W));
  const fixed = (name, need, a, b) => rows.push({ name, need, vals: Object.fromEntries(Object.keys(cols).map(k => [k, ratio(c(a), c(b))])) });
  fixed("Primary label rest", 4.5, "--ui-accent-text", "--ui-accent-cta");
  fixed("Primary label hover", 4.5, "--ui-accent-text", "--ui-accent-cta-hover");
  fixed("Primary label pressed", 4.5, "--ui-accent-text", "--ui-accent-cta-pressed");
  fixed("Destructive label rest", 4.5, "--ui-on-error", "--ui-error-fill");
  fixed("Destructive label hover", 4.5, "--ui-on-error", "--ui-error-fill-hover");
  fixed("Destructive label pressed", 4.5, "--ui-on-error", "--ui-error-fill-pressed");
  fixed("Focus ring vs gap", 3, "--ui-focus-ring", "--ui-focus-gap");
  fixed("Switch thumb vs on-track", 3, "--ui-thumb-color-on", "--ui-accent-cta");
  return rows;
}
if (require.main === module) {
let fail = 0;
for (const theme of THEMES) {
  const rows = table(theme);
  console.log("## " + theme);
  for (const r of rows) {
    const v = Object.values(r.vals); const min = Math.min(...v); const bad = min < r.need;
    if (bad) fail++;
    if (!args.includes("--min") || bad || min < r.need * 1.12) console.log(`${bad ? "FAIL" : "    "} ${r.name.padEnd(42)} need ${String(r.need).padEnd(4)} ${v.map(x => x.toFixed(2).padStart(6)).join(" ")}`);
  }
}
console.log(fail ? `FAILED rows: ${fail}` : "all rows meet the Need column");
}
module.exports = { table };
