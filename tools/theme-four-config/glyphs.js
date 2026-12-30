"use strict";
// App glyphs for window managers that cannot read SVG: the line drawings of the --ui-glyph-* tokens, flattened
// once into polylines. One table for all themes (the shapes are the same in the four configs; only the stroke
// colour differs, and that is in each theme's chrome block).
//
//   node glyphs.js            write config/themes/app_glyphs.sdn and src/lib/common/ui/generated/theme_app_glyphs.spl
//   node glyphs.js --check    fail if either file differs from what base.css gives
//
// Source: the SVG inside --ui-glyph-<name> of config/themes/<theme>/base.css (view box 0 0 16 16, no fill, round caps
// and joins). Elements: path (M L H V C A Z, both cases), rect with rx, circle.
// Unit: 1/256 px of the 16 px box, so 0..4096. A closed shape repeats its first point.
// Flattening: 16 segments per quarter turn for arcs and circles, 32 per cubic curve. At the largest radius, 5.5 px,
// the chord is then 0.007 px from the arc. The numbers come from test_glyphs.js: with 4 and 8 per quarter turn the
// table is up to 69 and 18 levels of 255 from the original at 40 px, with 16 at most 5, which is what Chromium's
// own two ways of drawing the original differ by. GLYPH_ARC and GLYPH_CURVE override the counts for that test only.
const fs = require("fs"); const path = require("path");
const repo = path.resolve(__dirname, "../..");
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
// The glyphs the title bar and the dock use (the rules for .wm-round-icon in widgets/defaults.css), and the generic one.
const NAMES = ["files", "terminal", "editor", "inspector", "browser", "generic"];
const DEFAULT = "generic";
// Substring rules of the package CSS, in the order a first-match reader needs: in CSS a later rule wins, so the
// last rule of the style sheet comes first here.
const RULES = [["brows", "browser"], ["web", "browser"], ["inspect", "inspector"], ["setting", "inspector"], ["edit", "editor"], ["note", "editor"], ["term", "terminal"], ["shell", "terminal"], ["file", "files"], ["finder", "files"]];
const ARC_SEGMENTS_PER_QUARTER = Number(process.env.GLYPH_ARC || 16), CURVE_SEGMENTS = Number(process.env.GLYPH_CURVE || 32);

function svgOf(theme, name) {
  const css = fs.readFileSync(path.join(repo, `config/themes/${theme}/base.css`), "utf8");
  const m = new RegExp("^\\s*--ui-glyph-" + name + ":\\s*url\\(\"data:image/svg\\+xml,(.*)\"\\);?\\s*$", "m").exec(css);
  if (!m) throw new Error(`${theme}: no --ui-glyph-${name}`);
  return decodeURIComponent(m[1]);
}
const attr = (tag, k) => { const m = new RegExp("\\b" + k + "='([^']*)'").exec(tag); return m ? m[1] : null; };
// Numbers of a path: "1.800 1.800 0 1 1 2.600 1.600c-.6.300" and so on.
function tokens(d) { const out = []; const re = /([MmLlHhVvCcAaZz])|(-?\d*\.?\d+(?:e-?\d+)?)/g; let m; while ((m = re.exec(d))) out.push(m[1] ? m[1] : parseFloat(m[2])); return out; }
function arcPoints(x0, y0, rx, ry, rot, large, sweep, x1, y1) {
  // SVG endpoint arc to centre form (implementation notes F.6.5), then points along it.
  if (rx === 0 || ry === 0) return [[x1, y1]];
  const phi = rot * Math.PI / 180, c = Math.cos(phi), s = Math.sin(phi);
  const dx = (x0 - x1) / 2, dy = (y0 - y1) / 2; const xp = c * dx + s * dy, yp = -s * dx + c * dy;
  rx = Math.abs(rx); ry = Math.abs(ry); const lam = xp * xp / (rx * rx) + yp * yp / (ry * ry); if (lam > 1) { rx *= Math.sqrt(lam); ry *= Math.sqrt(lam); }
  const num = Math.max(0, rx * rx * ry * ry - rx * rx * yp * yp - ry * ry * xp * xp), den = rx * rx * yp * yp + ry * ry * xp * xp;
  const k = (large === sweep ? -1 : 1) * Math.sqrt(den === 0 ? 0 : num / den);
  const cxp = k * rx * yp / ry, cyp = -k * ry * xp / rx; const cx = c * cxp - s * cyp + (x0 + x1) / 2, cy = s * cxp + c * cyp + (y0 + y1) / 2;
  const ang = (ux, uy, vx, vy) => { const a = Math.atan2(ux * vy - uy * vx, ux * vx + uy * vy); return a; };
  const t0 = ang(1, 0, (xp - cxp) / rx, (yp - cyp) / ry); let dt = ang((xp - cxp) / rx, (yp - cyp) / ry, (-xp - cxp) / rx, (-yp - cyp) / ry);
  if (!sweep && dt > 0) dt -= 2 * Math.PI; if (sweep && dt < 0) dt += 2 * Math.PI;
  const n = Math.max(1, Math.ceil(Math.abs(dt) / (Math.PI / 2) * ARC_SEGMENTS_PER_QUARTER)); const out = [];
  for (let i = 1; i <= n; i++) { const t = t0 + dt * i / n; out.push(i === n ? [x1, y1] : [cx + rx * Math.cos(t) * c - ry * Math.sin(t) * s, cy + rx * Math.cos(t) * s + ry * Math.sin(t) * c]); }
  return out;
}
function pathLines(d) {
  const t = tokens(d); const lines = []; let cur = null, x = 0, y = 0, sx = 0, sy = 0, i = 0, cmd = null;
  const num = () => { const v = t[i++]; if (typeof v !== "number") throw new Error("number expected in path " + d); return v; };
  const to = (nx, ny) => { x = nx; y = ny; cur.push([x, y]); };
  while (i < t.length) {
    if (typeof t[i] === "string") cmd = t[i++]; else if (cmd === "M") cmd = "L"; else if (cmd === "m") cmd = "l";
    const rel = cmd === cmd.toLowerCase(); const C = cmd.toUpperCase();
    if (C === "M") { const nx = num() + (rel ? x : 0), ny = num() + (rel ? y : 0); cur = [[nx, ny]]; lines.push(cur); x = sx = nx; y = sy = ny; }
    else if (C === "L") to(num() + (rel ? x : 0), num() + (rel ? y : 0));
    else if (C === "H") to(num() + (rel ? x : 0), y);
    else if (C === "V") to(x, num() + (rel ? y : 0));
    else if (C === "C") { const p = [num(), num(), num(), num(), num(), num()].map((v, k) => v + (rel ? (k % 2 ? y : x) : 0)); const x0 = x, y0 = y;
      for (let s = 1; s <= CURVE_SEGMENTS; s++) { const u = s / CURVE_SEGMENTS, v = 1 - u; cur.push([v * v * v * x0 + 3 * v * v * u * p[0] + 3 * v * u * u * p[2] + u * u * u * p[4], v * v * v * y0 + 3 * v * v * u * p[1] + 3 * v * u * u * p[3] + u * u * u * p[5]]); } x = p[4]; y = p[5]; }
    else if (C === "A") { const rx = num(), ry = num(), rot = num(), large = num() !== 0, sweep = num() !== 0; const nx = num() + (rel ? x : 0), ny = num() + (rel ? y : 0); for (const q of arcPoints(x, y, rx, ry, rot, large, sweep, nx, ny)) cur.push(q); x = nx; y = ny; }
    else if (C === "Z") { cur.push([sx, sy]); x = sx; y = sy; }
    else throw new Error("path command " + cmd);
  }
  return lines;
}
function circleLine(cx, cy, r) { const n = 4 * ARC_SEGMENTS_PER_QUARTER, out = []; for (let i = 0; i <= n; i++) { const a = 2 * Math.PI * (i % n) / n; out.push([cx + r * Math.cos(a), cy + r * Math.sin(a)]); } return out; }
const rectPath = (x, y, w, h, r) => r ? `M${x + r} ${y}H${x + w - r}A${r} ${r} 0 0 1 ${x + w} ${y + r}V${y + h - r}A${r} ${r} 0 0 1 ${x + w - r} ${y + h}H${x + r}A${r} ${r} 0 0 1 ${x} ${y + h - r}V${y + r}A${r} ${r} 0 0 1 ${x + r} ${y}Z` : `M${x} ${y}H${x + w}V${y + h}H${x}Z`;
const circlePath = (cx, cy, r) => `M${cx + r} ${cy}A${r} ${r} 0 1 1 ${cx - r} ${cy}A${r} ${r} 0 1 1 ${cx + r} ${cy}Z`;
const rectLine = (x, y, w, h, r) => pathLines(rectPath(x, y, w, h, r))[0];
// The same drawing with every element written as a path with true arcs: what the flattening is measured against.
function exactPaths(svg) {
  return (svg.match(/<(path|rect|circle)\b[^>]*>/g) || []).map(tag => tag.startsWith("<path") ? attr(tag, "d")
    : tag.startsWith("<rect") ? rectPath(+attr(tag, "x"), +attr(tag, "y"), +attr(tag, "width"), +attr(tag, "height"), +(attr(tag, "rx") || 0))
    : circlePath(+attr(tag, "cx"), +attr(tag, "cy"), +attr(tag, "r")));
}
function flatten(svg) {
  const lines = [];
  for (const tag of svg.match(/<(path|rect|circle)\b[^>]*>/g) || []) {
    if (tag.startsWith("<path")) for (const l of pathLines(attr(tag, "d"))) lines.push(l);
    else if (tag.startsWith("<rect")) lines.push(rectLine(+attr(tag, "x"), +attr(tag, "y"), +attr(tag, "width"), +attr(tag, "height"), +(attr(tag, "rx") || 0)));
    else lines.push(circleLine(+attr(tag, "cx"), +attr(tag, "cy"), +attr(tag, "r")));
  }
  // 1/256 px, consecutive duplicates dropped (a zero-length step adds nothing under round caps unless it is the whole line).
  return lines.map(l => { const q = l.map(([px, py]) => [Math.round(px * 256), Math.round(py * 256)]); const out = [q[0]]; for (const p of q.slice(1)) if (p[0] !== out[out.length - 1][0] || p[1] !== out[out.length - 1][1]) out.push(p); if (out.length === 1) out.push(out[0].slice()); return out; });
}
const shapeOf = svg => svg.replace(/stroke='%23[0-9a-f]+'|stroke='#[0-9a-f]+'/i, "stroke=''");
function table() {
  const glyphs = {};
  for (const name of NAMES) {
    const ref = svgOf(THEMES[0], name);
    for (const t of THEMES.slice(1)) if (shapeOf(svgOf(t, name)) !== shapeOf(ref)) throw new Error(`glyph ${name} differs between ${THEMES[0]} and ${t}: the table is shared, so this needs a decision`);
    const lines = flatten(ref);
    for (const l of lines) for (const [x, y] of l) if (x < 0 || x > 4096 || y < 0 || y > 4096) throw new Error(`glyph ${name}: point outside the box`);
    glyphs[name] = lines;
  }
  return glyphs;
}
const nameForLabel = label => (RULES.find(r => label.toLowerCase().includes(r[0])) || [null, ""])[1];
const compact = lines => lines.map(l => l.map(p => p[0] + "," + p[1]).join(" ")).join(";");
function sdnText(glyphs) {
  let o = "# Generated by tools/theme-four-config/glyphs.js from the --ui-glyph-* tokens of the four configs. Do not edit.\n# Unit: 1/256 px of a 16 px box. A glyph: polylines separated by ';', points 'x,y' separated by ' '.\n# Stroke colour, stroke width and drawn size are per theme: glyph_rgba, glyph_stroke_256 and glyph_px of the chrome block.\n";
  o += `box_256: 4096\nstroke_caps: round\nstroke_joins: round\narc_segments_per_quarter: ${ARC_SEGMENTS_PER_QUARTER}\ncurve_segments: ${CURVE_SEGMENTS}\ndefault: ${DEFAULT}\n\nglyphs:\n`;
  for (const n of NAMES) o += `    ${n}: "${compact(glyphs[n])}"\n`;
  o += "\n# Part of an app label: glyph. In this order the first match wins; the label is compared without regard to case.\n# No match: the first letter of the label is shown.\nlabel_rules:\n";
  for (const [s, g] of RULES) o += `    ${s}: ${g}\n`;
  return o;
}
function splText(glyphs) {
  let o = "# Generated by tools/theme-four-config/glyphs.js from the --ui-glyph-* tokens of the four configs — DO NOT EDIT\n";
  o += "# App glyphs as polylines, shared by all themes. Unit: 1/256 px of a 16 px box.\n# Text of a glyph: polylines separated by ';', points 'x,y' separated by ' '. Parser: common.ui.theme_app_glyph.\n";
  o += "pub val THEME_APP_GLYPH_BOX_256: i32 = 4096\npub val THEME_APP_GLYPH_DEFAULT: text = \"" + DEFAULT + "\"\n\n";
  o += "pub fn theme_app_glyph_names() -> [text]:\n    [" + NAMES.map(n => `"${n}"`).join(", ") + "]\n\n";
  o += "pub fn theme_app_glyph_text(name: text) -> text:\n";
  for (const n of NAMES) o += `    if name == "${n}":\n        return "${compact(glyphs[n])}"\n`;
  o += "    \"\"\n\n";
  o += "pub fn theme_app_glyph_name_for_label(label: text) -> text:\n    # The rules of the package CSS for the round icons of title bar and dock, first match wins.\n    val lower = label.lower()\n";
  for (const [s, g] of RULES) o += `    if lower.contains("${s}"):\n        return "${g}"\n`;
  o += "    \"\"\n\n";
  o += "export THEME_APP_GLYPH_BOX_256, THEME_APP_GLYPH_DEFAULT\nexport theme_app_glyph_names, theme_app_glyph_text, theme_app_glyph_name_for_label\n";
  return o;
}
// The grammar of common.ui.theme_app_glyph, for the check: what the Simple parser refuses must never be written.
function strictParse(text) {
  if (text.length === 0 || text.length > 16384 || !/^[0-9, ;]+$/.test(text)) return null;
  const points = [], counts = [];
  for (const line of text.split(";")) { const pts = line.split(" "); if (pts.length < 2) return null;
    for (const pt of pts) { const m = /^(\d{1,4}),(\d{1,4})$/.exec(pt); if (!m || +m[1] > 4096 || +m[2] > 4096) return null; points.push(+m[1], +m[2]); }
    counts.push(pts.length); }
  return counts.length <= 64 && points.length / 2 <= 1024 ? { points, counts } : null;
}
module.exports = { table, compact, exactPaths, strictParse, nameForLabel, NAMES, RULES, DEFAULT, svgOf, THEMES };
if (require.main === module) {
  const glyphs = table(); const check = process.argv.includes("--check"); let bad = 0;
  for (const [rel, text] of [["config/themes/app_glyphs.sdn", sdnText(glyphs)], ["src/lib/common/ui/generated/theme_app_glyphs.spl", splText(glyphs)]]) {
    const f = path.join(repo, rel);
    if (check) { const same = fs.existsSync(f) && fs.readFileSync(f, "utf8").replace(/\r\n/g, "\n") === text; if (!same) bad++; console.log(`${same ? "ok  " : "FAIL"} ${rel}`); }
    else { fs.writeFileSync(f, text); console.log(`wrote ${rel}`); }
  }
  for (const n of NAMES) { const g = strictParse(compact(glyphs[n])); if (!g) { bad++; console.log(`FAIL ${n}: the text is outside the grammar of common.ui.theme_app_glyph`); continue; }
    console.log(`  ${n}: ${g.counts.length} polylines, ${g.points.length / 2} points`); }
  if (!NAMES.includes(DEFAULT) || RULES.some(r => !NAMES.includes(r[1]))) { bad++; console.log("FAIL: the default or a label rule names a glyph that is not in the table"); }
  process.exit(bad ? 1 : 0);
}
