"use strict";
// Desktop chrome of a theme package, resolved from the rules of its composed CSS (never from size tokens by name):
// wallpaper layers, window shape and material, title strip, window buttons, content well, top bar, dock, shadows.
// This is the reference the Simple resolver in src/lib/nogc_sync_mut/ui/theme_package.spl mirrors, and the source of
// the comparison in verify_snapshots.js.
//
//   node chrome_model.js [theme...]        print the resolved block per theme as JSON, and what could not be expressed
//
// Reading rules:
// - A rule counts when one selector of its list equals the wanted selector exactly (whitespace collapsed).
//   Later rules win per property. Rules inside @media, @supports, @container and @keyframes do not count: they are
//   variants (reduced transparency, forced colours, narrow screens), not the base chrome.
// - `!important` is dropped; a shorthand sets its longhands (padding, margin, border, border-radius, background).
// - var(--x) and var(--x, fallback) are resolved against base.css, then shape.css; a reference that does not resolve
//   leaves the value unresolved, and the field is reported instead of guessed.
const fs = require("fs"); const path = require("path");
const repo = path.resolve(__dirname, "../..");
const rd = f => fs.readFileSync(path.join(repo, f), "utf8");
const sdn = (t, k) => { const m = new RegExp("^" + k + ":\\s*(.*)$", "m").exec(t); return m ? m[1].trim() : ""; };

function loadPackage(id) {
  const theme = rd(`config/themes/${id}/theme.sdn`); const family = sdn(theme, "family");
  const fam = rd(`config/themes/families/${family}/theme.sdn`);
  const shape = rd(sdn(fam, "shape_css")); const base = rd(sdn(theme, "base_css"));
  const widgets = rd(sdn(fam, "widget_css_dir") + "/defaults.css");
  return { id, family, shape, base, composed: `${shape}\n${widgets}\n${base}\n` };
}

// ---- rules ----
const stripComments = css => css.replace(/\/\*[\s\S]*?\*\//g, "");
function rules(css) {
  // Pieces between "}" in order. After an at-rule opener, pieces belong to it until its own closing brace, which
  // shows as a piece without "{".
  const out = []; let inAt = false;
  for (const piece of stripComments(css).split("}")) {
    const i = piece.indexOf("{");
    if (i < 0) { inAt = false; continue; }
    let head = piece.slice(0, i).trim(); const body = piece.slice(i + 1);
    if (head.startsWith("@")) { inAt = true; continue; }       // "@media (...) { first-selector { ..." : the first inner rule is in this piece too
    if (inAt) continue;
    out.push({ selectors: splitTop(head, ",").map(s => s.trim().replace(/\s+/g, " ")), body });   // a comma inside :is(...) does not split
  }
  return out;
}
// The first inner rule of an at-rule sits in the same piece as the opener ("@media (x) { .a { ... "); it is skipped
// with the opener because its head starts with "@".

const SIDES = ["top", "right", "bottom", "left"];
function box4(v) { const p = v.trim().split(/\s+/); return p.length === 1 ? [p[0], p[0], p[0], p[0]] : p.length === 2 ? [p[0], p[1], p[0], p[1]] : p.length === 3 ? [p[0], p[1], p[2], p[1]] : p.slice(0, 4); }
function declarations(pkg, selector) {
  const d = {};
  const set = (k, v) => { d[k] = v.replace(/\s*!important\s*$/, "").trim(); };
  for (const r of pkg.rules) if (r.selectors.includes(selector)) expand(r.body, set);
  return d;
}
// Every declaration of a rule body as set(longhand, value, important).
function expand(body, put) {
    for (const decl of splitTop(body, ";")) {
      const i = decl.indexOf(":"); if (i < 0) continue;
      const important = /!important\s*$/.test(decl); const set = (k, v) => put(k, v, important);
      const k = decl.slice(0, i).trim(); const v = decl.slice(i + 1).replace(/\s*!important\s*$/, "").trim();
      if (k === "padding" || k === "margin") { const b = box4(v); SIDES.forEach((s, n) => set(`${k}-${s}`, b[n])); }
      else if (k === "border") { const m = /^(\S+)\s+(\S+)\s+(.+)$/.exec(v); if (m) { set("border-width", m[1]); set("border-style", m[2]); set("border-color", m[3]); } else set("border", v); }
      else if (k === "border-bottom") { const m = /^(\S+)\s+(\S+)\s+(.+)$/.exec(v); if (m) { set("border-bottom-width", m[1]); set("border-bottom-color", m[3]); } }
      else if (k === "background") { if (/gradient\(/.test(v)) { set("background-image", v); } else { set("background-color", v); set("background-image", "none"); } }
      else set(k, v);
    }
}

// ---- the cascade for one element in a state ----
// declarations() above asks for one selector by its text, which is enough for a resting part. In a state several rules
// match the same element, and CSS picks by !important, then specificity, then order. An element is the list of its
// ancestors and itself, outermost first, each a list of simple selectors: tag, .class, #id, [attribute="value"], and the
// states it is in. Known: these, "*", :is(), :where(), :not() with compound selectors, the descendant and the child
// combinator, one pseudo-element at the end. A selector with anything else (sibling combinators, [a*="b"], :nth-child)
// does not match.
function selectorParts(compound) { return compound.match(/::?[a-z-]+(?:\((?:[^()]|\([^()]*\))*\))?|\[[^\]]*\]|[.#]?[\w-]+|\*|./gi) || []; }
function compoundMatches(element, compound) {
  const parts = selectorParts(compound);
  return parts.length > 0 && parts.every(p => {
    if (p === "*") return true;
    const m = /^:(is|where|not)\(([\s\S]*)\)$/.exec(p);
    if (m) return splitTop(m[2], ",").map(s => s.trim()).some(s => compoundMatches(element, s)) !== (m[1] === "not");
    return element.includes(p.replace(/'/g, '"')); });
}
function specificity(compounds) {
  let n = 0;
  for (const c of compounds) for (const p of selectorParts(c)) {
    const m = /^:(is|where|not)\(([\s\S]*)\)$/.exec(p);
    if (m) n += m[1] === "where" ? 0 : Math.max(...splitTop(m[2], ",").map(s => specificity([s.trim()])));
    else if (p[0] === "#") n += 10000; else if (p.startsWith("::") || /^[a-z]/i.test(p)) n += 1; else if (p !== "*") n += 100;
  }
  return n;
}
// The specificity of `selector` when it selects `pseudo` ("" for the element itself) of the element, else -1.
function selectorMatch(selector, chain, pseudo) {
  let s = selector; const at = s.lastIndexOf("::");
  if ((at < 0 ? "" : s.slice(at)) !== pseudo) return -1;
  if (at >= 0) s = s.slice(0, at);
  const compounds = [], joins = []; let join = "";
  for (const word of splitTop(s.replace(/>/g, " > ").trim(), " ").map(w => w.trim()).filter(Boolean)) {
    if (word === ">") { join = ">"; continue; }
    joins.push(join); compounds.push(word); join = " ";
  }
  if (!compounds.length) return -1;
  const from = (c, e) => {                       // compound c on element e, and the rest to the left on its ancestors
    if (e < 0 || !compoundMatches(chain[e], compounds[c])) return false;
    if (c === 0) return true;
    if (joins[c] === ">") return from(c - 1, e - 1);
    for (let up = e - 1; up >= 0; up--) if (from(c - 1, up)) return true;
    return false; };
  return from(compounds.length - 1, chain.length - 1) ? specificity(compounds) + (pseudo ? 1 : 0) : -1;
}
function cascade(pkg, chain, pseudo) {
  const d = {}, won = {};
  for (const r of pkg.rules) {
    const spec = Math.max(...r.selectors.map(s => selectorMatch(s, chain, pseudo)));
    if (spec < 0) continue;
    expand(r.body, (k, v, important) => { const rank = spec + (important ? 1e9 : 0); if (!(won[k] > rank)) { won[k] = rank; d[k] = v; } });
  }
  return d;
}
// The colour of a glyph drawn as linear gradients: its first stop that is not transparent; 0 when it is not drawn so.
function gradientInk(image) {
  for (const layer of splitTop(image || "", ",")) {
    const m = /^\s*linear-gradient\(([\s\S]*)\)\s*$/.exec(layer);
    for (const stop of m ? splitTop(m[1], ",") : []) {
      const ink = argb(splitTop(stop.trim(), " ")[0]); if (ink != null && ink >>> 24) return ink; }
  }
  return 0;
}
// A transform of translateY(Npx) and scale(N) as { lift, scale } (px upwards, 1/1000); null when it has anything else.
function movement(v) {
  const out = { lift: 0, scale: 1000 }; if (!v || v === "none") return out;
  for (const f of splitTop(v, " ").map(w => w.trim()).filter(Boolean)) {
    const t = /^translateY\((-?\d+)(?:px)?\)$/.exec(f), s = /^scale\((\d*\.?\d+)\)$/.exec(f);
    if (t) out.lift = 0 - Number(t[1]); else if (s) out.scale = Math.round(parseFloat(s[1]) * 1000); else return null;
  }
  return out;
}
// The transition of one property: { ms, curve: [x1, y1, x2, y2] in 1/1000 }, ms 0 without one.
const EASES = { ease: [250, 100, 250, 1000], linear: [0, 0, 1000, 1000], "ease-in": [420, 0, 1000, 1000], "ease-out": [0, 0, 580, 1000], "ease-in-out": [420, 0, 580, 1000] };
function fadeOf(v, property) {
  let out = { ms: 0, curve: [0, 0, 0, 0] };
  for (const layer of splitTop(v || "", ",")) {
    const words = splitTop(layer.trim(), " ").map(w => w.trim()).filter(Boolean);
    if (words[0] !== property && words[0] !== "all" && !(words[0] === "background" && property === "background-color")) continue;
    const time = words.slice(1).find(w => /^\d*\.?\d+m?s$/.test(w)); if (!time) continue;
    const ms = time.endsWith("ms") ? Math.floor(parseFloat(time)) : Math.floor(parseFloat(time) * 1000 + 1e-6);
    let curve = EASES.ease;
    for (const w of words.slice(1)) { if (EASES[w]) curve = EASES[w]; const m = /^cubic-bezier\((.*)\)$/.exec(w); if (m) curve = m[1].split(",").map(n => Math.round(parseFloat(n) * 1000)); }
    out = { ms, curve };
  }
  return out;
}
function splitTop(s, sep) { const out = []; let depth = 0, cur = ""; for (const ch of s) { if (ch === "(") depth++; if (ch === ")") depth--; if (ch === sep && depth === 0) { out.push(cur); cur = ""; } else cur += ch; } if (cur.trim()) out.push(cur); return out; }

// ---- values ----
function token(pkg, name) { for (const css of [pkg.base, pkg.shape]) { const m = new RegExp("^\\s*" + name.replace(/[-]/g, "\\-") + ":\\s*(.*?);?\\s*$", "m").exec(css); if (m) return m[1]; } return null; }
function resolve(pkg, v, depth = 0) {
  if (v == null) return null;
  let out = v, guard = 0;
  while (/var\(/.test(out) && guard++ < 24) {
    const i = out.indexOf("var("); let j = i + 4, d = 1; while (j < out.length && d > 0) { if (out[j] === "(") d++; if (out[j] === ")") d--; j++; }
    const inner = out.slice(i + 4, j - 1); const parts = splitTop(inner, ","); const name = parts[0].trim(); const fb = parts.length > 1 ? parts.slice(1).join(",").trim() : null;
    const t = token(pkg, name); const rep = t != null ? t : fb;
    if (rep == null) return null;
    out = out.slice(0, i) + rep + out.slice(j);
  }
  return /var\(/.test(out) ? null : out.trim();
}
const px = v => { if (v == null) return null; const m = /^(-?\d+(?:\.\d+)?)px$/.exec(v.trim()); if (m) return Math.round(parseFloat(m[1])); return v.trim() === "0" ? 0 : null; };
// ARGB as the generator packs it: alpha = floor((min(1000, round(a * 1000)) * 255 + 500) / 1000).
function argb(v) {
  if (v == null) return null; v = v.trim();
  let m = /^rgba?\(([^)]+)\)$/.exec(v);
  if (m) { const p = m[1].split(",").map(s => s.trim()); if (p.length < 3) return null; const a = p.length > 3 ? Math.floor((Math.min(1000, Math.round(parseFloat(p[3]) * 1000)) * 255 + 500) / 1000) : 255; return ((a << 24) | (Number(p[0]) << 16) | (Number(p[1]) << 8) | Number(p[2])) >>> 0; }
  m = /^#([0-9a-f]{6})$/i.exec(v); if (m) return (0xFF000000 | parseInt(m[1], 16)) >>> 0;
  m = /^#([0-9a-f]{3})$/i.exec(v); if (m) { const h = m[1]; return (0xFF000000 | parseInt(h[0] + h[0] + h[1] + h[1] + h[2] + h[2], 16)) >>> 0; }
  if (v === "transparent") return 0;
  return null;
}
function shadows(v) {
  if (v == null) return null; if (v.trim() === "none") return [];
  const out = [];
  for (const layer of splitTop(v, ",")) {
    let s = layer.trim(); const inset = /\binset\b/.test(s); s = s.replace(/\binset\b/, "").trim();
    const cm = /(rgba?\([^)]*\)|#[0-9a-f]{3,6})/i.exec(s); if (!cm) return null;
    const nums = s.replace(cm[0], "").trim().split(/\s+/).map(n => (n === "0" ? 0 : px(n)));
    if (nums.length < 2 || nums.some(n => n == null)) return null;
    out.push({ x: nums[0], y: nums[1], blur: nums[2] || 0, spread: nums[3] || 0, rgba: argb(cm[0]), inset });
  }
  return out;
}
function backdrop(v) {
  // blur(Npx) and saturate(N% | N). Anything else in the list is reported by the caller.
  if (v == null) return null; if (v.trim() === "none") return { blur: 0, saturation_milli: 1000, other: [] };
  const out = { blur: 0, saturation_milli: 1000, other: [] };
  for (const f of v.trim().match(/[a-z-]+\([^)]*\)/g) || []) {
    let m = /^blur\((\d+(?:\.\d+)?)px\)$/.exec(f); if (m) { out.blur = Math.round(parseFloat(m[1])); continue; }
    m = /^saturate\((\d+(?:\.\d+)?)(%?)\)$/.exec(f); if (m) { out.saturation_milli = Math.round(parseFloat(m[1]) * (m[2] ? 10 : 1000)); continue; }
    out.other.push(f);
  }
  return out;
}
// One gradient layer: radial or linear, shape, angle, centre and stops in permille. Unsupported forms return null with a reason.
function gradient(layer) {
  const s = layer.trim(); let m = /^(radial|linear)-gradient\(([\s\S]*)\)$/.exec(s); if (!m) return { error: "not a radial or linear gradient: " + s.slice(0, 60) };
  const kind = m[1]; const parts = splitTop(m[2], ",").map(p => p.trim());
  const g = { kind, shape: "", angle_deg: 180, cx_permille: 500, cy_permille: 500, size: "", stops: [] };
  let first = 0;
  if (kind === "linear") {
    const a = /^(-?\d+(?:\.\d+)?)deg$/.exec(parts[0]); if (a) { g.angle_deg = Math.round(parseFloat(a[1])); first = 1; }
    else if (/^to /.test(parts[0])) { const map = { "to bottom": 180, "to top": 0, "to right": 90, "to left": 270 }; if (!(parts[0] in map)) return { error: "direction " + parts[0] }; g.angle_deg = map[parts[0]]; first = 1; }
  } else if (!/^(rgba?\(|#)/.test(parts[0])) {
    // [shape] [size] [at x y]
    const head = parts[0]; first = 1;
    const at = /\bat\s+(\S+)\s+(\S+)/.exec(head);
    if (at) { const pm = v => { const q = /^(-?\d+(?:\.\d+)?)%$/.exec(v); return q ? Math.round(parseFloat(q[1]) * 10) : null; }; g.cx_permille = pm(at[1]); g.cy_permille = pm(at[2]); if (g.cx_permille == null || g.cy_permille == null) return { error: "centre " + at[0] }; }
    const before = head.replace(/\bat\s+\S+\s+\S+/, "").trim();
    g.shape = /\bcircle\b/.test(before) ? "circle" : "ellipse";
    g.size = before.replace(/\b(circle|ellipse)\b/, "").trim();   // "", "60% 36%", "farthest-corner" ...
  }
  for (const p of parts.slice(first)) {
    const cm = /^(rgba?\([^)]*\)|#[0-9a-f]{3,6}|transparent)\s*(.*)$/i.exec(p); if (!cm) return { error: "stop " + p.slice(0, 40) };
    const pos = cm[2].trim(); let permille = -1, lenpx = -1;
    if (pos) { const q = /^(-?\d+(?:\.\d+)?)%$/.exec(pos); const l = /^(-?\d+(?:\.\d+)?)px$/.exec(pos); if (q) permille = Math.round(parseFloat(q[1]) * 10); else if (l) lenpx = Math.round(parseFloat(l[1])); else return { error: "stop position " + pos }; }
    g.stops.push({ rgba: argb(cm[1]), permille, px: lenpx });
  }
  return g;
}
function gradients(v) { if (v == null) return null; if (v.trim() === "none") return []; return splitTop(v, ",").map(gradient); }

// ---- light layers: sheen, glint and caustic of a surface as flat integer records ----
// The record is described at ThemeChromeSurface in src/lib/common/ui/theme_render_snapshot.spl. `strip` is the box the
// image is painted in: { edge: 0 whole surface | 1 top | 2 bottom, left, right, height, opacity }.
const LIGHT_MAX_LAYERS = 16, LIGHT_MAX_STOPS = 16;   // THEME_LIGHT_MAX_* in theme_render_snapshot.spl
const LIGHT_WHOLE = { edge: 0, left: 0, right: 0, height: 0, opacity: 1000 };
function lightLayers(value, sizes, positions, strip, say) {
  const out = []; let layers = 0; if (value == null || value.trim() === "none") return out;
  const sz = splitTop(sizes || "auto", ",").map(s => s.trim()), ps = splitTop(positions || "0px 0px", ",").map(s => s.trim());
  gradients(value).forEach((g, n) => {
    const drop = why => say(`layer ${n}: ${why}; layer left out`);
    if (g.error) return drop(g.error);
    if (g.stops.some(s => s.rgba == null)) return drop("a stop colour is not resolved");
    if (g.stops.every(s => s.rgba >>> 24 === 0)) return;                       // nothing to see
    const inPx = g.stops.some(s => s.px >= 0);
    if (g.stops.some(s => (inPx ? s.px : s.permille) < 0)) return drop("a stop without a position, or px and % mixed");
    if (g.stops.length > LIGHT_MAX_STOPS) return drop(`more than ${LIGHT_MAX_STOPS} stops`);
    let rx = 0, ry = 0;
    if (g.size && g.size !== "farthest-corner") { const m = /^(\d+)% (\d+)%$/.exec(g.size); if (!m) return drop(`radial size "${g.size}"`); rx = m[1] * 10; ry = m[2] * 10; }
    if (g.cx_permille < 0 || g.cy_permille < 0) return drop("centre outside the box");
    // The tile: full width, and in a strip either the full height or some px at the edge the strip lies on.
    let height = strip.height; const size = sz[n % sz.length], pos = ps[n % ps.length];
    if (size !== "auto" && size !== "100% 100%") {
      const m = /^100% (\d+)px$/.exec(size); if (!m || strip.edge === 0) return drop(`background-size ${size}`);
      height = Number(m[1]);
      if (height !== strip.height && !(strip.edge === 1 ? /^0(px|%) 0(px|%)$/ : /^0(px|%) 100%$/).test(pos)) return drop(`background-position ${pos}`);
    }
    if (layers++ >= LIGHT_MAX_LAYERS) return drop(`more than ${LIGHT_MAX_LAYERS} layers`);
    out.push(g.kind === "linear" ? 0 : g.shape === "circle" ? 1 : 2, g.kind === "linear" ? ((g.angle_deg % 360) + 360) % 360 : 0, g.cx_permille, g.cy_permille, rx, ry,
      strip.edge, strip.left, strip.right, height, strip.opacity, inPx ? 1 : 0, g.stops.length, ...g.stops.flatMap(s => [s.rgba, inPx ? s.px : s.permille]));
  });
  return out;
}

// ---- the block: field names of ThemeDesktopChrome in src/lib/common/ui/theme_render_snapshot.spl ----
const DEFAULT_SURFACE = () => ({ fill_rgba: 0, solid_rgba: 0, border_width_px: 0, border_rgba: 0, radius_px: 0, blur_px: 0, saturation_milli: 1000, shadows: [], sheen: [], glint: [], caustic: [] });
function chrome(id) {
  const pkg = loadPackage(id); pkg.rules = rules(pkg.composed);
  const notes = [];                                   // what the block cannot say or could not resolve
  const present = /^\s*--ui-solid-shell\s*:/m.test(pkg.base);
  const block = { present, wallpaper: [], window_focused: DEFAULT_SURFACE(), window_idle: DEFAULT_SURFACE(),
    title_height_px: 0, title_pad_left_px: 0, title_pad_right_px: 0, title_gap_px: 0, title_separator_rgba: 0, title_icon_px: 0, title_icon_fill_rgba: 0, icon_radius_px: 0,
    button_width_px: 0, button_height_px: 0, button_gap_px: 0, button: DEFAULT_SURFACE(), button_group: DEFAULT_SURFACE(), button_glyph_rgba: 0, button_glyph_idle_opacity_milli: 1000,
    content_margin_x_px: 0, content_margin_bottom_px: 0, content_radius_top_px: 0, content_radius_bottom_px: 0, content_fill_rgba: 0, content_padding_px: 0,
    bar: DEFAULT_SURFACE(), bar_left_px: 0, bar_right_px: 0, bar_top_px: 0, bar_height_px: 0, bar_padding_x_px: 0, bar_item_padding_x_px: 0, item_border_px: 0, bar_font_size_px: 0,
    dock: DEFAULT_SURFACE(), dock_bottom_px: 0, dock_padding_x_px: 0, dock_padding_y_px: 0, dock_gap_px: 0, dock_item_px: 0, dock_item_padding_x_px: 0, dock_item_gap_px: 0, dock_item_radius_px: 0,
    dock_icon_px: 0, dock_font_size_px: 0, dock_active_fill_rgba: 0, dock_dot_px: 0, dock_dot_width_px: 0, dock_dot_bottom_px: 0, dock_dot_active_rgba: 0, dock_dot_running_rgba: 0, glyph_rgba: 0, glyph_stroke_256: 0, glyph_px: 0,
    button_hover_overlay_rgba: 0, button_pressed_overlay_rgba: 0, button_close_hover_overlay_rgba: 0, button_close_pressed_overlay_rgba: 0, button_close_hover_glyph_rgba: 0, button_pressed_scale_milli: 1000,
    dock_hover_fill_rgba: 0, dock_hover_border_rgba: 0, dock_hover_lift_px: 0, dock_pressed_fill_rgba: 0, dock_pressed_lift_px: 0, dock_pressed_scale_milli: 1000, dock_active_hover_fill_rgba: 0, dock_active_hover_border_rgba: 0, dock_active_pressed_fill_rgba: 0, dock_active_pressed_border_rgba: 0, dock_active_hover_shadows: [],
    state_fade_ms: 0, state_curve_x1_milli: 0, state_curve_y1_milli: 0, state_curve_x2_milli: 0, state_curve_y2_milli: 0, state_move_ms: 0, state_move_curve_x1_milli: 0, state_move_curve_y1_milli: 0, state_move_curve_x2_milli: 0, state_move_curve_y2_milli: 0, dock_pressed_ms: 0 };
  if (!present) return { id, block, notes };
  const D = sel => declarations(pkg, sel);
  const R = (d, k) => resolve(pkg, d[k]);
  const T = name => resolve(pkg, `var(${name})`);
  // A value that must resolve: the default stays and the field is reported when it does not.
  const num = (field, v, dflt = 0) => { if (v == null || Number.isNaN(v)) { notes.push(`${field}: not resolved, default kept`); return dflt; } return v; };
  const col = (field, v) => { const c = argb(v); if (c == null) { notes.push(`${field}: colour not resolved (${v}), default kept`); return 0; } return c; };
  const sh = (field, v) => { const l = shadows(v == null ? "none" : v);   // no declaration is no shadow
   if (l == null) { notes.push(`${field}: shadow list not resolved, default kept`); return []; } return l.map(x => ({ offset_x_px: x.x, offset_y_px: x.y, blur_radius_px: x.blur, spread_radius_px: x.spread, rgba: x.rgba, inset: x.inset })); };
  const filt = (field, v) => { const f = backdrop(v); if (f == null) { notes.push(`${field}: backdrop filter not resolved, default kept`); return { blur: 0, saturation_milli: 1000 }; } if (f.other.length) notes.push(`${field}: ${f.other.join(" ")} has no field`); return f; };
  // `state` is the selector of a state of the surface (focused, idle); what it declares wins over the plain selector.
  const lights3 = (field, sel, state) => {
    const of = suffix => ({ ...D(sel + suffix), ...(state ? D(state + suffix) : {}) });
    const say = m => notes.push(`${field} ${m}`);
    const strip = d => {
      const top = px(R(d, "top")), bottom = px(R(d, "bottom")), o = R(d, "opacity");
      const r = { edge: top === 0 ? 1 : bottom === 0 ? 2 : 0, left: px(R(d, "left")), right: px(R(d, "right")), height: px(R(d, "height")), opacity: o == null ? 1000 : Math.round(parseFloat(o) * 1000) };
      return r.edge && r.left >= 0 && r.right >= 0 && r.left != null && r.right != null && r.height > 0 ? r : null; };
    const line = (name, suffix) => { const d = of(suffix), v = R(d, "background-image"); if (v == null || v === "none") return [];
      const st = strip(d); if (!st) { say(`${name}: not a strip at the top or bottom edge; left out`); return []; }
      return lightLayers(v, R(d, "background-size"), R(d, "background-position"), st, m => say(`${name} ${m}`)); };
    const own = of("");
    return { sheen: lightLayers(R(own, "background-image"), R(own, "background-size"), R(own, "background-position"), LIGHT_WHOLE, m => say(`sheen ${m}`)),
      glint: line("glint", "::before"), caustic: line("caustic", "::after") }; };
  const surface = (field, d, solid, over) => { const f = filt(field + " backdrop filter", (over && over.filter) || R(d, "backdrop-filter") || "none"); return {
    fill_rgba: col(field + " fill", R(d, "background-color")), solid_rgba: solid,
    border_width_px: num(field + " border width", px(R(d, "border-width"))), border_rgba: col(field + " border colour", (over && over.border) || R(d, "border-color")),
    radius_px: num(field + " radius", px(R(d, "border-radius"))), blur_px: f.blur, saturation_milli: f.saturation_milli, shadows: sh(field + " shadows", (over && over.shadow) || R(d, "box-shadow")), sheen: [], glint: [], caustic: [] }; };

  // wallpaper, topmost first
  for (const name of ["--ui-desktop-backdrop-after", "--app-background-image"]) {
    const gs = gradients(T(name)); if (gs == null) { notes.push(`wallpaper ${name}: not resolved, no layer`); continue; }
    gs.forEach((g, n) => {
      const at = `wallpaper ${name} layer ${n}`;
      if (g.error) { notes.push(`${at}: ${g.error}; layer left out`); return; }
      if (g.kind === "radial" && g.size && g.size !== "farthest-corner") notes.push(`${at}: radial size "${g.size}" has no field (farthest-corner is assumed)`);
      if (g.stops.some(s => s.px >= 0)) { notes.push(`${at}: a stop position in px has no field; layer left out`); return; }
      if (g.stops.some(s => s.rgba == null)) { notes.push(`${at}: a stop colour is not resolved; layer left out`); return; }
      // Stops without a position get the CSS default: first 0, last 1000, the others evenly between their neighbours.
      const pos = g.stops.map(s => s.permille);
      if (pos[0] < 0) pos[0] = 0; if (pos[pos.length - 1] < 0) pos[pos.length - 1] = 1000;
      for (let i = 1; i < pos.length - 1; i++) if (pos[i] < 0) { let j = i; while (pos[j] < 0) j++; const step = (pos[j] - pos[i - 1]) / (j - i + 1); for (let k = i; k < j; k++) pos[k] = Math.round(pos[i - 1] + step * (k - i + 1)); }
      block.wallpaper.push({ radial: g.kind === "radial", circle: g.shape === "circle", angle_deg: g.kind === "linear" ? g.angle_deg : 0, center_x_permille: g.cx_permille, center_y_permille: g.cy_permille, colors: g.stops.map(s => s.rgba), positions_permille: pos });
    });
  }
  const solid = col("solid shell", T("--ui-solid-shell"));
  const win = D(".wm-window"), winF = D(".wm-window.focused");
  block.window_idle = surface("window idle", win, solid);
  block.window_focused = surface("window focused", win, solid, { border: R(winF, "border-color"), shadow: R(winF, "box-shadow") });
  const IDLE = ".wm-window:not(.focused):not(.focus-acquired)";
  Object.assign(block.window_idle, lights3("window idle", ".wm-window", IDLE));
  Object.assign(block.window_focused, lights3("window focused", ".wm-window", ".wm-window.focused"));

  const tb = D(".wm-titlebar");
  block.title_height_px = num("title height", px(R(tb, "min-height")));
  block.title_pad_left_px = num("title padding left", px(R(tb, "padding-left")));
  block.title_pad_right_px = num("title padding right", px(R(tb, "padding-right")));
  block.title_gap_px = num("title gap", px(R(tb, "gap")));
  block.title_separator_rgba = tb["border-bottom-color"] ? col("title separator", R(tb, "border-bottom-color")) : 0;
  // A family may light the title strip of the focused window instead of the whole window: the padding box of the strip.
  if (!block.window_focused.sheen.length) { const d = D(".wm-window.focused > .wm-titlebar"); const height = block.title_height_px - (px(R(tb, "border-bottom-width")) || 0);
    block.window_focused.sheen = lightLayers(R(d, "background-image"), R(d, "background-size"), R(d, "background-position"), { edge: 1, left: 0, right: 0, height, opacity: 1000 }, m => notes.push("title strip sheen " + m)); }
  block.title_icon_px = num("title icon size", px(R(D(".wm-titlebar-icon"), "width")));
  block.title_icon_fill_rgba = col("title icon fill", R(D(".wm-round-icon"), "background-color"));
  block.icon_radius_px = num("icon radius", px(R(D(".wm-round-icon"), "border-radius")));

  const lights = D(".wm-traffic-lights"), btn = D(".wm-traffic-lights button"), glyph = D(".wm-traffic-lights button::after");
  block.button_width_px = num("button width", px(R(btn, "width")));
  block.button_height_px = num("button height", px(R(btn, "height")));
  block.button_gap_px = num("button gap", px(R(lights, "gap")));
  block.button = surface("button", btn, 0);
  Object.assign(block.button, lights3("button", ".wm-traffic-lights button"));
  if (lights["background-color"] || lights["border-width"] || lights["border-radius"]) block.button_group = { ...surface("button group", lights, 0), ...lights3("button group", ".wm-traffic-lights") };
  block.button_glyph_rgba = col("button glyph colour", R(glyph, "color"));
  { const o = R(D(".wm-window:not(.focused):not(.focus-acquired) .wm-traffic-lights button::after"), "opacity"); block.button_glyph_idle_opacity_milli = o != null && /^\d*\.?\d+$/.test(o) ? Math.round(parseFloat(o) * 1000) : num("button glyph idle opacity", null, 1000); }

  const body = D(".wm-window > .wm-body");
  block.content_margin_x_px = num("content side margin", px(R(body, "margin-left")));
  if (R(body, "margin-left") !== R(body, "margin-right")) notes.push("content margin differs left and right; the left one is used");
  block.content_margin_bottom_px = num("content bottom margin", px(R(body, "margin-bottom")));
  { const r = box4(R(body, "border-radius") || "0px").map(px); if (r.some(v => v == null)) notes.push("content radius: not resolved, default kept"); else { block.content_radius_top_px = r[0]; block.content_radius_bottom_px = r[2]; if (r[0] !== r[1] || r[2] !== r[3]) notes.push("content radius differs left and right; the left corners are used"); } }
  block.content_fill_rgba = col("content fill", R(body, "background-color"));
  block.content_padding_px = num("content padding", px(R(body, "padding-left")));
  if (new Set(["padding-top", "padding-right", "padding-bottom", "padding-left"].map(k => R(body, k))).size > 1) notes.push("content padding differs per side; the left one is used");

  const top = D(".wm-top-menu-bar"), topItem = D(".wm-top-menu-item");
  block.bar = { ...surface("bar", top, solid), ...lights3("bar", ".wm-top-menu-bar") };
  block.bar_left_px = num("bar left", px(T("--ui-top-menu-left")));
  block.bar_right_px = num("bar right", px(T("--ui-top-menu-right")));
  block.bar_top_px = num("bar top", px(T("--ui-top-menu-top")));
  block.bar_height_px = num("bar height", px(R(top, "min-height")));
  block.bar_padding_x_px = num("bar padding x", px(R(top, "padding-left")));
  block.bar_item_padding_x_px = num("bar item padding x", px(R(topItem, "padding-left")));
  block.item_border_px = num("item border width", px(R(topItem, "border-width")));
  block.bar_font_size_px = num("bar font size", px(R(topItem, "font-size")));

  const dock = D("#wm-taskbar"), item = D(".wm-taskbar-item"), dotA = D(".wm-taskbar-item.running::after"), dotR = D(".wm-taskbar-item.running:not(.active)::after");
  block.dock = { ...surface("dock", dock, solid), ...lights3("dock", "#wm-taskbar") };
  block.dock_bottom_px = num("dock bottom", px(T("--ui-taskbar-bottom")));
  block.dock_padding_x_px = num("dock padding x", px(R(dock, "padding-left")));
  block.dock_padding_y_px = num("dock padding y", px(R(dock, "padding-top")));
  block.dock_gap_px = num("dock gap", px(R(dock, "gap")));
  block.dock_item_px = num("dock item size", px(R(item, "min-height")));
  block.dock_item_padding_x_px = num("dock item padding x", px(R(item, "padding-left")));
  block.dock_item_gap_px = num("dock item gap", px(R(item, "gap")));
  if (R(item, "border-width") !== R(topItem, "border-width")) notes.push(`item border: the dock item has ${R(item, "border-width")}, the bar item ${R(topItem, "border-width")}; item_border_px carries the bar item`);
  block.dock_item_radius_px = num("dock item radius", px(R(item, "border-radius")));
  block.dock_icon_px = num("dock icon size", px(R(D(".wm-taskbar-icon"), "width")));
  block.dock_font_size_px = num("dock font size", px(R(D(".wm-taskbar-label"), "font-size")));
  block.dock_active_fill_rgba = col("dock active fill", R(D(".wm-taskbar-item.active"), "background-color"));
  block.dock_dot_px = num("dock dot height", px(R(dotA, "height")));
  block.dock_dot_width_px = num("dock dot width", px(R(dotA, "width")));
  block.dock_dot_bottom_px = num("dock dot bottom", px(R(dotA, "bottom")));
  block.dock_dot_active_rgba = col("dock dot active colour", R(dotA, "background-color"));
  block.dock_dot_running_rgba = col("dock dot running colour", R(dotR, "background-color"));
  // Pointer states of the window buttons and the dock items.
  { const over = l => l.map((e, n) => n === 0 ? e : [...e, ":hover"]), press = l => over(l).map((e, n) => n === 0 ? e : [...e, ":active"]);
    const top = [["html", ":root"], ["body"], ["#wm-desktop"]];
    const button = name => [...top, [".wm-window", ".focused"], [".wm-titlebar"], [".wm-traffic-lights"], ["button", `.wm-btn-${name}`, `[data-action="${name}"]`]];
    const dockItem = (...more) => [...top, ["#wm-taskbar"], [".wm-taskbar-item", '[role="button"]', ...more]];
    const C = (chain, pseudo) => cascade(pkg, chain, pseudo || "");
    const bg = (field, d) => d["background-color"] == null ? 0 : col(field, R(d, "background-color"));
    const line = (field, d) => d["border-color"] == null ? 0 : col(field, R(d, "border-color"));
    const min = C(over(button("minimize")), "::before"), minP = C(press(button("minimize")), "::before");
    block.button_hover_overlay_rgba = bg("button hover overlay", min);
    block.button_pressed_overlay_rgba = bg("button pressed overlay", minP);
    if (R(C(over(button("maximize")), "::before"), "background-color") !== R(min, "background-color")) notes.push("button hover overlay: maximise differs from minimise; minimise is used");
    block.button_close_hover_overlay_rgba = bg("close button hover overlay", C(over(button("close")), "::before"));
    block.button_close_pressed_overlay_rgba = bg("close button pressed overlay", C(press(button("close")), "::before"));
    { const d = C(over(button("close")), "::after"); const ink = gradientInk(R(d, "background-image"));
      block.button_close_hover_glyph_rgba = ink || (d.color == null ? 0 : col("close button hover glyph", R(d, "color"))); }
    const move = (field, d) => { const m = movement(R(d, "transform")); if (!m) notes.push(`${field}: transform ${R(d, "transform")} has no field`); return m || movement("none"); };
    const pressedButton = C(press(button("minimize"))), mb = move("pressed button", pressedButton);
    block.button_pressed_scale_milli = mb.scale; if (mb.lift) notes.push("pressed button: moves, which has no field");
    const it = C(over(dockItem())), itP = C(press(dockItem())), act = C(over(dockItem(".active"))), actP = C(press(dockItem(".active")));
    block.dock_hover_fill_rgba = bg("dock hover fill", it); block.dock_hover_border_rgba = line("dock hover border", it);
    block.dock_pressed_fill_rgba = bg("dock pressed fill", itP);
    block.dock_active_hover_fill_rgba = bg("active dock item hover fill", act); block.dock_active_hover_border_rgba = line("active dock item hover border", act);
    block.dock_active_pressed_fill_rgba = bg("active dock item pressed fill", actP);
    block.dock_active_pressed_border_rgba = line("active dock item pressed border", actP);
    block.dock_active_hover_shadows = sh("active dock item hover shadows", R(act, "box-shadow"));
    for (const [n, d] of [["dock item hover", it], ["dock item pressed", itP], ["active dock item pressed", actP]]) if (sh(n, R(d, "box-shadow")).length) notes.push(`${n}: a shadow, which has no field`);
    if (line("dock item pressed border", itP)) notes.push("dock item pressed: a border colour, which has no field");
    const up = move("dock item hover", it), down = move("dock item pressed", itP);
    if (up.scale !== 1000) notes.push("dock item hover: scales, which has no field");
    block.dock_hover_lift_px = up.lift; block.dock_pressed_lift_px = down.lift; block.dock_pressed_scale_milli = down.scale;
    const curve = (name, f) => ["x1", "y1", "x2", "y2"].forEach((c, n) => { block[`${name}_${c}_milli`] = f.curve[n]; });
    const T = (d, p) => fadeOf(R(d, "transition"), p), same = (what, a, b) => { if (JSON.stringify(a) !== JSON.stringify(b)) notes.push(`${what}: ${JSON.stringify(a)}, recorded is ${JSON.stringify(b)}`); };
    const fade = T(min, "background-color"), moving = T(pressedButton, "transform"), downFade = T(itP, "background-color");
    block.state_fade_ms = fade.ms; curve("state_curve", fade); block.state_move_ms = moving.ms; curve("state_move_curve", moving); block.dock_pressed_ms = downFade.ms;
    same("fade of a hovered dock item", T(it, "background-color"), fade); same("movement of a hovered dock item", T(it, "transform"), moving); same("fade of a pressed button", T(minP, "background-color"), fade);
    same("fade curve of a pressed dock item", downFade.curve, fade.curve); same("movement of a pressed dock item", T(itP, "transform"), { ms: downFade.ms, curve: moving.curve }); }
  // App glyphs: stroke colour and width as the --ui-glyph-files token draws it, size from the rule that places a
  // glyph in a round icon. The shapes are in the shared table (glyphs.js). All three 0: no glyphs.
  { const token = (new RegExp("^\\s*--ui-glyph-files:\\s*(.*?);?\\s*$", "m").exec(pkg.base) || [])[1] || "";
    const at = k => (new RegExp("\\b" + k + "='([^']*)'").exec(token) || [])[1] || "";
    const size = px(String(R(D('.wm-round-icon[data-icon-source*="file" i]'), "background-size") || "").trim().split(/\s+/)[0]);
    const stroke = at("stroke");
    if (size > 0 && stroke.startsWith("%23")) {
      block.glyph_rgba = col("glyph stroke colour", "#" + stroke.slice(3));
      block.glyph_stroke_256 = Math.floor((Math.round(parseFloat(at("stroke-width") || "0") * 1000) * 256 + 500) / 1000);
      block.glyph_px = size;
    } else notes.push("glyphs: no --ui-glyph-files token or no round icon rule; the first letter is shown");
  }
  return { id, block, notes };
}

module.exports = { chrome, cascade, fadeOf, movement, loadPackage, rules, declarations, resolve, argb, px, shadows, gradients, backdrop };
if (require.main === module) {
  const ids = process.argv.slice(2).length ? process.argv.slice(2) : ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
  for (const id of ids) { const c = chrome(id); console.log(JSON.stringify(c)); }
}
