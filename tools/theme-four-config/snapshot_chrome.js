"use strict";
// The desktop chrome block of the generated snapshots against the package CSS.
//
//   node snapshot_chrome.js [theme...]            compare every field; exit 1 on a difference
//   node snapshot_chrome.js --notes [theme...]    list what the block cannot say, per theme
//   node snapshot_chrome.js --write [theme...]    write the block into the generated files WITHOUT the Simple generator
//
// chrome_model.js resolves the block from the rules of the package CSS; this file prints it exactly as
// _format_desktop_chrome in src/app/cli/theme_snapshot_compile.spl does. A theme without the block must have no trace of it in
// its generated file. --write is a stand-in for the generator while no native build may run: it touches only the
// import line, the `val chrome` line and the `chrome:` argument, and leaves the material, both hashes and the
// embedded CSS alone. The generator has to produce the same bytes afterwards.
const fs = require("fs"); const path = require("path"); const crypto = require("crypto");
const { chrome } = require("./chrome_model.js");
const repo = path.resolve(__dirname, "../..");
const ALL = ["liquid_dark", "liquid_light", "glass_dark", "glass_light", "aetheric_dark", "fluid_light", "fluid_dark", "aqua_light", "aqua_dark"];
const u = v => `${v >>> 0}u32`;
const shadowList = l => "[" + l.map(s => `ThemeShadowLayer(offset_x_px: ${s.offset_x_px}, offset_y_px: ${s.offset_y_px}, blur_radius_px: ${s.blur_radius_px}, spread_radius_px: ${s.spread_radius_px}, rgba: ${u(s.rgba)}, inset: ${s.inset})`).join(", ") + "]";
const gradientList = l => "[" + l.map(g => `ThemeGradientLayer(radial: ${g.radial}, circle: ${g.circle}, angle_deg: ${g.angle_deg}, center_x_permille: ${g.center_x_permille}, center_y_permille: ${g.center_y_permille}, colors: [${g.colors.map(u).join(", ")}], positions_permille: [${g.positions_permille.join(", ")}])`).join(", ") + "]";
const surface = s => `ThemeChromeSurface(fill_rgba: ${u(s.fill_rgba)}, solid_rgba: ${u(s.solid_rgba)}, border_width_px: ${s.border_width_px}, border_rgba: ${u(s.border_rgba)}, radius_px: ${s.radius_px}, blur_px: ${s.blur_px}, saturation_milli: ${s.saturation_milli}, shadows: ${shadowList(s.shadows)}, sheen: [${s.sheen.join(", ")}], glint: [${s.glint.join(", ")}], caustic: [${s.caustic.join(", ")}])`;
function format(c) {
  let o = `ThemeDesktopChrome(present: true, wallpaper: ${gradientList(c.wallpaper)}, window_focused: ${surface(c.window_focused)}, window_idle: ${surface(c.window_idle)}`;
  o += `, title_height_px: ${c.title_height_px}, title_pad_left_px: ${c.title_pad_left_px}, title_pad_right_px: ${c.title_pad_right_px}, title_gap_px: ${c.title_gap_px}, title_separator_rgba: ${u(c.title_separator_rgba)}, title_icon_px: ${c.title_icon_px}, title_icon_fill_rgba: ${u(c.title_icon_fill_rgba)}, icon_radius_px: ${c.icon_radius_px}`;
  o += `, button_width_px: ${c.button_width_px}, button_height_px: ${c.button_height_px}, button_gap_px: ${c.button_gap_px}, button: ${surface(c.button)}, button_group: ${surface(c.button_group)}, button_glyph_rgba: ${u(c.button_glyph_rgba)}, button_glyph_idle_opacity_milli: ${c.button_glyph_idle_opacity_milli}`;
  o += `, content_margin_x_px: ${c.content_margin_x_px}, content_margin_bottom_px: ${c.content_margin_bottom_px}, content_radius_top_px: ${c.content_radius_top_px}, content_radius_bottom_px: ${c.content_radius_bottom_px}, content_fill_rgba: ${u(c.content_fill_rgba)}, content_padding_px: ${c.content_padding_px}`;
  o += `, bar: ${surface(c.bar)}, bar_left_px: ${c.bar_left_px}, bar_right_px: ${c.bar_right_px}, bar_top_px: ${c.bar_top_px}, bar_height_px: ${c.bar_height_px}, bar_padding_x_px: ${c.bar_padding_x_px}, bar_item_padding_x_px: ${c.bar_item_padding_x_px}, item_border_px: ${c.item_border_px}, bar_font_size_px: ${c.bar_font_size_px}`;
  o += `, dock: ${surface(c.dock)}, dock_bottom_px: ${c.dock_bottom_px}, dock_padding_x_px: ${c.dock_padding_x_px}, dock_padding_y_px: ${c.dock_padding_y_px}, dock_gap_px: ${c.dock_gap_px}, dock_item_px: ${c.dock_item_px}, dock_item_padding_x_px: ${c.dock_item_padding_x_px}, dock_item_gap_px: ${c.dock_item_gap_px}, dock_item_radius_px: ${c.dock_item_radius_px}`;
  o += `, dock_icon_px: ${c.dock_icon_px}, dock_font_size_px: ${c.dock_font_size_px}, dock_active_fill_rgba: ${u(c.dock_active_fill_rgba)}, dock_dot_px: ${c.dock_dot_px}, dock_dot_width_px: ${c.dock_dot_width_px}, dock_dot_bottom_px: ${c.dock_dot_bottom_px}, dock_dot_active_rgba: ${u(c.dock_dot_active_rgba)}, dock_dot_running_rgba: ${u(c.dock_dot_running_rgba)}, glyph_rgba: ${u(c.glyph_rgba)}, glyph_stroke_256: ${c.glyph_stroke_256}, glyph_px: ${c.glyph_px}`;
  o += `, button_hover_overlay_rgba: ${u(c.button_hover_overlay_rgba)}, button_pressed_overlay_rgba: ${u(c.button_pressed_overlay_rgba)}, button_close_hover_overlay_rgba: ${u(c.button_close_hover_overlay_rgba)}, button_close_pressed_overlay_rgba: ${u(c.button_close_pressed_overlay_rgba)}, button_close_hover_glyph_rgba: ${u(c.button_close_hover_glyph_rgba)}, button_pressed_scale_milli: ${c.button_pressed_scale_milli}`;
  o += `, dock_hover_fill_rgba: ${u(c.dock_hover_fill_rgba)}, dock_hover_border_rgba: ${u(c.dock_hover_border_rgba)}, dock_hover_lift_px: ${c.dock_hover_lift_px}, dock_pressed_fill_rgba: ${u(c.dock_pressed_fill_rgba)}, dock_pressed_lift_px: ${c.dock_pressed_lift_px}, dock_pressed_scale_milli: ${c.dock_pressed_scale_milli}, dock_active_hover_fill_rgba: ${u(c.dock_active_hover_fill_rgba)}, dock_active_hover_border_rgba: ${u(c.dock_active_hover_border_rgba)}, dock_active_pressed_fill_rgba: ${u(c.dock_active_pressed_fill_rgba)}, dock_active_pressed_border_rgba: ${u(c.dock_active_pressed_border_rgba)}, dock_active_hover_shadows: ${shadowList(c.dock_active_hover_shadows)}`;
  o += `, state_fade_ms: ${c.state_fade_ms}, state_curve_x1_milli: ${c.state_curve_x1_milli}, state_curve_y1_milli: ${c.state_curve_y1_milli}, state_curve_x2_milli: ${c.state_curve_x2_milli}, state_curve_y2_milli: ${c.state_curve_y2_milli}, state_move_ms: ${c.state_move_ms}, state_move_curve_x1_milli: ${c.state_move_curve_x1_milli}, state_move_curve_y1_milli: ${c.state_move_curve_y1_milli}, state_move_curve_x2_milli: ${c.state_move_curve_x2_milli}, state_move_curve_y2_milli: ${c.state_move_curve_y2_milli}, dock_pressed_ms: ${c.dock_pressed_ms})`;
  return o;
}
const IMPORT_PLAIN = "use common.ui.theme_render_snapshot.{ThemeShadowLayer, ThemeMaterialSemantics, ThemeSemanticColors, ThemeRenderSnapshot}";
const IMPORT_CHROME = "use common.ui.theme_render_snapshot.{ThemeShadowLayer, ThemeMaterialSemantics, ThemeSemanticColors, ThemeRenderSnapshot, ThemeGradientLayer, ThemeChromeSurface, ThemeDesktopChrome}";
// Field by field, so that a difference names the field.
function fields(text) { const out = {}; let depth = 0, cur = "", key = null; const body = text.slice(text.indexOf("(") + 1, text.lastIndexOf(")"));
  for (const part of (function* () { let d = 0, c = ""; for (const ch of body) { if (ch === "(" || ch === "[") d++; if (ch === ")" || ch === "]") d--; if (ch === "," && d === 0) { yield c; c = ""; } else c += ch; } if (c.trim()) yield c; })()) { const i = part.indexOf(":"); out[part.slice(0, i).trim()] = part.slice(i + 1).trim(); }
  return out; }

function check(id, write) {
  const file = path.join(repo, `src/lib/common/ui/generated/${id}_theme_snapshot.spl`);
  let gen = fs.readFileSync(file, "utf8");
  const { block, notes } = chrome(id);
  const line = /^    val chrome = (ThemeDesktopChrome\(.*\))$/m.exec(gen);
  if (!block.present) {
    const clean = !/ThemeDesktopChrome|ThemeChromeSurface|ThemeGradientLayer|chrome:/.test(gen.slice(0, gen.indexOf("\nfn _")));
    return { id, ok: clean, messages: [clean ? "no chrome block, as the package asks for none" : "has a chrome block although the package asks for none"], notes };
  }
  const want = format(block);
  if (write) {
    const before = { material: /material_sha256: "([0-9a-f]{64})"/.exec(gen)[1], manifest: /source_manifest_sha256: "([0-9a-f]{64})"/.exec(gen)[1], css: crypto.createHash("sha256").update(gen.slice(gen.indexOf("\nfn _"))).digest("hex") };
    gen = gen.replace(IMPORT_PLAIN, IMPORT_CHROME);
    if (line) gen = gen.replace(line[0], () => `    val chrome = ${want}`);
    else gen = gen.replace(/^(    ThemeRenderSnapshot\(id: .*\)\))$/m, (m, ctor) => `    val chrome = ${want}\n${ctor.slice(0, -1)}, chrome: chrome)`);
    const after = { material: /material_sha256: "([0-9a-f]{64})"/.exec(gen)[1], manifest: /source_manifest_sha256: "([0-9a-f]{64})"/.exec(gen)[1], css: crypto.createHash("sha256").update(gen.slice(gen.indexOf("\nfn _"))).digest("hex") };
    if (JSON.stringify(before) !== JSON.stringify(after) || !/, chrome: chrome\)$/m.test(gen)) return { id, ok: false, messages: ["refused to write: hashes, embedded CSS or the constructor line would not be as expected"], notes };
    fs.writeFileSync(file, gen);
    return { id, ok: true, messages: ["written; material_sha256, source_manifest_sha256 and the embedded CSS unchanged"], notes };
  }
  if (!line) return { id, ok: false, messages: ["no chrome block in the generated file"], notes };
  const messages = [];
  if (!gen.includes(IMPORT_CHROME)) messages.push("import line lacks the chrome types");
  if (!/, chrome: chrome\)$/m.test(gen)) messages.push("the snapshot constructor does not pass chrome");
  if (line[1] !== want) { const a = fields(line[1]), b = fields(want); for (const k of new Set([...Object.keys(a), ...Object.keys(b)])) if (a[k] !== b[k]) messages.push(`${k}: snapshot ${String(a[k]).slice(0, 90)} | CSS ${String(b[k]).slice(0, 90)}`); if (!messages.length) messages.push("text differs in form"); }
  return { id, ok: messages.length === 0, messages: messages.length ? messages : [`all ${Object.keys(fields(want)).length} fields equal the package CSS`], notes };
}
module.exports = { check, format, ALL };
if (require.main === module) {
  const args = process.argv.slice(2); const write = args.includes("--write"), notesOnly = args.includes("--notes");
  const ids = args.filter(a => !a.startsWith("--")); let bad = 0;
  for (const id of ids.length ? ids : ALL) {
    const r = notesOnly ? { id, ok: true, messages: [], notes: chrome(id).notes } : check(id, write);
    if (!r.ok) bad++;
    for (const m of r.messages) console.log(`${r.ok ? "ok  " : "FAIL"} ${id}: ${m}`);
    if (notesOnly || write) for (const n of r.notes) console.log(`     ${id} cannot say: ${n}`);
  }
  process.exit(bad ? 1 : 0);
}
