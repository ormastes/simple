"use strict";
// Window-title typography: what the package CSS says against what the generated snapshot says.
//
//   node snapshot_title_font.js            compare; exit 1 on a difference
//   node snapshot_title_font.js --write    bring font_weight / font_size_px of the snapshot in line and recompute
//                                          material_sha256, WITHOUT the Simple generator
//
// The snapshot's material describes the window chrome, and the window manager and SimpleOS draw titles from it.
// The generator (src/lib/nogc_sync_mut/ui/theme_package.spl, _material_from_css) takes weight and size from the last
// exact `.wm-title` rule of the composed package CSS, and from --font-weight-normal / --font-size-base when the
// package has none.
//
// --write is a stand-in for running that generator when no native build may run. It refuses to touch a file unless
// it first reproduces the stored material_sha256 from the fields in the file (the same canonical text as
// normalized_theme_material_text in src/lib/common/ui/theme_render_snapshot.spl), so the new hash is the one the
// generator will write. Regenerate with the generator afterwards and confirm the files do not change.
const fs = require("fs"); const path = require("path"); const crypto = require("crypto");
const repo = path.resolve(__dirname, "../..");
const rd = f => fs.readFileSync(path.join(repo, f), "utf8");
const write = process.argv.includes("--write");
const ids = process.argv.slice(2).filter(a => !a.startsWith("--"));
const THEMES = ids.length ? ids : ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
const sdn = (t, k) => { const m = new RegExp("^" + k + ":\\s*(.*)$", "m").exec(t); return m ? m[1].trim() : ""; };
const tok = (css, name) => { const m = new RegExp("^\\s*" + name + ":\\s*(.*?);?\\s*$", "m").exec(css); return m ? m[1] : null; };

// Last exact `.wm-title` rule that declares the property, in cascade order (as the generator reads it).
function titleDecl(css, prop) {
  let value = null;
  for (const block of css.split("}")) {
    const i = block.indexOf("{"); if (i < 0) continue;
    if (!block.slice(0, i).split(",").some(s => s.trim() === ".wm-title")) continue;
    for (const d of block.slice(i + 1).split(";")) { const t = d.trim(); if (t.startsWith(prop + ":")) value = t.slice(prop.length + 1).trim(); }
  }
  return value;
}
const unq = s => JSON.parse('"' + s.replace(/\\'/g, "'") + '"');
function parse(gen) {
  const shadows = name => { const m = new RegExp(`val ${name} = \\[(.*)\\]\\n`).exec(gen); if (!m) return []; return [...m[1].matchAll(/ThemeShadowLayer\(offset_x_px: (-?\d+), offset_y_px: (-?\d+), blur_radius_px: (-?\d+), spread_radius_px: (-?\d+), rgba: (\d+)u32, inset: (true|false)\)/g)].map(x => ({ x: x[1], y: x[2], blur: x[3], spread: x[4], rgba: x[5], inset: x[6] })); };
  const mat = /val material = ThemeMaterialSemantics\((.*)\)\n/.exec(gen)[1];
  const num = k => { const m = new RegExp(`\\b${k}: (-?\\d+)(?:u32)?[,)]|\\b${k}: (-?\\d+)(?:u32)?$`).exec(mat + ","); return m[1] || m[2]; };
  const str = k => unq(new RegExp(`\\b${k}: "((?:[^"\\\\]|\\\\.)*)"`).exec(mat)[1]);
  const bool = k => new RegExp(`\\b${k}: (true|false)`).exec(mat)[1];
  return { mat, shadows, num, str, bool };
}
function canonical(p, over) {
  const n = k => (over && k in over ? String(over[k]) : p.num(k));
  const sh = (prefix, list) => `${prefix}.count=${list.length}\n` + list.map((s, i) => `${prefix}.${i}.x=${s.x}\n${prefix}.${i}.y=${s.y}\n${prefix}.${i}.blur=${s.blur}\n${prefix}.${i}.spread=${s.spread}\n${prefix}.${i}.rgba=${s.rgba}\n${prefix}.${i}.inset=${s.inset}\n`).join("");
  let o = "theme-material-v2\n";
  for (const k of ["desktop_fill_rgba", "window_fill_rgba", "active_title_fill_rgba", "inactive_title_fill_rgba", "surface_alpha_milli", "backdrop_blur_px", "backdrop_saturation_milli", "border_width_px", "border_rgba", "corner_radius_px"]) o += `${k}=${n(k)}\n`;
  o += sh("active_shadow", p.shadows("active")) + sh("inactive_shadow", p.shadows("inactive"));
  o += `font_family=${p.str("font_family")}\nfont_size_px=${n("font_size_px")}\nfont_weight=${n("font_weight")}\n`;
  for (const k of ["text_rgba", "secondary_text_rgba", "solid_fallback_rgba", "fallback_contrast_milli"]) o += `${k}=${n(k)}\n`;
  o += `window_gradient_available=${p.bool("window_gradient_available")}\nwindow_gradient_start_rgba=${n("window_gradient_start_rgba")}\nwindow_gradient_end_rgba=${n("window_gradient_end_rgba")}\nwindow_gradient_source_css=${p.str("window_gradient_source_css")}\n`;
  return o;
}
const sha = s => crypto.createHash("sha256").update(s, "utf8").digest("hex");
let bad = 0;
for (const id of THEMES) {
  const file = `src/lib/common/ui/generated/${id}_theme_snapshot.spl`;
  let gen = rd(file);
  const theme = rd(`config/themes/${id}/theme.sdn`); const fam = rd(`config/themes/families/${sdn(theme, "family")}/theme.sdn`);
  const shape = rd(sdn(fam, "shape_css"));
  const base = rd(sdn(theme, "base_css"));
  const css = [shape, rd(sdn(fam, "widget_css_dir") + "/defaults.css"), base].join("\n");
  const resolveVar = val => {
    if (!val) return null;
    const m = /^var\(\s*(--[\w-]+)\s*(?:,\s*([^)]+))?\)$/.exec(val.trim());
    if (!m) return val.trim();
    return tok(base, m[1]) || tok(shape, m[1]) || (m[2] ? m[2].trim() : null);
  };
  const plain = (v, re) => { const r = resolveVar(v); return (r && re.test(r) ? r : null); };
  const want = {
    font_weight: parseInt(plain(titleDecl(css, "font-weight"), /^\d+$/) || tok(base, "--font-weight-normal") || "400", 10),
    font_size_px: parseInt(plain(titleDecl(css, "font-size"), /^\d+px$/) || tok(base, "--font-size-base") || "14", 10),
  };
  const p = parse(gen);
  const have = { font_weight: Number(p.num("font_weight")), font_size_px: Number(p.num("font_size_px")) };
  const other = `colour ${titleDecl(css, "color")}, line height ${titleDecl(css, "line-height")}, letter spacing ${titleDecl(css, "letter-spacing") || "normal"}, family ${tok(base, "--font-main")}`;
  const same = have.font_weight === want.font_weight && have.font_size_px === want.font_size_px;
  console.log(`${same ? "ok  " : "FAIL"} ${id}: title in CSS weight ${want.font_weight}, size ${want.font_size_px}px; snapshot weight ${have.font_weight}, size ${have.font_size_px}px  (${other})`);
  if (same) continue;
  if (!write) { bad++; continue; }
  const stored = /material_sha256: "([0-9a-f]{64})"/.exec(gen)[1];
  if (sha(canonical(p)) !== stored) { console.log(`     ${id}: cannot reproduce the stored material hash from the file, not written`); bad++; continue; }
  const next = sha(canonical(p, want));
  const mat2 = p.mat.replace(/\bfont_weight: \d+/, `font_weight: ${want.font_weight}`).replace(/\bfont_size_px: \d+/, `font_size_px: ${want.font_size_px}`);
  gen = gen.replace(p.mat, () => mat2).split(stored).join(next);
  fs.writeFileSync(path.join(repo, file), gen);
  console.log(`     ${id}: stored hash reproduced; written, material_sha256 ${stored.slice(0, 12)} -> ${next.slice(0, 12)}`);
}
process.exit(bad ? 1 : 0);
