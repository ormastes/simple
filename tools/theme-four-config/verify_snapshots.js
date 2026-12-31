"use strict";
// Checks generated snapshot modules against the source files without using Simple:
// composed CSS = shape + family widgets + base + theme widgets + icons, and material numbers = token values.
const fs = require("fs"); const path = require("path");
const repo = path.resolve(__dirname, "../..");
const rd = f => fs.existsSync(path.join(repo, f)) ? fs.readFileSync(path.join(repo, f), "utf8") : "";
const sdnRoot = (t, k) => { const m = new RegExp("^" + k + ":\\s*(.*)$", "m").exec(t); return m ? m[1].trim() : ""; };
const registry = rd("config/themes/theme.sdn");
const section = name => { const out = []; let on = false; for (const l of registry.split("\n")) { if (/^\S.*:$/.test(l)) on = l.trim() === name + ":"; else if (on && l.trim().startsWith("- ")) out.push(l.trim().slice(2)); } return out; };
const widgets = section("required_widgets");
const tok = (css, name) => { const m = new RegExp("^\\s*" + name.replace(/[-]/g, "\\-") + ":\\s*(.*?);?\\s*$", "m").exec(css); return m ? m[1] : null; };
function argb(v) {
  let m = /^rgba\(([^)]+)\)$/.exec(v); if (m) { const p = m[1].split(",").map(s => s.trim()); const a = Math.floor((Math.min(1000, Math.round(parseFloat(p[3]) * 1000)) * 255 + 500) / 1000); return ((a << 24) | (p[0] << 16) | (p[1] << 8) | +p[2]) >>> 0; }
  m = /^#([0-9a-f]{6})$/i.exec(v); if (m) return (0xFF000000 | parseInt(m[1], 16)) >>> 0;
  return null;
}
let bad = 0; const say = (ok, msg) => { if (!ok) bad++; console.log((ok ? "ok   " : "FAIL ") + msg); };
for (const id of process.argv.slice(2).length ? process.argv.slice(2) : ["liquid_dark", "liquid_light", "glass_dark", "glass_light", "aetheric_dark", "fluid_light", "fluid_dark", "aqua_light", "aqua_dark"]) {
  const gen = rd(`src/lib/common/ui/generated/${id}_theme_snapshot.spl`);
  if (!gen) { say(false, id + ": generated file missing"); continue; }
  const theme = rd(`config/themes/${id}/theme.sdn`); const famId = sdnRoot(theme, "family");
  const fam = rd(`config/themes/families/${famId}/theme.sdn`);
  const shape = rd(sdnRoot(fam, "shape_css")); const base = rd(sdnRoot(theme, "base_css"));
  const famDir = sdnRoot(fam, "widget_css_dir"); const locDir = sdnRoot(theme, "widget_css_dir");
  let famW = rd(famDir + "/defaults.css"); for (const w of widgets) { const c = rd(`${famDir}/${w}.css`); if (c) famW += "\n" + c; }
  let locW = ""; for (const w of widgets) { const c = rd(`${locDir}/${w}.css`); if (c) locW += "\n" + c; }
  const composed = [...gen.matchAll(/r"""([\s\S]*?)"""/g)].map(m => m[1]).join("");
  const head = `${shape}\n${famW}\n${base}\n${locW}\n`;
  const same = composed.startsWith(head);
  let at = -1; if (!same) { for (let i = 0; i < Math.min(head.length, composed.length); i++) if (head[i] !== composed[i]) { at = i; break; } }
  say(same, `${id}: composed CSS begins with shape + family widgets + base + theme widgets (${head.length} chars)` + (same ? "" : ` first difference at ${at}: ${JSON.stringify(head.slice(at - 20, at + 40))} vs ${JSON.stringify(composed.slice(at - 20, at + 40))}`));
  const icons = composed.slice(head.length);
  say(/^:root \{\n(  --theme-icon-[\w-]+: .*;\n)+\}\n\n?$/.test(icons), `${id}: the rest is the icon token block (${icons.split("\n").length - 3} lines)`);
  const num = k => { const m = new RegExp(k + ": (\\d+)").exec(gen); return m ? Number(m[1]) : null; };
  const chk = (k, want) => say(num(k) === want, `${id}: ${k} = ${num(k)} (source ${want})`);
  chk("window_fill_rgba", argb(tok(base, "--app-surface")));
  chk("desktop_fill_rgba", argb(tok(base, "--app-bg")));
  chk("text_rgba", argb(tok(base, "--ui-fg")));
  chk("border_rgba", argb(tok(base, "--app-border")));
  chk("backdrop_blur_px", parseInt(tok(shape, "--blur-surface"), 10));
  chk("border_width_px", parseInt(tok(shape, "--border-width-hairline"), 10));
  chk("corner_radius_px", parseInt(tok(shape, "--radius-lg"), 10));
  // The material font is the window title's: the last exact .wm-title rule of the package CSS, else the base tokens.
  const titleDecl = prop => { let value = null; for (const block of head.split("}")) { const i = block.indexOf("{"); if (i < 0) continue; if (!block.slice(0, i).split(",").some(s => s.trim() === ".wm-title")) continue; for (const d of block.slice(i + 1).split(";")) { const t = d.trim(); if (t.startsWith(prop + ":")) value = t.slice(prop.length + 1).trim(); } } return value; };
  // Resolve one var(--token) reference against base/shape CSS, matching _chrome_resolve in _material_from_css.
  const resolveVar = val => {
    if (!val) return null;
    const m = /^var\(\s*(--[\w-]+)\s*(?:,\s*([^)]+))?\)$/.exec(val.trim());
    if (!m) return val.trim();
    return tok(base, m[1]) || tok(shape, m[1]) || (m[2] ? m[2].trim() : null);
  };
  const plain = (val, re) => { const r = resolveVar(val); return (r && re.test(r) ? r : null); };
  chk("font_size_px", parseInt(plain(titleDecl("font-size"), /^\d+px$/) || tok(base, "--font-size-base"), 10));
  chk("font_weight", parseInt(plain(titleDecl("font-weight"), /^\d+$/) || tok(base, "--font-weight-normal") || "400", 10));
  say(new RegExp(`id: "${id}", family_id: "${famId}"`).test(gen), `${id}: id and family ${famId}`);
  // The desktop chrome block: every field against the rules of the package CSS; absent where the package asks for none.
  { const r = require("./snapshot_chrome.js").check(id, false); say(r.ok, `${id}: desktop chrome, ${r.messages.join("; ")}`); }
  say(gen.includes(`source_reference: "${sdnRoot(theme, "source_raw_reference")}"`), `${id}: source reference`);
}
// The shared glyph table and its generated module: both as glyphs.js writes them from the glyph tokens.
{ const r = require("child_process").spawnSync(process.execPath, [require("path").join(__dirname, "glyphs.js"), "--check"], { encoding: "utf8" });
  say(r.status === 0, `app glyphs: table and generated module ${r.status === 0 ? "equal" : "DIFFER from"} what the glyph tokens give${r.status === 0 ? "" : "\n" + r.stdout}`); }
console.log(bad ? `FAILED: ${bad}` : "all snapshot checks passed");
process.exit(bad ? 1 : 0);
