"use strict";
// Keeps the hand-written Simple mirrors of the four configs in step with tokens.js:
//   src/lib/common/ui/glass/tokens.spl   GlassColorTokens.{liquid_light, liquid_dark, pane_light, pane_dark}
//   src/lib/common/ui/glass/theme.spl    liquid_light(), liquid_dark(), glass_light(), glass_dark()
// Only the fields listed below are rewritten, and only inside those functions.  node sync_static_tokens.js [--check]
const fs = require("fs");
const path = require("path");
const { T } = require("./tokens");
const repo = path.resolve(__dirname, "../..");
const check = process.argv.includes("--check");
const COLORS = {
  surface_primary: "--app-surface", surface_secondary: "--app-content-well", surface_tertiary: "--app-content-well-secondary", surface_elevated: "--app-surface-elevated",
  text_secondary: "--ui-dim", text_tertiary: "--ui-dim", on_surface_variant: "--ui-dim", accent_hover: "--ui-accent-cta-hover",
  border_subtle: "--app-border", separator: "--app-border", border_prominent: "--app-border-strong",
  surface_container: "--ui-solid-elevated", surface_container_high: "--ui-control-background", surface_container_highest: "--app-surface-hover",
  surface_level_1: "--app-content-well-secondary", surface_level_2: "--app-content-well", surface_level_3: "--app-surface", surface_level_4: "--app-surface-elevated",
};
const PALETTE = { border: "--app-border", panel_bg: "--app-surface", hover_bg: "--app-surface-hover" };
const { THEMES } = require("./tokens");
const value = (theme, name) => { if (!T[name]) throw new Error("no token " + name); return T[name][THEMES.indexOf(theme)]; };
const resolve = (theme, name) => { let v = value(theme, name); for (let i = 0; i < 6 && /^var\((--[\w-]+)\)$/.test(v); i++) v = value(theme, /^var\((--[\w-]+)\)$/.exec(v)[1]); return v; };
let stale = 0;
function sync(file, fns, fields) {
  const p = path.join(repo, file);
  let s = fs.readFileSync(p, "utf8");
  for (const [fn, theme] of fns) {
    const start = s.search(new RegExp(`^ *(?:pub )?(?:static )?fn ${fn}\\(\\) -> \\w+:`, "m"));
    if (start < 0) throw new Error(`${file}: no ${fn}()`);
    const from = s.indexOf("\n", start) + 1;
    const next = s.slice(from).search(/^ *(?:pub )?(?:static )?fn \w+\(/m);
    const end = next < 0 ? s.length : from + next;
    let body = s.slice(start, end);
    for (const [field, token] of Object.entries(fields)) {
      const want = resolve(theme, token);
      let found = false;
      body = body.replace(new RegExp(`(\\n +${field}: )"([^"]*)"`), (m, a, old) => { found = true; if (old !== want) { stale++; console.log(`${file} ${fn}.${field}: ${old} -> ${want}`); } return `${a}"${want}"`; });
      if (!found) throw new Error(`${file} ${fn}: no text value for ${field}`);
    }
    s = s.slice(0, start) + body + s.slice(end);
  }
  if (!check) fs.writeFileSync(p, s);
}
sync("src/lib/common/ui/glass/tokens.spl", [["liquid_light", "liquid_light"], ["liquid_dark", "liquid_dark"], ["pane_light", "glass_light"], ["pane_dark", "glass_dark"]], COLORS);
sync("src/lib/common/ui/glass/theme.spl", [["liquid_light", "liquid_light"], ["liquid_dark", "liquid_dark"], ["glass_light", "glass_light"], ["glass_dark", "glass_dark"]], PALETTE);
console.log(stale ? `${stale} field(s) ${check ? "are stale" : "updated"}` : "the static mirrors match tokens.js");
process.exit(check && stale ? 1 : 0);
