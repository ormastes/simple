"use strict";
// Theme CSS composition. packageCss mirrors generate_package_css (structural
// adapter from html_css.spl + theme package) and feeds the reference themes;
// productionCss mirrors generate_css. Both are needed because the Simple theme
// package loader fails under `simple run`
// (nogc_sync_mut/ui/theme_package.spl:1094). Theme files are read in the
// loader's order (shape, family widgets, base, theme widgets); icon variables
// are not reproduced.

const fs = require("fs");
const path = require("path");
const { MARKER } = require("./theme_gallery_compose");
const FOUR_CONFIG = require("../theme-four-config/compose.js");

function packageCss(repo, theme) {
  if (FOUR_CONFIG.THEMES.includes(theme)) {
    const adapter = FOUR_CONFIG.adapterCss(repo);
    const pkg = FOUR_CONFIG.packageCss(theme, repo);
    return `${adapter}\n${MARKER}${theme} fingerprint=compose-js */\n${pkg}`;
  }
  const read = p => { try { return fs.readFileSync(path.join(repo, p), "utf8"); } catch (err) { if (err.code === "ENOENT") return ""; throw err; } };
  const value = (sdn, key) => { const m = sdn.match(new RegExp(`^${key}:\\s*(\\S+)`, "m")); return m ? m[1] : ""; };
  const registry = read("config/themes/theme.sdn");
  const required = [...((registry.match(/^required_widgets:\s*\n((?:\s+- .*\n?)+)/m) || [])[1] || "").matchAll(/- (\S+)/g)].map(m => m[1]);
  const themeSdn = read(`config/themes/${theme}/theme.sdn`);
  const family = value(themeSdn, "family");
  const familySdn = read(`config/themes/families/${family}/theme.sdn`);
  if (!themeSdn || !familySdn) throw new Error("unknown theme package: " + theme);
  const widgets = dir => (dir ? required.map(w => read(`${dir}/${w}.css`)).filter(Boolean).join("\n") : "");
  const familyDir = value(familySdn, "widget_css_dir");
  const composed = [read(value(familySdn, "shape_css")), read(`${familyDir}/defaults.css`), widgets(familyDir),
    read(value(themeSdn, "base_css")), widgets(value(themeSdn, "widget_css_dir"))].join("\n");

  const spl = read("src/app/ui.web/html_css.spl");
  const adapter = [...spl.matchAll(/^ {4}parts\.push\("((?:[^"\\]|\\.)*)"\)\r?$/gm)]
    .map(m => JSON.parse('"' + m[1].replace(/\\'/g, "'") + '"')).join("");
  const expected = (spl.match(/parts\.push\(/g) || []).length;
  const got = [...spl.matchAll(/^ {4}parts\.push\(".*"\)\r?$/gm)].length;
  if (!got || got !== expected) throw new Error(`html_css.spl adapter shape changed (${got}/${expected} literals)`);
  return `${adapter}\n${MARKER}${theme} fingerprint=node-mirror */\n${composed}`;
}

// Production composition (app.ui.web.html generate_css): legacy fallback
// (from Simple) + the theme package; responsive rules are inactive at 1440 px; no structural adapter.
function productionCss(repo, theme, legacyCss) {
  const colors = { close: "#FF5F57", min: "#FFBD2E", max: "#28CA41", close_hover: "#FF3B30", min_hover: "#FF9500", max_hover: "#30D158" };
  let legacy = legacyCss;
  for (const [k, v] of Object.entries(colors)) legacy = legacy.split(`{wm_${k}}`).join(v);
  const full = packageCss(repo, theme);
  return `${legacy}\n${full.slice(full.indexOf(MARKER))}`;
}

module.exports = { packageCss, productionCss };
