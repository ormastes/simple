"use strict";
// The CSS a page gets for one of the four configs, built in Node from the committed sources:
// the structural adapter (the string literals of generate_package_css in src/app/ui.web/html_css.spl) followed by the
// package files in loader order (family shape, family widgets, theme base). The four configs have no theme-local
// widget files and no icon CSS. The Simple-emitted CSS (app.ui.web.html.generate_css) is the production path; this
// mirror exists for tools that cannot run Simple, and `node compose.js --check <dir>` compares it with emitted files.
//
//   const { fullCss, fontFace, composedCss } = require("./compose.js");
//   fullCss(theme, root, extraCss)   font faces + adapter + package + extraCss   (root: a checkout or an export of it)
//   node compose.js <theme> [out.css] [--root <dir>] [--no-fonts]
const fs = require("fs");
const path = require("path");
const { execSync } = require("child_process");
const HERE = path.resolve(__dirname, "../..");
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];

function adapterCss(root) {
  const spl = fs.readFileSync(path.join(root || HERE, "src/app/ui.web/html_css.spl"), "utf8");
  const parts = [...spl.matchAll(/^ {4}parts\.push\("((?:[^"\\]|\\.)*)"\)\r?$/gm)];
  if (parts.length < 50) throw new Error("html_css.spl: the adapter literals were not found (" + parts.length + ")");
  return parts.map(m => JSON.parse('"' + m[1].replace(/\\'/g, "'") + '"')).join("");
}
function packageCss(theme, root) {
  if (!THEMES.includes(theme)) throw new Error("not one of the four configs: " + theme);
  const family = theme.startsWith("liquid") ? "liquid" : "glass";
  const read = p => { const s = fs.readFileSync(path.join(root || HERE, p), "utf8"); if (!s.trim()) throw new Error("empty " + p); return s; };
  return [read(`config/themes/families/${family}/shape.css`), read(`config/themes/families/${family}/widgets/defaults.css`), read(`config/themes/${theme}/base.css`)].join("\n");
}
// The adapter always comes from this checkout unless the root has one (an export of config/themes alone has none).
function composedCss(theme, root) {
  const hasAdapter = root && fs.existsSync(path.join(root, "src/app/ui.web/html_css.spl"));
  return adapterCss(hasAdapter ? root : HERE) + "\n" + packageCss(theme, root);
}
// The bundled UI fonts, as files next to the build output; taken from the repository objects because a checkout may be sparse.
function fontFace(cacheDir) {
  const dir = cacheDir || path.join(HERE, "build/theme_four_config/fonts");
  const get = (name, blob) => {
    const f = path.join(dir, name);
    if (!fs.existsSync(f)) { fs.mkdirSync(dir, { recursive: true }); fs.writeFileSync(f, execSync(`git show "HEAD:${blob}"`, { cwd: HERE, maxBuffer: 1 << 26 })); }
    return f.replace(/\\/g, "/");
  };
  const nunito = get("Nunito.ttf", "assets/fonts/google-fonts/ofl/nunito/Nunito[wght].ttf");
  const mono = get("NotoSansMono.ttf", "assets/fonts/google-fonts/ofl/notosansmono/NotoSansMono[wdth,wght].ttf");
  return `@font-face { font-family: "Nunito"; src: url("file:///${nunito}"); font-weight: 200 1000; }\n@font-face { font-family: "Noto Sans Mono"; src: url("file:///${mono}"); font-weight: 100 900; }\n`;
}
const fullCss = (theme, root, extra) => fontFace() + composedCss(theme, root) + "\n" + (extra || "");
module.exports = { THEMES, adapterCss, packageCss, composedCss, fontFace, fullCss };

if (require.main === module) {
  const a = process.argv.slice(2);
  const opt = n => { const i = a.indexOf(n); return i >= 0 ? a[i + 1] : ""; };
  if (a[0] === "--check") {
    // Emitted files are <dir>/<theme>.css as written by the Simple renderer.
    let bad = 0;
    for (const t of THEMES) {
      const f = path.join(a[1], t + ".css");
      if (!fs.existsSync(f)) { console.log(`${t}: no emitted file`); bad++; continue; }
      const emitted = fs.readFileSync(f, "utf8").replace(/\r\n/g, "\n"), pkg = packageCss(t).replace(/\r\n/g, "\n"), ad = adapterCss().replace(/\r\n/g, "\n");
      const okAdapter = emitted.startsWith(ad.slice(0, 2000)), okPkg = emitted.includes(pkg.trim());
      console.log(`${t}: adapter ${okAdapter ? "same start" : "DIFFERS"}, package files ${okPkg ? "contained unchanged" : "DIFFER"}`);
      if (!okAdapter || !okPkg) bad++;
    }
    process.exit(bad ? 1 : 0);
  }
  const theme = a[0], out = a[1] && !a[1].startsWith("--") ? a[1] : "";
  const css = a.includes("--no-fonts") ? composedCss(theme, opt("--root")) : fullCss(theme, opt("--root"), "");
  if (out) { fs.writeFileSync(out, css); console.log(`${out} ${css.length}`); } else process.stdout.write(css);
}
