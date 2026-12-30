"use strict";
// Compiles defaults.tpl.css into the two family widget files.
//   node tools/theme-four-config/gen_widgets.js [--check]
const fs = require("fs");
const path = require("path");
const repo = path.resolve(__dirname, "../..");
const outRoot = repo;
const check = process.argv.includes("--check");
let drift = 0;
const tpl = fs.readFileSync(path.join(__dirname, "defaults.tpl.css"), "utf8").replace(/\r\n/g, "\n");

const STATES = {
  "%hover": [":hover", '[data-ui-hover="true"]'],
  "%press": [":active", '[data-ui-pressed="true"]'],
  "%fv": [":focus-visible", '[data-ui-focus-visible="true"]'],
  "%focus": [":focus", '[data-focused="true"]', ".focused"],
  "%disabled": [":disabled", "[disabled]", ".disabled"],
};
const STATE_RE = /%(hover|press|fv|focus|disabled)/;

function splitTop(list) {
  const out = []; let depth = 0, cur = "";
  for (const ch of list) {
    if (ch === "(" || ch === "[") depth++;
    if (ch === ")" || ch === "]") depth--;
    if (ch === "," && depth === 0) { out.push(cur); cur = ""; } else cur += ch;
  }
  if (cur.trim()) out.push(cur);
  return out.map(s => s.trim()).filter(Boolean);
}
function expandSelector(sel) {
  const m = STATE_RE.exec(sel);
  if (!m) return [sel];
  const key = "%" + m[1];
  return STATES[key].flatMap(v => expandSelector(sel.replace(key, v)));
}
function expandStates(css) {
  return css.replace(/([^{}]*)\{/g, (all, pre) => {
    if (!STATE_RE.test(pre)) return all;
    const cut = pre.includes("*/") ? pre.lastIndexOf("*/") + 2 : 0;
    const head = pre.slice(0, cut), list = pre.slice(cut);
    const lead = /^\s*/.exec(list)[0];
    return head + lead + splitTop(list).flatMap(expandSelector).join(",\n") + " {";
  });
}
function variantBlock(body, attr, media) {
  const rules = body.trim().split("\n").filter(l => l.trim());
  const scoped = rules.map(l => {
    const i = l.indexOf("{");
    return splitTop(l.slice(0, i)).map(s => `:root[${attr}] ${s}`).join(", ") + " " + l.slice(i);
  }).join("\n");
  // The media form carries the weight of the attribute form (:root plus one attribute), written as a doubled :root:
  // without it a rule of this block lost against the theme's own nested-surface rules, which the attribute form beats.
  const byMedia = rules.map(l => {
    const i = l.indexOf("{");
    return "  " + splitTop(l.slice(0, i)).map(s => `:root:root ${s}`).join(", ") + " " + l.slice(i);
  }).join("\n");
  return scoped + `\n@media (${media}) {\n` + byMedia + "\n}";
}
function build(family) {
  const L = family === "liquid";
  let css = tpl;
  css = css.replace(/\/\*<L\*\/\n([\s\S]*?)\/\*L>\*\/\n/g, (_, b) => L ? b : "");
  css = css.replace(/\/\*<G\*\/\n([\s\S]*?)\/\*G>\*\/\n/g, (_, b) => L ? "" : b);
  css = css.replace(/\$\[([^|\]]*)\|([^\]]*)\]/g, (_, a, b) => L ? a : b);
  css = css.replace(/%RT\{\n([\s\S]*?)%\}/g, (_, b) => variantBlock(b, 'data-wm-transparency="reduced"', "prefers-reduced-transparency: reduce"));
  css = css.replace(/%HC\{\n([\s\S]*?)%\}/g, (_, b) => variantBlock(b, 'data-wm-contrast="more"', "prefers-contrast: more"));
  css = expandStates(css);
  if (/\$\[|%hover|%press|%fv|%focus|%disabled|%RT|%HC|\/\*[<LG]/.test(css)) throw new Error("unexpanded macro in " + family + ": " + /.*(\$\[|%hover|%press|%fv|%focus|%disabled|%RT|%HC).*/.exec(css)[0].slice(0, 200));
  if (/^\s*--[\w-]+\s*:/m.test(css)) throw new Error("widget css defines a token");
  return css;
}
for (const family of ["liquid", "glass"]) {
  const file = path.join(outRoot, `config/themes/families/${family}/widgets/defaults.css`);
  const text = build(family);
  if (check) { if (fs.readFileSync(file, "utf8") !== text) { drift++; console.log("DIFFERS " + file); } continue; }
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
  console.log(family, fs.statSync(file).size);
}
if (check) { console.log(drift ? `widgets: ${drift} file(s) differ` : "both family widget files match the generator"); process.exit(drift ? 1 : 0); }
