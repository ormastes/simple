"use strict";
// Generates base.css (x4) and shape.css (x2) from tokens.js.
//   node tools/theme-four-config/gen_base.js [--check]
// Writes config/themes/...; with --check it writes nothing and fails if a file would change.
const fs = require("fs");
const path = require("path");
const repo = path.resolve(__dirname, "../..");
const check = process.argv.includes("--check");
const outRoot = repo;
let drift = 0;
const { T, THEMES } = require("./tokens");
const HEADER = {
  liquid_dark: "Liquid Dark: thick, clear, ink-blue drop. Values from doc/05_design/theme_pro_four_config.md.",
  liquid_light: "Liquid Light: thick, clear, pearl drop. Values from doc/05_design/theme_pro_four_config.md.",
  glass_dark: "Glass Dark: thin, frosted graphite pane. Values from doc/05_design/theme_pro_four_config.md.",
  glass_light: "Glass Light: thin, frosted porcelain pane. Values from doc/05_design/theme_pro_four_config.md.",
};

function parseRoot(css) {
  const out = [];
  for (const line of css.split("\n")) {
    const m = /^\s*(--[\w-]+)\s*:\s*(.*?);?\s*$/.exec(line);
    if (m) out.push([m[1], m[2]]);
  }
  return out;
}

function build(theme, idx) {
  // Token order, and the structural tokens this table does not own, come from the committed file.
  const start = parseRoot(fs.readFileSync(path.join(repo, `config/themes/${theme}/base.css`), "utf8"));
  const seen = new Set();
  const lines = [];
  for (const [name, value] of start) {
    if (seen.has(name)) continue;
    seen.add(name);
    lines.push([name, name in T ? T[name][idx] : value]);
  }
  for (const name of Object.keys(T)) if (!seen.has(name)) lines.push([name, T[name][idx]]);
  const forbidden = ["--radius-", "--spacing-", "--blur-", "--border-width-", "--elevation-"];
  const body = lines.map(([n, v]) => `  ${n}: ${v};`).join("\n");
  for (const f of forbidden) if (body.includes(f)) throw new Error(`${theme}: base contains ${f}: ` + body.split("\n").find(l => l.includes(f)));
  return `/* ${HEADER[theme]} */\n:root {\n${body}\n}\n`;
}

const SHAPE = {
  liquid: {
    "--radius-xs": "6px", "--radius-sm": "10px", "--radius-md": "14px", "--radius-lg": "20px", "--radius-xl": "26px", "--radius-pill": "999px",
    "--blur-subtle": "12px", "--blur-surface": "28px", "--blur-elevated": "40px",
    "--elevation-low": "0 1px 2px rgba(0,0,0,0.16), 0 2px 6px rgba(0,0,0,0.12)",
    "--elevation-mid": "0 2px 4px rgba(0,0,0,0.16), 0 10px 24px rgba(0,0,0,0.20)",
    "--elevation-high": "0 4px 8px rgba(0,0,0,0.18), 0 20px 48px rgba(0,0,0,0.28)",
    "--optical-ior-milli": "1490", "--optical-bevel-px": "8", "--optical-dispersion-milli": "28", "--optical-fresnel-milli": "780", "--optical-specular-power": "36",
  },
  glass: {
    "--radius-xs": "4px", "--radius-sm": "6px", "--radius-md": "8px", "--radius-lg": "12px", "--radius-xl": "16px", "--radius-pill": "999px",
    "--blur-subtle": "20px", "--blur-surface": "44px", "--blur-elevated": "56px",
    "--elevation-low": "0 0 0 1px rgba(0,0,0,0.12), 0 1px 2px rgba(0,0,0,0.14)",
    "--elevation-mid": "0 0 0 1px rgba(0,0,0,0.14), 0 6px 16px rgba(0,0,0,0.18)",
    "--elevation-high": "0 0 0 1px rgba(0,0,0,0.16), 0 14px 32px rgba(0,0,0,0.24)",
    "--optical-ior-milli": "1520", "--optical-bevel-px": "2", "--optical-dispersion-milli": "0", "--optical-fresnel-milli": "520", "--optical-specular-power": "96",
  },
};
const SHAPE_ORDER = ["--radius-xs", "--radius-sm", "--radius-md", "--radius-lg", "--radius-xl", "--radius-pill",
  "--spacing-xs", "--spacing-sm", "--spacing-md", "--spacing-lg", "--spacing-xl", "--border-width-hairline",
  "--blur-subtle", "--blur-surface", "--blur-elevated", "--elevation-low", "--elevation-mid", "--elevation-high",
  "--optical-ior-milli", "--optical-bevel-px", "--optical-dispersion-milli", "--optical-fresnel-milli", "--optical-specular-power", "--optical-min-contrast-milli"];
const SHAPE_COMMON = { "--spacing-xs": "4px", "--spacing-sm": "8px", "--spacing-md": "12px", "--spacing-lg": "16px", "--spacing-xl": "24px", "--border-width-hairline": "1px", "--optical-min-contrast-milli": "7000" };

function shape(family) {
  const v = { ...SHAPE_COMMON, ...SHAPE[family] };
  return `/* ${family} family shape tokens: geometry only (radius, spacing, blur, border width, neutral elevation, optics). */\n:root {\n` +
    SHAPE_ORDER.map(n => `  ${n}: ${v[n]};`).join("\n") + "\n}\n";
}

function write(rel, text) {
  const file = path.join(outRoot, rel);
  if (check) { if (!fs.existsSync(file) || fs.readFileSync(file, "utf8") !== text) { drift++; console.log("DIFFERS " + rel); } return; }
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
}

THEMES.forEach((t, i) => write(`config/themes/${t}/base.css`, build(t, i)));
write("config/themes/families/liquid/shape.css", shape("liquid"));
write("config/themes/families/glass/shape.css", shape("glass"));
if (check) { console.log(drift ? `base/shape: ${drift} file(s) differ` : "base x4 and shape x2 match the generator"); process.exit(drift ? 1 : 0); }
console.log("wrote base x4, shape x2");
