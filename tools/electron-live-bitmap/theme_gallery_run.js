#!/usr/bin/env node
"use strict";
// Repeatable theme gallery: build pages, capture and measure in Electron, then
// write the contact sheet.
//   node tools/electron-live-bitmap/theme_gallery_run.js [--themes a,b]
//     [--package-only] [--simple-css] [--simple-body] [--skip-render]
//     [--no-references]
// Default: production CSS (legacy sheet evaluated by one `simple run`, plus the
// theme package) and Node-mirrored widget markup. --package-only skips Simple and
// uses generate_package_css composition instead. --simple-css / --simple-body
// use the full Simple renderer, which fails today.
// Env: SIMPLE_BIN, ELECTRON_BIN.

const { spawnSync } = require("child_process");
const fs = require("fs");
const path = require("path");
const { PAGES } = require("./theme_gallery_compose");
const { pageHtml } = require("./theme_gallery_widgets");
const { packageCss, productionCss } = require("./theme_gallery_css");
const { legacyScript } = require("./theme_gallery_legacy");

const repo = path.resolve(__dirname, "../..");
const out = path.join(repo, "build/theme_gallery");
const gallery = path.join(repo, "examples/06_io/ui/theme_gallery");
// Self-ignored scratch outside build/: other jobs in this repository delete
// build/ while a run is in progress.
const work = path.join(gallery, ".work");
const workPages = path.join(work, "pages");

const args = process.argv.slice(2);
const flag = name => args.includes(name);
const option = (name, dflt) => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : dflt; };
const themes = option("--themes", "liquid_light,liquid_dark,glass_dark,fluid_light").split(",");
const simpleCss = flag("--simple-css");
const simpleBody = flag("--simple-body");
const packageOnly = flag("--package-only");

const simple = process.env.SIMPLE_BIN || path.join(repo, "bin/release", process.platform === "win32" ? "x86_64-pc-windows-msvc/simple.exe" : "x86_64-unknown-linux-gnu/simple");
const electron = process.env.ELECTRON_BIN || (process.platform === "win32"
  ? path.join(process.env.APPDATA || "", "npm/node_modules/electron/dist/electron.exe")
  : "electron");

function run(bin, argv, env) {
  console.log(`> ${bin} ${argv.join(" ")}`);
  const r = spawnSync(bin, argv, { cwd: repo, stdio: ["ignore", "inherit", "inherit"], env: { ...process.env, ...env } });
  if (r.error) throw r.error;
  return r.status;
}

const rel = p => path.relative(repo, p).replace(/\\/g, "/");
const template = (page, theme) => fs.readFileSync(path.join(gallery, `gallery_${page}.ui.sdn.in`), "utf8").replace("theme: __THEME__", "theme: " + theme);
const cssFile = theme => path.join(workPages, `${theme}.css`);
const pageFile = (theme, page) => path.join(workPages, `${theme}__${page}.html`);

function build() {
  fs.rmSync(work, { recursive: true, force: true });
  fs.mkdirSync(path.join(work, "src"), { recursive: true });
  fs.mkdirSync(workPages, { recursive: true });
  fs.writeFileSync(path.join(work, ".gitignore"), "*\n");
  const jobs = [];
  for (const theme of themes) {
    if (simpleCss) jobs.push(["css", theme, rel(cssFile(theme))]);
    for (const page of PAGES) {
      if (!simpleBody) continue;
      const sdn = path.join(work, "src", `${theme}__${page}.ui.sdn`);
      fs.writeFileSync(sdn, template(page, theme));
      jobs.push(["page", rel(sdn), rel(pageFile(theme, page))]);
    }
  }
  if (simpleCss) jobs.push(["adapter", themes[0], rel(path.join(workPages, "adapter.css"))]);
  if (jobs.length) {
    fs.writeFileSync(path.join(work, "render_jobs.txt"), jobs.map(j => j.join("|")).join("\n") + "\n");
    const status = run(simple, ["run", rel(path.join(gallery, "render_gallery_pages.spl"))]);
    const absent = jobs.map(j => j[2]).filter(p => !fs.existsSync(path.join(repo, p)));
    if (status !== 0 || absent.length) throw new Error(`simple render failed, exit ${status}; missing: ${absent.join(", ")}`);
  }
  if (!simpleCss) {
    const legacy = {};
    if (!packageOnly) {
      const dir = path.join(work, "legacy");
      fs.mkdirSync(dir, { recursive: true });
      for (const theme of themes) legacy[theme] = rel(path.join(dir, `${theme}.css`));
      fs.writeFileSync(path.join(dir, "legacy_css.spl"), legacyScript(repo, legacy));
      const status = run(simple, ["run", rel(path.join(dir, "legacy_css.spl"))]);
      const absent = Object.values(legacy).filter(p => !fs.existsSync(path.join(repo, p)));
      if (status !== 0 || absent.length) throw new Error(`legacy css failed, exit ${status}; missing: ${absent.join(", ")}`);
    }
    for (const theme of themes) fs.writeFileSync(cssFile(theme), packageOnly ? packageCss(repo, theme)
      : productionCss(repo, theme, fs.readFileSync(path.join(repo, legacy[theme]), "utf8")));
    fs.writeFileSync(path.join(workPages, "adapter.css"), packageCss(repo, themes[0]));
  }
  if (!simpleBody) {
    for (const theme of themes) {
      const css = fs.readFileSync(cssFile(theme), "utf8");
      for (const page of PAGES) fs.writeFileSync(pageFile(theme, page), pageHtml(template(page, theme), css));
    }
  }
  fs.writeFileSync(path.join(workPages, "producer.json"), JSON.stringify({
    css: simpleCss ? "simple generate_css"
      : packageOnly ? "node mirror of generate_package_css"
      : "production composition: legacy sheet evaluated by Simple (responsive rules omitted, inactive at 1440 px), theme package composed in Node",
    referenceCss: "structural adapter (generate_package_css path) + reference palette",
    body: simpleBody ? "simple render_html_tree" : "node mirror of html_widgets.spl",
  }, null, 2) + "\n");
}

if (!flag("--skip-render")) build();
fs.rmSync(out, { recursive: true, force: true });
fs.mkdirSync(out, { recursive: true });
fs.cpSync(workPages, path.join(out, "pages"), { recursive: true });

const env = {
  THEME_GALLERY_DIR: out,
  THEME_GALLERY_THEMES: themes.join(","),
  THEME_GALLERY_REFERENCES: flag("--no-references") ? "" : path.join(gallery, "reference_themes.json"),
};
const harness = run(electron, [path.join(__dirname, "theme_gallery_harness.js")], env);
const sheet = run(electron, [path.join(__dirname, "theme_gallery_sheet.js")], env);
// Mirror the results so a concurrent clean of build/ cannot lose them.
fs.cpSync(out, path.join(work, "output"), { recursive: true });
process.exit(harness || sheet);
