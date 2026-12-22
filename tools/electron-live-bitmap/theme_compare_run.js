#!/usr/bin/env node
// One-command comparison of our themes with real UI libraries.
//   node tools/electron-live-bitmap/theme_compare_run.js --refs <dir> [--themes-root <dir>]
//     [--themes-ref <git ref>] [--out <dir>] [--only col,col] [--passes stills,motion,...] [--runs 3]
// --themes-ref captures our columns from a commit of the --themes-root repository
// (git archive, the worktree is only read) instead of from its working files.
// <dir> for --refs is filled by examples/06_io/ui/theme_gallery/compare/fetch_refs.shs.
"use strict";
const fs = require("fs");
const path = require("path");
const os = require("os");
const cp = require("child_process");
const crypto = require("crypto");

const repo = path.resolve(__dirname, "../..");
const desc = path.join(repo, "examples/06_io/ui/theme_gallery/compare");
const arg = (name, dflt) => { const i = process.argv.indexOf("--" + name); return i < 0 ? dflt : process.argv[i + 1]; };
const refs = path.resolve(arg("refs", process.env.THEME_REFS_DIR || path.join(os.tmpdir(), "theme-refs")));
const themesRepo = path.resolve(arg("themes-root", "C:/dev/wt/theme-css-20261222"));
const themesRef = arg("themes-ref", "");
const composeJs = path.resolve(arg("compose", path.join(themesRepo, "tools/theme-four-config/compose.js")));
let themesRoot = themesRepo;
const out = path.join(path.resolve(arg("out", "C:/dev/wt/theme-gallery-out")), "compare");
const electron = process.env.ELECTRON_BIN || path.join(repo, "tools/electron-shell/node_modules/electron/dist/electron.exe");
const only = arg("only", "");
const passes = arg("passes", "stills,contrast,states,keys,reduced,motion,motiondrop,frames,montage").split(",");
const runs = Number(arg("runs", "3"));
const posix = p => p.replace(/\\/g, "/");
const nm = path.join(refs, "node_modules");
if (!fs.existsSync(path.join(nm, "esbuild"))) throw new Error("no references at " + refs + "; run fetch_refs.shs first");
const work = path.join(refs, "work");
const pages = path.join(out, "pages");
for (const d of [work, pages]) fs.mkdirSync(d, { recursive: true });
const S = require(path.join(desc, "scene.js"));
if (themesRef) {
  themesRoot = path.join(work, "themes");
  fs.rmSync(themesRoot, { recursive: true, force: true });
  fs.mkdirSync(themesRoot, { recursive: true });
  const tar = path.join(work, "themes.tar");
  const a = cp.spawnSync("git", ["-C", themesRepo, "archive", "-o", tar, themesRef, "config/themes", "src/app/ui.electron/motion_runtime.js", "src/app/ui.electron/preload.js", "src/app/ui.render/html_widgets.spl", "src/app/ui.web/html.spl"], { encoding: "utf8" });
  if (a.status !== 0) throw new Error("git archive " + themesRef + ": " + a.stderr);
  const x = cp.spawnSync("tar", ["-xf", "themes.tar", "-C", "themes"], { cwd: work, encoding: "utf8" });
  if (x.status !== 0) throw new Error("tar: " + x.stderr);
}

// ---- wallpapers: the brief's calm ones (theme base.css --app-background-image) ----
const wallOf = theme => {
  const css = fs.readFileSync(path.join(themesRoot, `config/themes/${theme}/base.css`), "utf8");
  const m = css.match(/--app-background-image:\s*([^;]+);/);
  if (!m) throw new Error("no wallpaper in " + theme);
  return m[1];
};
const WALL = { light: wallOf("liquid_light"), dark: wallOf("liquid_dark") };
const STRIPES = "repeating-linear-gradient(115deg,#ff2d55 0 28px,#ffd60a 28px 56px,#30d158 56px 84px,#0a84ff 84px 112px,#111 112px 140px,#fff 140px 168px)";
const frame = (mode, body, extraHead, htmlAttrs) => `<!doctype html><html ${htmlAttrs}><head><meta charset="utf-8">${extraHead}
<style>html{margin:0;width:1440px;height:900px;overflow:hidden}body{margin:0;min-height:900px}
#wall{position:fixed;inset:0;z-index:-1;background:${WALL[mode]}}html.stripes #wall{background:${STRIPES}}</style></head>
<body><script>if(location.search==="?stripes")document.documentElement.classList.add("stripes")</script><div id="wall"></div>${body}</body></html>`;

// ---- ours ----
// compose.js is the theme work's committed composer. Its adapter CSS and fonts come
// from its own checkout; the package files and motion runtime come from --themes-ref.
// Loaded only when an "ours" column is built, so references run without it.
if ((!only || only.split(",").some(id => id.startsWith("ours"))) && !fs.existsSync(composeJs)) {
  console.error("cannot build the 'ours' columns: composer not found at " + composeJs + ". Pass --compose <file>, or leave them out explicitly with --only.");
  process.exit(2);
}
if ((!only || only.split(",").some(id => id.startsWith("ours"))) && !themesRef) {
  console.error("cannot build the 'ours' columns: pass --themes-ref <commit>, or leave them out explicitly with --only.");
  process.exit(2);
}
const ours = require(path.join(desc, "page_ours.js"));
const oursMeta = { themesRoot: posix(themesRepo), ref: themesRef || "working files", capturedAt: new Date().toISOString(), themes: {} };
const git = a => cp.spawnSync("git", ["-C", themesRepo, ...a], { encoding: "utf8" }).stdout.trim();
oursMeta.head = git(["rev-parse", "--short", themesRef || "HEAD"]);
oursMeta.dirtyFiles = themesRef ? 0 : git(["status", "--porcelain"]).split("\n").filter(Boolean).length;
// The composer and its adapter are read from the theme root's files, so for our
// columns that root must be a clean checkout of exactly the ref (a worktree of our own).
if (!only || only.split(",").some(id => id.startsWith("ours"))) {
  const head = git(["rev-parse", "HEAD"]), want = git(["rev-parse", themesRef + "^{commit}"]), changed = git(["status", "--porcelain", "--untracked-files=no"]);
  if (head !== want || changed) {
    console.error("cannot build the 'ours' columns: " + themesRepo + " must be a clean checkout of " + themesRef + " (git worktree add --detach <dir> " + themesRef + "); HEAD is " + head.slice(0, 13) + (changed ? ", with changed files" : ""));
    process.exit(2);
  }
}
oursMeta.cssRoute = "committed compose.js: bundled @font-face + html_css.spl adapter (composer checkout) + families/<fam>/shape.css + widgets/defaults.css + <theme>/base.css (ref); <theme>/widgets/ is not included";
if (fs.existsSync(composeJs)) {
  const at = a => cp.spawnSync("git", ["-C", path.dirname(composeJs), ...a], { encoding: "utf8" }).stdout.trim();
  oursMeta.composer = { path: posix(composeJs), head: at(["rev-parse", "--short", "HEAD"]), changedFiles: at(["status", "--porcelain", "--", composeJs, path.join(path.dirname(composeJs), "../../src/app/ui.web/html_css.spl")]) };
}
// The page follows the ref's renderer for what a keyboard can reach.
const refRoles = () => {
  const src = fs.readFileSync(path.join(themesRoot, "src/app/ui.render/html_widgets.spl"), "utf8");
  const items = src.includes("fn html_item_attrs");
  return { items, listPrefix: src.includes('val prefix = if idx == sel_idx'), controls: src.includes("fn html_control_attrs"), tabs: items || src.includes("fn html_tab_attrs") };
};
// The root attributes the product shell writes, read from the ref's html.spl.
function rootAttrs(theme) {
  const src = fs.readFileSync(path.join(themesRoot, "src/app/ui.web/html.spl"), "utf8");
  const m = src.match(/fn wm_root_data_attrs\(theme: text\) -> text:[\s\S]*?\n\s*"((?:[^"\\]|\\.)*)"/);
  if (!m) throw new Error("html.spl at the ref has no wm_root_data_attrs string");
  const out = m[1].replace(/\\"/g, '"').split("{theme}").join(theme);
  if (out.includes("{")) throw new Error("wm_root_data_attrs has a value the harness cannot fill: " + out);
  return out;
}
function buildOurs(fam, mode, page) {
  S.roles = refRoles();
  const theme = `${fam}_${mode}`;
  for (const rel of [`config/themes/families/${fam}/shape.css`, `config/themes/families/${fam}/widgets/defaults.css`, `config/themes/${theme}/base.css`]) {
    if (!fs.statSync(path.join(themesRoot, rel)).size) throw new Error("empty " + rel);
  }
  const css = require(composeJs).fullCss(theme, themesRoot, "");
  oursMeta.themes[theme] = { cssSha256: crypto.createHash("sha256").update(css).digest("hex").slice(0, 16), skippedThemeWidgetsDir: fs.existsSync(path.join(themesRoot, `config/themes/${theme}/widgets`)) };
  const runtime = fs.readFileSync(path.join(themesRoot, "src/app/ui.electron/motion_runtime.js"), "utf8");
  // The shared wallpaper replaces the theme's desktop painting so all columns sit on the same pixels.
  const head = `<style>${css}</style><style>body,#wm-desktop{background:transparent!important}#wm-desktop::before,#wm-desktop::after{display:none!important}${ours.layout}</style>`;
  const body = `<div id="wm-desktop">${ours[page]()}</div><script>${runtime.replace(/<\/script/g, "<\\/script")}</script><script>(${ours.wire.toString()})(${JSON.stringify(S)})</script>`;
  return frame(mode, body, head, rootAttrs(theme));
}

// ---- references ----
const esbuild = require(path.join(nm, "esbuild"));
function writeShadcn() {
  const dir = path.join(work, "shadcn");
  fs.mkdirSync(path.join(dir, "ui"), { recursive: true });
  for (const f of fs.readdirSync(path.join(refs, "registry")).filter(f => !f.startsWith("color-"))) {
    for (const file of JSON.parse(fs.readFileSync(path.join(refs, "registry", f), "utf8")).files) {
      fs.writeFileSync(path.join(dir, "ui", path.basename(file.path)), file.content);
    }
  }
  fs.writeFileSync(path.join(dir, "cn.ts"), 'import { clsx } from "clsx";\nimport { twMerge } from "tailwind-merge";\nexport const cn = (...a: any[]) => twMerge(clsx(a));\n');
  return dir;
}
const shadcnDir = writeShadcn();
const shadcnPlugin = { name: "shadcn", setup(b) {
  b.onResolve({ filter: /^cn$|^@\/lib\/utils$/ }, () => ({ path: path.join(shadcnDir, "cn.ts") }));
  b.onResolve({ filter: /^(@ui\/|@\/registry\/new-york-v4\/(ui|hooks)\/)/ }, a => ({ path: path.join(shadcnDir, "ui", a.path.split("/").pop() + (a.path.includes("/hooks/") ? ".ts" : ".tsx")) }));
} };
async function bundle(name, entry, defines, alias) {
  const outfile = path.join(pages, name + ".js");
  await esbuild.build({
    entryPoints: [entry], bundle: true, outfile, format: "iife", minify: true, logLevel: "error", nodePaths: [nm], jsx: "automatic",
    loader: { ".js": "jsx" }, define: { "process.env.NODE_ENV": '"production"', ...defines }, alias, plugins: [shadcnPlugin],
  });
  return path.basename(outfile);
}

function tailwind() {
  const neutral = JSON.parse(fs.readFileSync(path.join(refs, "registry/color-neutral.json"), "utf8"));
  const vars = neutral.cssVarsV4 || neutral.cssVars;
  const block = o => Object.entries(o).map(([k, v]) => `--${k}:${v};`).join("");
  const names = Object.keys(vars.light).filter(k => k !== "radius");
  const input = `@import "tailwindcss" source(none);
@import "tw-animate-css";
@import "shadcn/tailwind.css";
@source "${posix(shadcnDir)}/ui";
@source "${posix(desc)}/kit_shadcn.jsx";
@custom-variant dark (&:is(.dark *));
:root{--radius:0.625rem;${block(vars.light)}}
.dark{${block(vars.dark)}}
@theme inline{${names.map(k => `--color-${k}:var(--${k});`).join("")}--radius-sm:calc(var(--radius) - 4px);--radius-md:calc(var(--radius) - 2px);--radius-lg:var(--radius);--radius-xl:calc(var(--radius) + 4px);}
@layer base{*{@apply border-border outline-ring/50}body{@apply text-foreground}}
`;
  const src = path.join(refs, "tw-input.css");
  fs.writeFileSync(src, input);
  const r = cp.spawnSync(process.execPath, [path.join(nm, "@tailwindcss/cli/dist/index.mjs"), "-i", src, "-o", path.join(pages, "shadcn.css"), "--minify"], { cwd: refs, encoding: "utf8" });
  if (r.status !== 0) throw new Error("tailwind: " + r.stderr);
}

// ---- palettes on shadcn: only the CSS variables change ----
// The role mapping is OURS. It follows each project's own guidance:
//  Catppuccin docs/style-guide.md: window = Base, secondary pane = Mantle,
//    surface elements = Surface0/1, body text = Text, labels = Subtext, on accent = Base.
//  Nord colors-and-palettes: bright ambiance = Snow Storm background (nord6) with
//    Polar Night text (nord0); dark = nord0 with Snow Storm text; nord8/nord10 accents.
//  Tokyo Night (folke) palette files: bg/fg for the window, bg_sidebar for the side
//    pane, bg_float for popups, fg_dark for secondary text.
function paletteVars(name, mode) {
  let p;
  if (name === "catppuccin") {
    const c = require(path.join(nm, "@catppuccin/palette")).flavors[mode === "dark" ? "mocha" : "latte"].colors;
    p = { bg: c.base.hex, fg: c.text.hex, side: c.mantle.hex, pop: c.base.hex, pri: c.blue.hex, prifg: c.base.hex, sec: c.surface0.hex, mutedfg: c.subtext1.hex, red: c.red.hex, border: c.surface1.hex, ring: c.lavender.hex };
  } else if (name === "nord") {
    p = mode === "dark"
      ? { bg: "#2e3440", fg: "#d8dee9", side: "#3b4252", pop: "#3b4252", pri: "#88c0d0", prifg: "#2e3440", sec: "#434c5e", mutedfg: "#d8dee9", red: "#bf616a", border: "#4c566a", ring: "#81a1c1" }
      : { bg: "#eceff4", fg: "#2e3440", side: "#e5e9f0", pop: "#eceff4", pri: "#5e81ac", prifg: "#eceff4", sec: "#e5e9f0", sideAccent: "#d8dee9", mutedfg: "#4c566a", red: "#bf616a", border: "#d8dee9", ring: "#81a1c1" };
  } else {
    const lua = fs.readFileSync(path.join(refs, `palettes/tokyonight_${mode === "dark" ? "night" : "day"}.lua`), "utf8");
    const c = k => { const m = lua.match(new RegExp(`^  ${k} = "(#[0-9a-f]{6})"`, "m")); if (!m) throw new Error("tokyonight lacks " + k); return m[1]; };
    p = { bg: c("bg"), fg: c("fg"), side: c("bg_sidebar"), pop: c("bg_float"), pri: c("blue"), prifg: c("bg"), sec: c("bg_highlight"), mutedfg: c("fg_dark"), red: c("red"), border: c("fg_gutter"), ring: c("blue") };
  }
  const v = { background: p.bg, foreground: p.fg, card: p.bg, "card-foreground": p.fg, popover: p.pop, "popover-foreground": p.fg, primary: p.pri, "primary-foreground": p.prifg,
    sidebar: p.side, "sidebar-foreground": p.fg, "sidebar-accent": p.sideAccent || p.sec, "sidebar-accent-foreground": p.fg, "sidebar-border": p.border, "sidebar-ring": p.ring,
    secondary: p.sec, "secondary-foreground": p.fg, muted: p.sec, "muted-foreground": p.mutedfg, accent: p.sec, "accent-foreground": p.fg, destructive: p.red, border: p.border, input: p.border, ring: p.ring };
  return `<style>:root,.dark{${Object.entries(v).map(([k, x]) => `--${k}:${x};`).join("")}}[data-h=sidebar]{background:${p.side}!important}</style>`;
}

const COLUMNS = [
  { id: "ours-liquid", label: "ours: liquid", ours: "liquid" },
  { id: "ours-glass", label: "ours: glass", ours: "glass" },
  { id: "fluent", label: "Fluent UI web components", wc: "fluent" },
  { id: "material", label: "Material Web (M3)", wc: "material" },
  { id: "radix", label: "Radix Themes", react: "kit_radix.jsx", css: "@radix-ui/themes/styles.css" },
  { id: "shadcn", label: "shadcn/ui neutral", react: "kit_shadcn.jsx", shadcn: true },
  { id: "catppuccin", label: "Catppuccin palette, own mapping (on shadcn/ui)", react: "kit_shadcn.jsx", shadcn: true, palette: "catppuccin" },
  { id: "nord", label: "Nord palette, own mapping (on shadcn/ui)", react: "kit_shadcn.jsx", shadcn: true, palette: "nord" },
  { id: "tokyonight", label: "Tokyo Night palette, own mapping (on shadcn/ui)", react: "kit_shadcn.jsx", shadcn: true, palette: "tokyonight" },
  { id: "glasscn", label: "glasscn-ui (glass)", react: "kit_glasscn.jsx", css: "glasscn-ui/dist/style.css" },
  { id: "liquidglass", label: "liquid-glass-react + shadcn/ui", react: "kit_liquid.jsx", shadcn: true },
].filter(c => !only || only.split(",").includes(c.id));
// A column is never dropped in silence: a name that matches nothing is an error.
const unknown = only.split(",").filter(id => id && !COLUMNS.some(c => c.id === id));
if (unknown.length) throw new Error("unknown --only column: " + unknown.join(", "));

const FONTS = {
  "ours-liquid": "@font-face for Nunito and Noto Sans Mono from the committed composer (bundled files; bridge.js at the ref names the same two)",
  "ours-glass": "@font-face for Nunito and Noto Sans Mono from the committed composer (bundled files; bridge.js at the ref names the same two)",
  fluent: "none injected; Segoe UI from the host",
  material: "INJECTED by the harness: @fontsource/roboto 400/500/700 (Material Web ships no font)",
  radix: "none injected; host system stack",
  shadcn: "none injected; host system stack (the harness sets font-family on body)",
  catppuccin: "none injected; as shadcn", nord: "none injected; as shadcn", tokyonight: "none injected; as shadcn",
  glasscn: "none injected; host system stack (the harness sets font-family on body)",
  liquidglass: "none injected; as shadcn",
};
// What the harness adds to a column beyond the library (or product) itself.
const ADDS = {
  ours: "markup written by the harness as html_widgets.spl emits it; radio options placed in a row as in the other columns; a wrapping label around text fields (the product emits none); window size and position, sidebar width, gaps and the two-column sheet grid; menu, dialog and toast inserted on click with harness positions (the product renders them from the server), then the product's 'simple-render' event; switch, checkbox, radio, tab and list states updated on click (the product re-renders); the theme's desktop painting hidden so the shared wallpaper shows. Root attributes, preload.js and motion_runtime.js are the product's own",
  fluent: "window and sidebar surface, table styling and layout CSS from Fluent tokens (the library has no window or table component); text fields stretched to the column; side navigation is left-aligned subtle buttons with the selected background token (no navigation component); dialog opened from a click handler",
  material: "window and sidebar surface and table styling from M3 tokens; a selected-state background on one md-list-item (the library has none); Roboto font; dark tokens generated from the baseline seed; menu and dialog opened from click handlers; no toast (the library has none)",
  radix: "window and sidebar surface from Radix tokens (no window component used); side navigation is left-aligned ghost and soft buttons (no sidebar component); ghost button margin set to 0; no toast (the library has none)",
  shadcn: "body font-family set to the system stack; side navigation is its Sidebar component; toast held open",
  palette: "as shadcn/ui, plus our own colour-role mapping and a sidebar background from the palette",
  glasscn: "body font-family and text colour set; side navigation is left-aligned ghost and subtle buttons (no sidebar component); toast held open",
  liquidglass: "as shadcn/ui (sidebar fill transparent) inside one LiquidGlass surface for the window; font size, weight, line height, alignment and text colour reset inside it (the library's default text shadow is left on)",
};
const failures = [];
async function buildColumn(c) {
  const files = [];
  for (const mode of ["light", "dark"]) {
    for (const page of ["app", "sheet"]) {
      let html;
      const name = `${c.id}_${mode}_${page}`;
      if (c.ours) html = buildOurs(c.ours, mode, page);
      else {
        const defines = { MODE: `"${mode}"`, PAGE: `"${page}"`, LIB: `"${c.wc || ""}"` };
        const js = await bundle(name, path.join(desc, c.wc ? "page_wc.js" : "page_react.jsx"), defines, c.wc ? {} : { kit: path.join(desc, c.react), react: path.join(nm, "react"), "react-dom": path.join(nm, "react-dom") });
        let head = "";
        if (c.css) head += `<link rel="stylesheet" href="${posix(path.relative(pages, path.join(nm, c.css)))}">`;
        if (c.shadcn) head += `<link rel="stylesheet" href="shadcn.css"><style>body{font-family:ui-sans-serif,system-ui,sans-serif}</style>`;
        if (c.wc === "material") head += [400, 500, 700].map(w => `<link rel="stylesheet" href="${posix(path.relative(pages, path.join(nm, "@fontsource/roboto", w + ".css")))}">`).join("");
        if (c.palette) head += paletteVars(c.palette, mode);
        if (c.id === "glasscn") head += `<style>body{font-family:ui-sans-serif,system-ui,sans-serif;color:var(--foreground)}</style>`;
        html = frame(mode, `<div id="root"></div><script src="${js}"></script>`, head, mode === "dark" ? 'class="dark"' : 'class="light"');
      }
      fs.writeFileSync(path.join(pages, name + ".html"), html);
    }
    files.push(mode);
  }
}

function licences() {
  const list = ["@fluentui/web-components", "@fluentui/tokens", "@material/web", "@material/material-color-utilities", "@radix-ui/themes", "radix-ui", "shadcn", "tailwindcss", "tw-animate-css", "react", "sonner", "lucide-react", "glasscn-ui", "liquid-glass-react", "@catppuccin/palette", "nord", "@fontsource/roboto"];
  const rows = list.map(name => {
    const dir = path.join(nm, name);
    const p = JSON.parse(fs.readFileSync(path.join(dir, "package.json"), "utf8"));
    const file = fs.readdirSync(dir).find(f => /^licen[cs]e/i.test(f));
    const first = file ? fs.readFileSync(path.join(dir, file), "utf8").split("\n").map(s => s.trim()).filter(Boolean).slice(0, 2).join(" / ") : "no licence file in the package; package.json field only";
    return { name, version: p.version, licence: p.license, licenceFile: file || null, firstLines: first };
  });
  const tn = path.join(refs, "palettes/tokyonight.LICENSE");
  rows.push({ name: "folke/tokyonight.nvim (palette)", version: "590951094a8f", licence: "Apache-2.0", licenceFile: "LICENSE", firstLines: fs.readFileSync(tn, "utf8").trim().split("\n")[0].trim() });
  return rows;
}

// Host load before each pass: dropped frames and frame times depend on it.
const hostLoad = () => {
  const total = () => os.cpus().reduce((a, c) => ({ idle: a.idle + c.times.idle, all: a.all + Object.values(c.times).reduce((x, y) => x + y, 0) }), { idle: 0, all: 0 });
  const a = total();
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 3000);
  const b = total();
  const list = cp.spawnSync("tasklist", ["/fo", "csv", "/nh"], { encoding: "utf8" }).stdout || "";
  const heavy = {};
  for (const line of list.split("\n")) {
    const n = (line.split('","')[0] || "").replace('"', "").toLowerCase();
    if (/^(simple|simple_build_runner|cargo|rustc|clang|clang-cl|cl|lld-link|ninja|node|electron|qemu-system-x86_64)(\.exe)?$/.test(n)) heavy[n] = (heavy[n] || 0) + 1;
  }
  return { at: new Date().toISOString(), cpuBusyPct: Math.round(100 * (1 - (b.idle - a.idle) / (b.all - a.all))), freeGB: Math.round(os.freemem() / 1e9), processes: heavy };
};
// Whether the console display is on, and how long nobody has touched the PC.
const display = () => {
  const [state, idle] = (cp.spawnSync("pwsh", ["-NoProfile", "-File", path.join(__dirname, "display_state.ps1")], { encoding: "utf8" }).stdout || "unknown -1").trim().split(" ");
  return { display: state, idleSeconds: Number(idle) };
};
const loads = [];
// A second part of the same run keeps the load records of the first.
try { loads.push(...(JSON.parse(fs.readFileSync(path.join(out, "meta.json"), "utf8")).loads || [])); } catch {}
function recordLoad(pass) {
  const load = { pass, ...display(), ...hostLoad() };
  loads.push(load);
  console.log("load", JSON.stringify(load));
  const file = path.join(out, "meta.json");
  fs.writeFileSync(file, JSON.stringify({ ...JSON.parse(fs.readFileSync(file, "utf8")), loads }, null, 1));
}
function electronRun(env, flags) {
  return cp.spawnSync(electron, [...flags, path.join(__dirname, "theme_compare_capture.js")], { env: { ...process.env, ...env }, stdio: "inherit", timeout: 3600000 }).status;
}

(async () => {
  if (COLUMNS.some(c => c.shadcn)) tailwind();
  const built = [];
  for (const c of COLUMNS) {
    try { await buildColumn(c); built.push(c); } catch (e) { failures.push({ column: c.id, step: "build", error: String(e.message || e).slice(0, 600) }); console.error(c.id, e.message || e); }
  }
  if (failures.length) {
    console.error("not running: " + failures.length + " column(s) failed to build: " + failures.map(f => f.column + " (" + f.error.split("\n")[0] + ")").join("; "));
    process.exit(2);
  }
  const cfgFile = path.join(out, "config.json");
  // With --only, columns captured earlier stay in the montage and the sheet.
  const earlier = only && fs.existsSync(cfgFile) ? JSON.parse(fs.readFileSync(cfgFile, "utf8")).columns : [];
  const now = built.map(c => ({ id: c.id, label: c.label }));
  const all = [...now.filter(c => !earlier.some(e => e.id === c.id)), ...earlier.map(e => now.find(c => c.id === e.id) || e)];
  const oursBuilt = now.some(c => c.id.startsWith("ours"));
  // The app's own preload script, from the ref, for our columns only.
  const adds = now.map(c => ({ column: c.label, added: ADDS[c.ours ? "ours" : c.palette ? "palette" : c.id] }));
  const cfg = { out: posix(out), pages: posix(pages), columns: now, preload: oursBuilt ? posix(path.join(themesRoot, "src/app/ui.electron/preload.js")) : "" };
  if (oursBuilt) oursMeta.appScripts = "preload.js and motion_runtime.js from " + themesRef + (git(["rev-list", "--parents", "-n", "1", "HEAD"]).split(" ").length > 2 ? " (local merge of " + git(["rev-list", "--parents", "-n", "1", "HEAD"]).split(" ").slice(1).map(p => p.slice(0, 13)).join(" and ") + ")" : "") + "; keyboard markup as the ref's renderer writes it: " + Object.entries(refRoles()).map(([k, v]) => k + (v ? " yes" : " no")).join(", ");
  fs.writeFileSync(cfgFile, JSON.stringify(cfg, null, 1));
  const version = fs.readFileSync(path.join(path.dirname(electron), "version"), "utf8").trim();
  fs.writeFileSync(path.join(out, "meta.json"), JSON.stringify({ electron: version, electronBin: posix(electron), ours: oursMeta, adds, licences: licences(), buildFailures: failures, loads, host: { cpus: os.cpus().length }, fontInjection: FONTS, wallpaper: { light: "liquid_light --app-background-image", dark: "liquid_dark --app-background-image" } }, null, 1));
  console.log("built " + built.length + " columns, electron " + version);
  const base = { THEME_COMPARE_CFG: cfgFile };
  // The load-sensitive passes (frames, then motion) come first, so other heavy
  // work only has to be kept away from the start of the run.
  const targets = arg("targets", "");
  if (targets) base.THEME_COMPARE_TARGETS = targets;
  const onePass = pass => { recordLoad(pass); console.log(pass, "exit", electronRun({ ...base, THEME_COMPARE_PASS: pass }, [])); };
  const redo = arg("redo", "");
  if (passes.includes("frames")) {
    // Three runs per setting, column order rotated, throttled (vsync) and unthrottled.
    for (let r = 0; r < runs; r++) {
      for (const [tag, flags] of [["vsync", []], ["unthrottled", ["--disable-frame-rate-limit", "--disable-gpu-vsync"]]]) {
        // --redo vsync-0,unthrottled-2 measures those rounds again and replaces their values.
        if (redo && !redo.split(",").includes(`${tag}-${r}`)) continue;
        recordLoad(`frames ${tag} ${r}${redo ? " (repeat, replaces the first)" : ""}`);
        console.log("frames", tag, r, "exit", electronRun({ ...base, THEME_COMPARE_PASS: "frames", THEME_COMPARE_RUN: `${tag}-${r}`, THEME_COMPARE_ROTATE: String(Math.round(r * cfg.columns.length / runs)) }, flags));
      }
    }
  }
  if (passes.includes("motiondrop")) onePass("motiondrop");
  // Load and display state once more, after the last load-sensitive pass.
  if (passes.includes("frames") || passes.includes("motiondrop")) recordLoad("end of timing");
  console.log("load-sensitive passes ended", new Date().toTimeString().slice(0, 8));
  if (passes.includes("motion")) onePass("motion");
  for (const pass of passes.filter(p => !["frames", "motion", "motiondrop", "montage"].includes(p))) onePass(pass);
  fs.writeFileSync(cfgFile, JSON.stringify({ ...cfg, columns: all }, null, 1));
  if (passes.includes("montage")) console.log("montage exit", electronRun({ ...base, THEME_COMPARE_PASS: "montage" }, []));
  require("./theme_compare_sheet.js").write(out);
})().catch(e => { console.error(e); process.exit(1); });
