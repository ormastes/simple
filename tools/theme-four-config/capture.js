#!/usr/bin/env node
"use strict";
// Captures of the four theme configs in Electron. Run from the repository root.
//   node tools/theme-four-config/capture.js gallery --pages <dir of Simple-emitted pages> [--tag t] [--scales 1,2]
//   node tools/theme-four-config/capture.js scene [--css <dir with <theme>.css from Simple>] [--bridge] [--attrs k=v,..] [--clips name:x,y,w,h;..]
//   node tools/theme-four-config/capture.js motion [--css <dir>] [--attrs data-wm-motion=reduced] [--only a,b]
// Common: --themes a,b  --tag name  --scales 1,2.  Env: ELECTRON_BIN.  Output: build/theme_four_config/shots/<tag>/.
// The scene is hand-written markup with the element structure src/app/ui.web/wm.js builds (or, with --bridge, the
// structure of src/app/ui.electron/bridge.js); the gallery pages are captured as Simple emitted them.

const fs = require("fs");
const path = require("path");
const { spawnSync, execSync } = require("child_process");

const repo = path.resolve(__dirname, "../..");
const work = path.join(repo, "build/theme_four_config");
const tmp = path.join(work, "tmp");
const args = process.argv.slice(2);
const mode = args[0];
const opt = (n, d) => { const i = args.indexOf(n); return i >= 0 ? args[i + 1] : d; };
const flag = n => args.includes(n);
const themes = opt("--themes", "liquid_dark,liquid_light,glass_dark,glass_light").split(",");
const scales = opt("--scales", "1").split(",").map(Number);
const tag = opt("--tag", mode);
const outDir = path.join(work, "shots", tag);
const cssDir = opt("--css", "");
const attrs = opt("--attrs", "");
const electron = process.env.ELECTRON_BIN || path.join(repo, "tools/electron-shell/node_modules/electron/dist/electron.exe");
fs.mkdirSync(tmp, { recursive: true });

// The bundled UI fonts, taken from the repository objects (the checkout may be sparse).
function fontFace() {
  const dir = path.join(work, "fonts");
  const get = (name, blob) => { const f = path.join(dir, name); if (!fs.existsSync(f)) { fs.mkdirSync(dir, { recursive: true }); fs.writeFileSync(f, execSync(`git show "HEAD:${blob}"`, { cwd: repo, maxBuffer: 1 << 26 })); } return f.replace(/\\/g, "/"); };
  const nunito = get("Nunito.ttf", "assets/fonts/google-fonts/ofl/nunito/Nunito[wght].ttf");
  const mono = get("NotoSansMono.ttf", "assets/fonts/google-fonts/ofl/notosansmono/NotoSansMono[wdth,wght].ttf");
  return `@font-face { font-family: "Nunito"; src: url("file:///${nunito}"); font-weight: 200 1000; }\n@font-face { font-family: "Noto Sans Mono"; src: url("file:///${mono}"); font-weight: 100 900; }\n`;
}
// Adapter of html_css.spl plus the package files in loader order: only used when no Simple-emitted CSS is given.
function composedCss(theme) {
  const spl = fs.readFileSync(path.join(repo, "src/app/ui.web/html_css.spl"), "utf8");
  const adapter = [...spl.matchAll(/^ {4}parts\.push\("((?:[^"\\]|\\.)*)"\)\r?$/gm)].map(m => JSON.parse('"' + m[1].replace(/\\'/g, "'") + '"')).join("");
  const family = theme.startsWith("liquid") ? "liquid" : "glass";
  const read = p => fs.readFileSync(path.join(repo, p), "utf8");
  return adapter + "\n" + [read(`config/themes/families/${family}/shape.css`), read(`config/themes/families/${family}/widgets/defaults.css`), read(`config/themes/${theme}/base.css`)].join("\n");
}
const themeCss = theme => (cssDir ? fs.readFileSync(path.join(cssDir, theme + ".css"), "utf8") : composedCss(theme));
const setAttrs = extra => (extra || []).concat(attrs ? attrs.split(",").map(a => a.split("=")) : []).map(([k, v]) => `document.documentElement.setAttribute(${JSON.stringify(k)}, ${JSON.stringify(v)});`).join("");

// ---- scene ----
const li = (items, sel) => items.map((n, i) => `<li class="list-item${i === sel ? " selected" : ""}" data-index="${i}">${n}</li>`).join("");
const vbox = (id, style, inner) => `<div class="layout-vbox" id="${id}" style="display:flex;flex-direction:column;${style}">${inner}</div>`;
const hbox = (id, style, inner) => `<div class="layout-hbox" id="${id}" style="display:flex;flex-direction:row;${style}">${inner}</div>`;
const roundIcon = (cls, name) => `<span class="${cls} wm-round-icon" data-icon-source="${name}" data-icon-mask="circle" data-icon-kind="glyph" data-icon-normalized="glyph-to-round"><span class="wm-icon-glyph">${name[0].toUpperCase()}</span></span>`;
function wmWindow(id, title, ctx, focused, pos, body) {
  const box = `class="wm-window${focused ? " focused" : ""}" id="${id}" data-surface-id="${id}" style="left:${pos[0]}px;top:${pos[1]}px;width:${pos[2]}px;height:${pos[3]}px;z-index:${pos[4]}"`;
  if (flag("--bridge")) return `<div ${box}><div class="wm-titlebar"><div class="wm-traffic-lights"><button data-action="close"></button><button data-action="minimize"></button><button data-action="maximize"></button></div><div class="wm-title">${title}</div></div><div class="wm-body">${body}</div></div>`;
  const b = (a, t, aria) => `<button data-action="${a}" data-traffic-button="${a}" class="wm-btn-${a}" aria-label="${aria}">${t}</button>`;
  return `<div ${box}><div class="wm-titlebar"><div class="wm-traffic-lights">${b("close", "x", "Close window")}${b("minimize", "-", "Minimize window")}${b("maximize", "+", "Maximize window")}</div>${roundIcon("wm-titlebar-icon wm-title-icon", title)}<div class="wm-title wm-title-text" data-titlebar-slot="title">${title}</div><input class="wm-title-input wm-command-bar" type="text" value="${ctx}" placeholder="${ctx}" aria-label="Window command"><div class="wm-title-context">${ctx}</div></div><div class="wm-body" data-surface-id="${id}" data-theme-css="1">${body}</div></div>`;
}
const taskItem = (label, cls) => `<div class="wm-taskbar-item ${cls}" role="button" tabindex="0">${roundIcon("wm-taskbar-icon", label)}<span class="wm-taskbar-label">${label}</span></div>`;
// --long: stress strings in window title, document name, view switch, menu, button, table cell and toast (gate G5 of the score sheet).
const LONG = flag("--long");
const L = (short, long) => (LONG ? long : short);
function sceneBody(theme) {
  const tr = (cells, sel) => `<tr${sel ? ' class="selected"' : ""}>${cells.map(c => `<td>${c}</td>`).join("")}</tr>`;
  // A window body is a grid: the sidebar's heading shares the row of the command bar, so the list and the panel start on one line.
  const files = `<div class="scene-grid" id="files_root" style="grid-template-columns:150px 1fr">` + (
    `<div class="widget-sidebar scene-side" id="files_side"><div class="widget-text scene-cap scene-head">Places</div><div class="scene-rest"><ul class="widget-list" id="files_places">${li(["Recents", "Documents", "Projects", "Downloads", "Captures"], 2)}</ul><div class="widget-text scene-cap">Tags</div><div class="layout-hbox" style="display:flex;gap:6px;flex-wrap:wrap;padding:0 8px"><span class="widget-status-chip info">theme</span><span class="widget-status-chip success">done</span></div></div></div>` +
    `<div class="scene-main" id="files_main">` + (
      `<div class="widget-command-bar" id="files_bar"><div class="widget-search-bar" id="scene_search" style="flex:1"><span class="search-icon">\u{1F50D}</span><input class="search-input" type="text" placeholder="Search Projects" value=""></div><button type="button" class="widget-button">New</button></div>` +
      hbox("files_split", "flex:1;gap:6px;min-height:0", `<div class="widget-panel" id="files_panel" style="flex:1;min-width:0"><div class="panel-content" style="padding:8px"><table class="widget-table" id="files_table"><thead><tr><th>Name</th><th>Kind</th></tr></thead><tbody>${tr([L("theme_pro_four_config.md", "theme_pro_four_config_with_all_measurements_and_review_notes_of_december.md"), "Brief"])}${tr(["release_notes.md", "Markdown"], true)}${tr(["liquid_dark", "Theme"])}${tr(["glass_light", "Theme"])}${tr(["motion_runtime.js", "Script"])}${tr(["wallpaper.png", "Image"])}</tbody></table></div></div><div class="layout-vbox" id="files_preview" style="display:flex;flex-direction:column;width:190px;min-width:190px;gap:8px;padding:4px 0px 4px 6px"><div class="scene-art" id="files_art"></div><div class="widget-text scene-cap" style="padding:0">wallpaper.png</div><div class="layout-hbox" style="display:flex;gap:6px"><span class="widget-status-chip info">Image</span><span class="widget-status-chip">2.1 MB</span></div></div>`) +
      `<div class="widget-statusbar" id="files_status"><span class="status-left">6 items, 1 selected</span><span class="status-right">2.4 GB free</span></div>`) + "</div>") + "</div>";
  const editor = `<div class="scene-grid" id="editor_root" style="grid-template-columns:168px 1fr">` + (
    `<div class="widget-sidebar scene-side" id="editor_side"><div class="widget-text scene-cap scene-head">Outline</div><div class="scene-rest"><ul class="widget-list" id="editor_outline">${li(["Summary", "Material", "Motion", "Contrast", "Open points"], 1)}</ul></div></div>` +
    `<div class="scene-main" id="editor_main">` + (
      `<div class="widget-command-bar" id="editor_bar"><div class="widget-segmented-control" id="scene_seg"><div class="segment-item segment-active">${L("Preview", "Preview of the rendered document")}</div><div class="segment-item">${L("Source", "Source with line numbers")}</div><div class="segment-item">Log</div></div><span style="flex:1"></span><div class="widget-switch switch-on" id="scene_sw"><span class="switch-label">Notify</span><div class="switch-track"><div class="switch-thumb"></div></div></div><button type="button" class="widget-button" id="scene_cancel">Share</button><button type="button" class="widget-button primary" id="scene_apply">${L("Publish", "Publish to all reviewers of the release")}</button></div>` +
      `<div class="widget-panel" id="editor_panel" style="min-height:0"><div class="panel-content scene-scroll"><h2 class="widget-heading">Release notes</h2><div class="widget-text">Liquid is a thick, clear drop: colour from the desktop comes through the shell, and the reading surface sits inside it.</div><div class="widget-text dim">Body text sits on a well, labels and controls sit on the shell.</div><input type="text" class="widget-textfield" id="scene_field" value="Four configs, one material system" placeholder="Title"><div class="layout-hbox" style="display:flex;gap:18px;align-items:center"><div class="widget-checkbox checked" id="scene_cb"><div class="check-box">\u2713</div><span>Include captures</span></div><div class="widget-checkbox" id="scene_cb2"><div class="check-box"></div><span>Draft</span></div><div class="widget-radio checked"><div class="radio-mark"><div class="radio-dot"></div></div><span>Stable</span></div></div><div class="widget-progress" id="scene_prog"><div class="progress-track"><div class="progress-bar" style="width: 64%"></div></div><span class="progress-label">64%</span></div><table class="widget-table" id="editor_table"><thead><tr><th>Config</th><th>Shell</th><th>Radius</th><th>Motion</th></tr></thead><tbody>${tr(["liquid_dark", L("ink drop", "ink drop, a thick clear body that lets the colour of the desktop through"), "26 px", "springs"])}${tr(["liquid_light", "pearl drop", "26 px", "springs"], true)}${tr(["glass_dark", "graphite pane", "12 px", "rigid"])}${tr(["glass_light", "porcelain pane", "12 px", "rigid"])}</tbody></table></div></div>` +
      `<div class="widget-statusbar" id="editor_status"><span class="status-left">Markdown, 248 words</span><span class="status-right">Saved 09:41</span></div>`) + "</div>") + "</div>";
  const inspector = vbox("insp_root", "gap:6px;height:100%;min-height:0",
    // The same view switch as in the Editor: one kind of control for one job on a desktop.
    `<div class="widget-command-bar" id="insp_bar"><div class="widget-segmented-control" id="insp_tabs"><div class="segment-item segment-active">Tokens</div><div class="segment-item">Contrast</div><div class="segment-item">Motion</div></div></div>` +
    `<div class="widget-panel" id="insp_panel" style="flex:1;min-height:0"><div class="panel-content" style="padding:8px"><table class="widget-table"><thead><tr><th>Token</th><th>Value</th></tr></thead><tbody>${tr(["radius-xl", theme.startsWith("liquid") ? "26px" : "16px"])}${tr(["blur-surface", theme.startsWith("liquid") ? "28px" : "44px"], true)}${tr(["motion-normal", theme.startsWith("liquid") ? "220ms" : "160ms"])}${tr(["theme", theme])}</tbody></table><div class="layout-hbox" style="display:flex;gap:6px;padding:4px 6px"><span class="widget-status-chip success">Valid</span><span class="widget-status-chip warning">Stale snapshot</span><span class="widget-status-chip error">1 failing</span></div></div></div>`);
  const menu = (l, p) => `<button type="button" class="wm-top-menu-item${p ? " primary" : ""}" role="menuitem">${l}</button>`;
  return `<div id="wm-desktop">
<header class="wm-top-menu-bar" role="menubar"><nav class="wm-top-menu-left">${menu("Simple", true)}${menu("Editor")}${menu("Widgets")}</nav><nav class="wm-top-menu-right">${menu("Wi-Fi")}${menu("Battery 96%")}${menu("Notifications")}${menu("09:41")}</nav></header>
${wmWindow("win_files", "Files", "Projects", false, [70, 84, 640, 470, 21], files)}
${wmWindow("win_inspector", "Inspector", theme, false, [930, 110, 440, 360, 22], inspector)}
${wmWindow("win_editor", L("Editor", "Editor for release notes and other long documents of the project"), L("release_notes.md", "release_notes_of_the_four_config_theme_work_2026_12_23_final.md"), true, theme.startsWith("liquid") ? [420, 190, 720, 616, 23] : [420, 214, 720, 566, 23], editor)}
<div class="widget-toast success" id="scene_toast" style="position:absolute;right:16px;bottom:104px;z-index:40">${L("Snapshot regenerated for 4 themes", "Snapshot regenerated for 4 themes and 2 families, 10 rows differ from the committed ones")}</div>
<div class="widget-context-menu" id="scene_menu" style="position:absolute;left:150px;top:600px;z-index:41"><div class="context-item">Open</div><div class="context-item selected">Rename</div><div class="context-separator"></div><div class="context-item">${L("Move to archive", "Move to the archive of the project and tell every reviewer")}</div></div>
<div id="wm-taskbar"><div class="wm-taskbar-section pinned">${taskItem("Files", "pinned running")}${taskItem("Terminal", "pinned")}${taskItem("Browser", "pinned")}</div><div class="wm-taskbar-section running">${taskItem("Editor", "running active")}${taskItem("Inspector", "running")}</div></div>
</div>`;
}
// Application content of the scene, not theme: a caption style and one vivid image that sits behind the Editor's shell.
const SCENE_CSS = `
html, body { width: 1440px; height: 900px; overflow: hidden; margin: 0; }
#wm-desktop { width: 1440px; height: 900px; min-height: 900px; }
.scene-cap { font-size: 12px !important; line-height: 18px !important; font-weight: 700; padding: 16px 10px 6px 10px !important; }
.scene-grid { display: grid; grid-template-rows: auto minmax(0px, 1fr) auto; column-gap: 6px; row-gap: 6px; height: 100%; min-height: 0px; }
.scene-side, .scene-main { display: contents; }
.scene-head { grid-column: 1; grid-row: 1; align-self: center; padding-top: 0px !important; padding-bottom: 0px !important; }
.scene-rest { grid-column: 1; grid-row: 2 / span 2; min-height: 0px; }
.scene-main > * { grid-column: 2; min-width: 0px; }
.scene-main > .widget-command-bar { grid-row: 1; } .scene-main > .widget-statusbar { grid-row: 3; }
.scene-main > :not(.widget-command-bar):not(.widget-statusbar) { grid-row: 2; min-height: 0px; }
#editor_panel { display: flex; flex-direction: column; overflow: hidden; }
.scene-scroll { flex: 1 1 0px; min-height: 0px; overflow-y: auto; }
.scene-art { height: 190px; border-radius: 14px; background: linear-gradient(120deg, #ff5a36 0%, #ffd23f 34%, #2ec4b6 68%, #7a5cff 100%); }
#wm-desktop .widget-sidebar .widget-list { padding: 2px; }
`;
function bridgeStyle() {
  const js = fs.readFileSync(path.join(repo, "src/app/ui.electron/bridge.js"), "utf8");
  const m = /style\.textContent = '((?:[^'\\]|\\.)*)';/.exec(js);
  return m ? `<style id="simple-electron-wm-style">${m[1]}</style>` : "";
}
function sceneFile(theme) {
  const extra = opt("--extra-css", "");
  const html = `<!DOCTYPE html><html><head><meta charset="utf-8"><style>${fontFace()}</style><style>${themeCss(theme)}</style><style id="harness">${SCENE_CSS}${extra ? fs.readFileSync(extra, "utf8") : ""}</style>${flag("--bridge") ? bridgeStyle() : ""}</head><body>${sceneBody(theme)}</body></html>`;
  const file = path.join(tmp, `scene_${tag}_${theme}.html`);
  fs.writeFileSync(file, html);
  return file;
}
function clipJobs(file, name, theme, base) {
  const clips = opt("--clips", "");
  const out = [];
  for (const s of scales) {
    if (!clips) out.push({ ...base, html: file, scale: s, out: path.join(outDir, `${name}_${theme}@${s}x.png`) });
    else for (const c of clips.split(";")) { const [cn, r] = c.split(":"); const [x, y, w, h] = r.split(",").map(Number); out.push({ ...base, html: file, scale: s, clip: { x, y, width: w, height: h }, out: path.join(outDir, `${cn}_${name}_${theme}@${s}x.png`) }); }
  }
  return out;
}
function run(jobs, label, resultFile) {
  const jf = path.join(tmp, `jobs_${label}.json`);
  let bad = 0;
  for (const s of [...new Set(jobs.map(j => j.scale || 1))]) {
    fs.writeFileSync(jf, JSON.stringify(jobs.filter(j => (j.scale || 1) === s)));
    const r = spawnSync(electron, [path.join(__dirname, "shot.js"), jf].concat(resultFile ? [resultFile] : []), { stdio: "inherit", env: { ...process.env, SHOT_SCALE: String(s) } });
    bad = bad || r.status;
  }
  return bad;
}

if (mode === "scene") {
  const jobs = [];
  for (const t of themes) jobs.push(...clipJobs(sceneFile(t), "scene", t, { pre: setAttrs() + opt("--pre", "") }));
  process.exit(run(jobs, "scene_" + tag));
} else if (mode === "gallery") {
  // Layout only: overlays flow so every widget is visible, and the page is as tall as its content.
  const LAYOUT = `
#app { width: 100%; min-height: 0 !important; } html, body { min-height: 0 !important; } #root { flex: none !important; }
#cols { display: flex; flex-direction: row; align-items: flex-start; gap: 16px; }
#cols > * { flex: 1 1 0; min-width: 0; display: flex; flex-direction: column; gap: 12px; }
#confirm_dialog, #sheet, #toast_msg, #cmd_palette, #ctx_menu { position: relative !important; inset: auto !important; left: auto !important; top: auto !important; transform: none !important; animation: none !important; }
.widget-dialog-overlay, .widget-sheet-overlay { position: static !important; background: transparent !important; animation: none !important; }
.widget-dialog-overlay::before, .widget-sheet-overlay::before { display: none !important; }
#demo_scroll { height: 180px; max-height: 180px !important; overflow: auto !important; }
`;
  const pagesDir = opt("--pages", "");
  const jobs = [];
  for (const t of themes) for (const p of opt("--only", "controls,data,shell").split(",")) {
    let html = fs.readFileSync(path.join(pagesDir, `${t}__${p}.html`), "utf8");
    html = html.replace("<head>", () => `<head><style>${fontFace()}</style>`).replace("</head>", () => `<style id="harness">${LAYOUT}</style></head>`);
    const file = path.join(tmp, `gallery_${tag}_${t}__${p}.html`);
    fs.writeFileSync(file, html);
    jobs.push(...clipJobs(file, p, t, { full: true, pre: setAttrs() }));
  }
  process.exit(run(jobs, "gallery_" + tag));
} else if (mode === "motion") {
  // Frame strips at the brief's timestamps (section 10.7). CSS effects are paused and seeked through
  // document.getAnimations(); the pill through the runtime's seek().
  const TIMES = [0, 33, 67, 100, 150, 200, 300, 450, 610];
  const runtimeSrc = fs.readFileSync(path.join(repo, "src/app/ui.electron/motion_runtime.js"), "utf8");
  const raf2 = "await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));";
  // Chromium can keep the previous frame after a seek of a few ms, so each animation is first moved to the middle of
  // its own run and then to the wanted time. The first seek stays inside the run: an animation or transition that is
  // seeked past its end is finished and dropped, and the frame would show the end state at every time.
  const seekCss = t => `${raf2} { const A = document.getAnimations(); A.forEach(a => { a.pause(); a.currentTime = a.effect.getComputedTiming().endTime / 2; }); ${raf2} A.forEach(a => { a.currentTime = Math.min(${t}, a.effect.getComputedTiming().endTime - 0.01); }); }`;
  const restart = sel => `{ const el = document.querySelector(${JSON.stringify(sel)}); el.style.animation = "none"; void el.offsetWidth; el.style.animation = ""; }`;
  const only = opt("--only", "");
  const DIALOG = `<div class="widget-dialog-overlay" id="scene_dlg_overlay" style="position:fixed;inset:0;z-index:60"><div class="widget-dialog" id="scene_dlg" role="dialog" aria-label="Publish"><div class="dialog-title">Publish release notes?</div><div class="dialog-content"><div class="widget-text">Four themes will be regenerated.</div><div class="layout-hbox" style="display:flex;gap:8px;justify-content:flex-end"><button type="button" class="widget-button text">Cancel</button><button type="button" class="widget-button primary">Publish</button></div></div></div></div>`;
  const addDialog = still => `document.querySelector("#wm-desktop").insertAdjacentHTML("beforeend", ${JSON.stringify(DIALOG)});` + (still ? ` document.querySelector("#scene_dlg").style.animation = "none"; ${raf2} { const d = document.querySelector("#scene_dlg"); d.style.animation = ""; d.classList.add("closing"); d.parentElement.classList.add("closing"); }` : "");
  const still = sel => `{ const el = document.querySelector(${JSON.stringify(sel)}); el.style.animation = "none"; ${raf2} el.style.animation = ""; el.classList.add("closing"); }`;
  // Clips inside the Editor window follow its place: since its content was made to fit, it starts 36 px (liquid) or 12 px (glass) higher and is taller.
  const IN_EDITOR = ["window_open", "window_close", "tab_pill", "toggle", "button_press", "focus_ring", "button_hover", "row_hover"];
  const EFFECTS = [
    { name: "window_open", clip: [396, 202, 768, 608], end: [450, 160], trigger: `document.querySelector("#win_editor").classList.add("opening");` },
    { name: "tab_pill", clip: [596, 264, 264, 50], end: [610, 160], runtime: true, trigger: `window.dispatchEvent(new Event("simple-render")); ${raf2} { const items = document.querySelectorAll("#scene_seg .segment-item"); items[0].classList.remove("segment-active"); items[2].classList.add("segment-active"); } window.dispatchEvent(new Event("simple-render"));` },
    { name: "toggle", clip: [836, 264, 150, 50], end: [320, 160], trigger: `document.querySelector("#scene_sw").classList.remove("switch-on");` },
    { name: "button_press", clip: [972, 260, 96, 58], end: [200, 90], trigger: `document.querySelector("#scene_cancel").setAttribute("data-ui-pressed", "true");` },
    { name: "menu", clip: [136, 586, 232, 166], end: [200, 90], trigger: restart("#scene_menu") },
    { name: "toast", clip: [1128, 724, 312, 96], end: [450, 160], trigger: restart("#scene_toast") },
    { name: "focus_ring", clip: [1046, 260, 104, 58], end: [120, 90], trigger: `document.querySelector("#scene_apply").setAttribute("data-ui-focus-visible", "true");` },
    { name: "window_focus", clip: [56, 70, 668, 200], end: [220, 160], trigger: `document.querySelector("#win_editor").classList.remove("focused"); document.querySelector("#win_files").classList.add("focused");` },
    { name: "button_hover", clip: [972, 260, 96, 58], end: [120, 90], trigger: `document.querySelector("#scene_cancel").setAttribute("data-ui-hover", "true");` },
    { name: "row_hover", clip: [436, 300, 150, 190], end: [120, 90], trigger: `document.querySelector("#editor_outline li:nth-child(4)").setAttribute("data-ui-hover", "true");` },
    { name: "dialog_open", clip: [440, 290, 560, 320], end: [450, 160], trigger: addDialog(false) },
    { name: "dialog_close", clip: [440, 290, 560, 320], end: [160, 90], trigger: addDialog(true) },
    { name: "window_close", clip: [396, 202, 768, 608], end: [160, 90], trigger: `document.querySelector("#win_editor").classList.add("closing");` },
    { name: "toast_close", clip: [1128, 724, 312, 96], end: [160, 90], trigger: still("#scene_toast") },
  ].filter(e => !only || only.split(",").includes(e.name));
  const jobs = [], strips = [];
  for (const theme of themes) {
    const glass = theme.startsWith("glass") ? 1 : 0;
    const html = sceneFile(theme);
    for (const e of EFFECTS) {
      const end = e.end[glass];
      const times = (end <= 220 ? [0, 16, 33, 50, 67, 100, 150, 200] : TIMES).filter(t => t < end).concat([end, end + 50]);
      const frames = [];
      for (const t of times) {
        const out = path.join(outDir, "frames", `${e.name}_${theme}_t${t}.png`);
        const set = setAttrs([["data-wm-theme", theme]]);
        const pre = e.runtime ? `${set} (0, eval)(${JSON.stringify(runtimeSrc)}); ${e.trigger} window.__simpleMotion.seek(${t}); ${raf2}` : `${set} ${raf2} ${e.trigger} ${seekCss(t)}`;
        jobs.push({ html, reload: true, wait: 420, out, clip: { x: e.clip[0], y: e.clip[1] + (IN_EDITOR.includes(e.name) ? (theme.startsWith("liquid") ? -36 : -12) : 0), width: e.clip[2], height: e.clip[3] + (/^window_(open|close)$/.test(e.name) ? (theme.startsWith("liquid") ? 56 : 6) : 0) }, pre });
        frames.push({ t, out });
      }
      strips.push({ theme, name: e.name, frames, w: e.clip[2], h: e.clip[3] });
    }
  }
  let bad = run(jobs, "motion_" + tag);
  // One sheet per effect: the four configs under each other, frames left to right.
  const sjobs = [];
  for (const name of [...new Set(strips.map(s => s.name))]) {
    const rows = strips.filter(s => s.name === name);
    const scale = Math.min(1, 200 / rows[0].w); const fw = Math.round(rows[0].w * scale), fh = Math.round(rows[0].h * scale);
    const page = path.join(tmp, `strip_${tag}_${name}.html`);
    fs.writeFileSync(page, `<!DOCTYPE html><html><body style="margin:0;background:#202124;font:12px sans-serif;color:#e8eaed">` + rows.map(s =>
      `<div style="padding:6px 8px 0 8px">${s.theme}</div><div style="display:flex;gap:6px;padding:4px 8px">` + s.frames.map(f => `<div><div style="padding:0 0 3px 2px">${f.t} ms</div><img src="file:///${f.out.replace(/\\/g, "/")}" width="${fw}" height="${fh}" style="display:block"></div>`).join("") + `</div>`).join("") + `</body></html>`);
    const W = Math.max(...rows.map(s => s.frames.length)) * (fw + 6) + 16, H = rows.length * (fh + 48) + 8;
    sjobs.push({ html: page, out: path.join(outDir, `strip_${name}.png`), width: W, height: H, clip: { x: 0, y: 0, width: W, height: H } });
  }
  bad = run(sjobs, "strips_" + tag) || bad;
  process.exit(bad);
} else {
  console.error("usage: capture.js scene|gallery|motion [options]; see the header of this file");
  process.exit(2);
}
