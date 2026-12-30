"use strict";
// Pure string composition for the theme gallery: layout-only harness CSS, the
// overlapping-window scene, and reference-theme pages.

const PAGES = ["controls", "data", "shell"];
const MARKER = "/* Folder theme package theme=";

// Layout only (no colours): make overlays flow so every widget is visible.
const LAYOUT_CSS = `
#app { width: 100%; }
#cols { display: flex; flex-direction: row; align-items: flex-start; gap: 16px; }
#cols > * { flex: 1 1 0; min-width: 0; display: flex; flex-direction: column; gap: 12px; }
#confirm_dialog, #sheet, #toast_msg, #cmd_palette, #ctx_menu, #help_tip { position: static !important; inset: auto !important; transform: none !important; }
.widget-dialog-overlay, .widget-sheet-overlay { position: static !important; }
#demo_scroll { height: 180px; max-height: 180px !important; overflow: auto !important; }
`;

// Deterministic high-contrast wallpaper, identical for every theme.
const WALLPAPER = (() => {
  let s = "<svg xmlns='http://www.w3.org/2000/svg' width='1440' height='900'><rect width='1440' height='900' fill='#1b3a8a'/>";
  const colors = ["#ff5a36", "#ffd23f", "#2ec4b6", "#f5f5f5", "#101020", "#d7263d"];
  for (let i = 0; i < 18; i++) s += `<rect x='${i * 96 - 200}' y='-100' width='40' height='1200' fill='${colors[i % colors.length]}' transform='rotate(18 ${i * 96} 450)'/>`;
  for (let i = 0; i < 12; i++) s += `<circle cx='${(i * 263) % 1440}' cy='${(i * 179) % 900}' r='${50 + (i % 4) * 22}' fill='${colors[(i + 2) % colors.length]}'/>`;
  s += "</svg>";
  return "data:image/svg+xml;base64," + Buffer.from(s).toString("base64");
})();

function styleOf(html) {
  const m = html.match(/<style>([\s\S]*?)<\/style>/);
  if (!m) throw new Error("page has no <style>");
  return m[1];
}

function withLayoutCss(html) {
  return html.replace("</head>", `<style id="gallery-layout">${LAYOUT_CSS}</style></head>`);
}

function windowHtml(id, title, focused, pos, body) {
  return `<div class="wm-window${focused ? " focused" : ""}" id="${id}" style="left:${pos[0]}px;top:${pos[1]}px;width:${pos[2]}px;height:${pos[3]}px;z-index:${pos[4]}">
<div class="wm-titlebar"><div class="wm-traffic-lights"><button class="wm-btn-close" aria-label="close"></button><button class="wm-btn-minimize" aria-label="minimize"></button><button class="wm-btn-maximize" aria-label="maximize"></button></div><span class="wm-titlebar-icon"></span><span class="wm-title-context">Workspace</span><span class="wm-title-text">${title}</span><span class="wm-title-actions"></span></div>
<div class="panel-content">${body}</div></div>`;
}

function sceneHtml(css) {
  const rows = Array.from({ length: 8 }, (_, i) => `<div class="list-item${i === 2 ? " selected" : ""}">Document ${i + 1}.spl</div>`).join("");
  const a = `<input class="widget-input" id="scene_input" placeholder="Search files"><div class="widget-list" id="scene_list">${rows}</div>`;
  const b = `<p class="widget-text">The quick brown fox jumps over the lazy dog. Translucent window content must stay readable over a busy wallpaper.</p><div class="layout-hbox" style="gap:8px"><button class="widget-button" id="scene_btn">Apply</button><button class="widget-button">Cancel</button><button class="widget-button" disabled>Locked</button></div>`;
  const c = `<p class="widget-text">Inspector</p><p class="widget-text" style="color:var(--ui-dim)">Muted secondary text, 320 x 200</p>`;
  return `<!DOCTYPE html><html><head><meta charset="utf-8"><style>${css}</style><style>
html,body{width:1440px;height:900px;overflow:hidden;margin:0}
#wm-desktop{width:1440px;height:900px;min-height:900px;background:url("${WALLPAPER}") !important}
</style></head><body><div id="wm-desktop">
<div class="wm-top-menu-bar"><div class="wm-top-menu-left"><span class="menu-item">Simple</span><span class="menu-item">File</span><span class="menu-item">View</span></div><div class="wm-top-menu-right"><span class="menu-item">09:41</span></div></div>
${windowHtml("win_files", "Files", false, [110, 100, 560, 500, 21], a)}
${windowHtml("win_editor", "Editor", true, [430, 250, 620, 420, 23], b)}
${windowHtml("win_inspector", "Inspector", false, [900, 120, 420, 340, 22], c)}
<div id="wm-taskbar" class="widget-statusbar"><button class="wm-taskbar-item active">Files</button><button class="wm-taskbar-item">Editor</button><button class="wm-taskbar-item">Inspector</button></div>
</div></body></html>`;
}

// Every :root block: shape tokens and theme variables live in separate files.
function rootBlocks(css) {
  const blocks = css.match(/(?<![^\s}]):root\s*\{[^{}]*(\{\{)?[^{}]*\}/g);
  if (!blocks) throw new Error("package css has no :root block");
  return blocks.join("\n");
}

// Reference theme = our structural adapter + the base package's variable names
// repainted with the reference palette. Package selector rules are dropped.
function referenceCss(adapterCss, p) {
  const cut = adapterCss.indexOf(MARKER);
  if (cut < 0) throw new Error("adapter css has no package marker");
  const base = rootBlocks(adapterCss.slice(cut));
  const over = [];
  for (const name of new Set([...base.matchAll(/(--[\w-]+)\s*:/g)].map(m => m[1]))) {
    let v = null;
    if (/backdrop-filter$/.test(name)) v = p.backdrop;
    else if (/radius$/.test(name)) v = /(surface|window|dialog)/.test(name) ? p.radius : /(progress|badge|preview-action)/.test(name) ? "999px" : p.controlRadius;
    else if (/focus-shadow$/.test(name)) v = p.shadow;
    else if (/shadow$/.test(name)) v = /(surface|window|overlay|dialog|app-shadow)/.test(name) ? p.shadow : "none";
    else if (/(glyph|font|width|height|padding|gap|size|index|columns|inset|offset|animation|transition|transform|opacity|min|max|margin|left|right|top|bottom|indent|order|track|thickness|line)/.test(name) && !/(background|color|text$|border$)/.test(name)) v = null;
    else if (/(hover|active|selection)[\w-]*background$/.test(name)) v = p.hover;
    else if (/badge-background$|progress-bar-background$/.test(name)) v = p.accent;
    else if (/badge-text$/.test(name)) v = p.onAccent;
    else if (/(control|input|button|action)[\w-]*background$/.test(name)) v = p.control;
    else if (/dialog-overlay-background$/.test(name)) v = "rgba(0,0,0,0.5)";
    else if (/(surface|overlay|titlebar|title|window)[\w-]*background$/.test(name)) v = p.surface;
    else if (/(disabled|readonly|error)[\w-]*background$|track-background$/.test(name)) v = p.hover;
    else if (/(desktop|body)-background$|app-background-image$/.test(name)) v = `linear-gradient(${p.bg}, ${p.bg})`;
    else if (/(before|after)$/.test(name)) v = "none";
    else if (/handle-background$/.test(name)) v = "transparent";
    else if (/background$/.test(name)) v = p.surface;
    else if (/(selection|active)-border$/.test(name)) v = p.accent;
    else if (/border(-strong)?$/.test(name)) v = p.border;
    else if (/(text|fg|hit-color|action-color|hover-color)$/.test(name)) v = /(disabled|readonly)/.test(name) ? p.dim : p.fg;
    else if (/(dim|meta-color|toggle-color)$/.test(name)) v = p.dim;
    if (v !== null) over.push(`  ${name}: ${v};`);
  }
  const fixed = {
    "--ui-bg": p.bg, "--ui-fg": p.fg, "--ui-dim": p.dim, "--ui-accent": p.accent, "--ui-accent-dim": p.hover,
    "--app-bg": p.bg, "--app-content-well": p.bg, "--app-content-well-secondary": p.bg,
    "--app-surface": p.surface, "--app-surface-hover": p.hover, "--app-surface-elevated": p.surface,
    "--app-border": p.border, "--app-border-strong": p.border, "--app-shadow": p.shadow,
    "--glass-surface": p.surface, "--ui-focus-outline": p.focus, "--ui-focus-border": p.border,
    "--ui-control-hover-background": p.hover, "--motion-fast": p.motion, "--motion-normal": p.motion,
    "--motion-ease": p.ease, "--ui-surface-hover-transform": "none",
    "--ui-panel-title-text": p.fg, "--ui-panel-title-background": "transparent",
  };
  for (const [k, v] of Object.entries(fixed)) over.push(`  ${k}: ${v};`);
  return adapterCss.slice(0, cut) + base + "\n:root {\n" + over.join("\n") + "\n}\n" +
    `.widget-button:active { background: ${p.pressed}; }\n`;
}

function referencePage(baseHtml, css) {
  return baseHtml.replace(/<style>[\s\S]*?<\/style>/, () => `<style>${css}</style>`);
}

module.exports = { PAGES, MARKER, LAYOUT_CSS, styleOf, withLayoutCss, sceneHtml, referenceCss, referencePage };
