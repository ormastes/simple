"use strict";
// Single-source reusable HTML/CSS/JS shell shared by BOTH the 4-theme desktop
// showcase (capture.js) and Electron widget/SDN examples.
// All theme CSS and bundled fonts come directly from ./compose.js and motion
// behavior directly from src/app/ui.electron/motion_runtime.js (zero rewrite).

const fs = require("fs");
const path = require("path");
const { THEMES, fontFace, composedCss, fullCss } = require("./compose.js");

const REPO = path.resolve(__dirname, "../..");
const DEFAULT_THEME = "liquid_light";

const GALLERY_LAYOUT_CSS = `
#app { width: 100%; min-height: 0 !important; } html, body { min-height: 0 !important; } #root { flex: none !important; }
#cols { display: flex; flex-direction: row; align-items: flex-start; gap: 16px; }
#cols > * { flex: 1 1 0; min-width: 0; display: flex; flex-direction: column; gap: 12px; }
#confirm_dialog, #sheet, #toast_msg, #cmd_palette, #ctx_menu { position: relative !important; inset: auto !important; left: auto !important; top: auto !important; transform: none !important; animation: none !important; }
.widget-dialog-overlay, .widget-sheet-overlay { position: static !important; background: transparent !important; animation: none !important; }
.widget-dialog-overlay::before, .widget-sheet-overlay::before { display: none !important; }
#demo_scroll { height: 180px; max-height: 180px !important; overflow: auto !important; }
`;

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

const EXAMPLE_SHELL_CSS = `
html, body { width: 100%; height: 100vh; overflow: hidden; margin: 0; }
#wm-desktop { width: 100%; height: 100vh; min-height: 100vh; }
.showcase-example-window .wm-body { flex: 1 1 0; min-height: 0; overflow: auto; padding: 14px 16px; }
.showcase-example-window .widget-image { max-width: 72px; height: auto; border-radius: 14px; display: block; }
`;

let _cachedLogoDataUri = null;
function appLogoDataUri(root) {
  if (_cachedLogoDataUri) return _cachedLogoDataUri;
  const svgPath = path.join(root || REPO, "assets/icons/simple_app_logo.svg");
  const svg = fs.readFileSync(svgPath, "utf8").trim();
  _cachedLogoDataUri = "data:image/svg+xml;utf8," + encodeURIComponent(svg);
  return _cachedLogoDataUri;
}

const KNOWN_PLACEHOLDER_IMAGES = new Set([
  "logo.png",
  "icon.png",
  "/static/logo.png",
  "assets/logo.png",
  "assets/icons/simple_app_logo.svg",
]);

function resolveShowcaseImageSrc(src, root) {
  const clean = String(src || "").trim();
  if (!clean) return "";
  if (/^(https?:|data:|file:)/i.test(clean)) return clean;
  if (KNOWN_PLACEHOLDER_IMAGES.has(clean)) return appLogoDataUri(root);
  const abs = path.join(root || REPO, clean.replace(/^\/+/, ""));
  if (fs.existsSync(abs)) return "file:///" + abs.replace(/\\/g, "/");
  return appLogoDataUri(root);
}

function roundIconHtml(cls, name) {
  return `<span class="${cls} wm-round-icon" data-icon-source="${name}" data-icon-mask="circle" data-icon-kind="glyph" data-icon-normalized="glyph-to-round"><span class="wm-icon-glyph">${name[0].toUpperCase()}</span></span>`;
}

function wmWindowHtml(id, title, ctx, focused, pos, bodyHtml, opts) {
  const bridge = opts && opts.bridge;
  const extraClass = (opts && opts.extraClass) ? " " + opts.extraClass : "";
  const styleAttr = Array.isArray(pos)
    ? `style="left:${pos[0]}px;top:${pos[1]}px;width:${pos[2]}px;height:${pos[3]}px;z-index:${pos[4]}"`
    : (pos && typeof pos === "string" ? `style="${pos}"` : "");
  const box = `class="wm-window${focused ? " focused" : ""}${extraClass}" id="${id}" data-surface-id="${id}" ${styleAttr}`;
  if (bridge) {
    return `<div ${box}><div class="wm-titlebar"><div class="wm-traffic-lights"><button data-action="close"></button><button data-action="minimize"></button><button data-action="maximize"></button></div><div class="wm-title">${title}</div></div><div class="wm-body">${bodyHtml}</div></div>`;
  }
  const b = (a, t, aria) => `<button data-action="${a}" data-traffic-button="${a}" class="wm-btn-${a}" aria-label="${aria}">${t}</button>`;
  return `<div ${box}><div class="wm-titlebar"><div class="wm-traffic-lights">${b("close", "x", "Close window")}${b("minimize", "-", "Minimize window")}${b("maximize", "+", "Maximize window")}</div>${roundIconHtml("wm-titlebar-icon wm-title-icon", title)}<div class="wm-title wm-title-text" data-titlebar-slot="title">${title}</div><input class="wm-title-input wm-command-bar" type="text" value="${ctx}" placeholder="${ctx}" aria-label="Window command"><div class="wm-title-context">${ctx}</div></div><div class="wm-body" data-surface-id="${id}" data-theme-css="1">${bodyHtml}</div></div>`;
}

function statusIconsBarHtml() {
  const statusBtn = (label, inner) => `<button type="button" class="wm-status-icon-btn" aria-label="${label}" title="${label}">${inner}</button>`;
  const svgActivity = `<span class="wm-status-live-dot" aria-hidden="true"></span><svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><polyline points="1.5,8.5 4.5,8.5 6.5,3.5 9.5,12.5 11.5,8.5 14.5,8.5"/></svg><span class="wm-status-count">2</span>`;
  const svgWifi = `<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" aria-hidden="true"><path d="M1.8 6.2a9.2 9.2 0 0 1 12.4 0"/><path d="M4.2 8.8a5.8 5.8 0 0 1 7.6 0"/><path d="M6.6 11.3a2.4 2.4 0 0 1 2.8 0"/><circle cx="8" cy="13.2" r="0.9" fill="currentColor" stroke="none"/></svg>`;
  const svgBattery = `<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.35" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="1.2" y="4.2" width="11.6" height="7.6" rx="1.8"/><path d="M14.2 6.6v2.8"/><rect x="2.8" y="5.8" width="8.0" height="4.4" rx="0.8" fill="currentColor" stroke="none"/></svg>`;
  const svgControl = `<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" aria-hidden="true"><line x1="2" y1="5" x2="14" y2="5"/><circle cx="6" cy="5" r="1.7" fill="currentColor" stroke="none"/><line x1="2" y1="11" x2="14" y2="11"/><circle cx="10.5" cy="11" r="1.7" fill="currentColor" stroke="none"/></svg>`;
  const svgBell = `<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8 2.2a3.6 3.6 0 0 0-3.6 3.6v2.3L3.1 10.6h9.8l-1.3-2.5V5.8A3.6 3.6 0 0 0 8 2.2Z"/><path d="M6.6 12.2a1.6 1.6 0 0 0 2.8 0"/><circle cx="12.2" cy="3.6" r="1.9" fill="var(--ui-accent)" stroke="none"/></svg>`;
  return `${statusBtn("Background activity: 2 running", svgActivity)}${statusBtn("Wi-Fi connected", svgWifi)}${statusBtn("Battery 96%", svgBattery)}${statusBtn("Control center", svgControl)}${statusBtn("Notifications", svgBell)}<button type="button" class="wm-top-menu-item wm-status-clock" role="menuitem">09:41</button>`;
}

function simpleBrandIconSvg() {
  return `<svg class="wm-brand-icon" viewBox="0 0 16 16" fill="none" aria-hidden="true"><polygon points="8,1.5 14.5,6.2 8,10.2 1.5,6.2" fill="currentColor" opacity="1"/><polygon points="1.5,6.2 8,10.2 8,14.5 1.5,10.4" fill="currentColor" opacity="0.72"/><polygon points="14.5,6.2 8,10.2 8,14.5 14.5,10.4" fill="currentColor" opacity="0.45"/></svg>`;
}

function topMenuBarHtml() {
  const menu = (l, p) => `<button type="button" class="wm-top-menu-item${p ? " primary" : ""}" role="menuitem">${l}</button>`;
  return `<header class="wm-top-menu-bar" role="menubar"><nav class="wm-top-menu-left"><button type="button" class="wm-top-menu-item wm-brand-btn primary" role="menuitem" aria-label="Simple" title="Simple">${simpleBrandIconSvg()}</button>${menu("Editor")}${menu("Widgets")}</nav><nav class="wm-top-menu-right">${statusIconsBarHtml()}</nav></header>`;
}

function taskbarItemHtml(label, cls) {
  return `<div class="wm-taskbar-item ${cls}" role="button" tabindex="0">${roundIconHtml("wm-taskbar-icon", label)}<span class="wm-taskbar-label">${label}</span></div>`;
}

function taskbarHtml(items) {
  if (!items) {
    return `<div id="wm-taskbar"><div class="wm-taskbar-section pinned">${taskbarItemHtml("Files", "pinned running")}${taskbarItemHtml("Terminal", "pinned")}${taskbarItemHtml("Browser", "pinned")}</div><div class="wm-taskbar-section running">${taskbarItemHtml("Editor", "running active")}${taskbarItemHtml("Inspector", "running")}</div></div>`;
  }
  const pinned = items.filter(i => i.pinned).map(i => taskbarItemHtml(i.label, i.cls || "pinned")).join("");
  const running = items.filter(i => !i.pinned).map(i => taskbarItemHtml(i.label, i.cls || "running")).join("");
  return `<div id="wm-taskbar"><div class="wm-taskbar-section pinned">${pinned}</div>${running ? `<div class="wm-taskbar-section running">${running}</div>` : ""}</div>`;
}

function desktopWidgetsHtml() {
  return `<aside class="wm-desktop-widget" id="widget_bg_tasks" style="right:28px;top:486px;width:248px;z-index:18" aria-label="Background Tasks"><div class="wm-widget-head"><span class="wm-widget-title">Background Tasks</span><span class="wm-widget-sub"><span class="wm-status-live-dot" aria-hidden="true"></span>2 running</span></div><div class="wm-widget-row"><div class="wm-widget-row-line"><span>native-build</span><span>68%</span></div><div class="wm-widget-meter"><span class="wm-widget-meter-fill" style="width:68%"></span></div></div><div class="wm-widget-row"><div class="wm-widget-row-line"><span>theme-sync</span><span class="wm-widget-sub">watching</span></div></div></aside>
<aside class="wm-desktop-widget" id="widget_sys_telemetry" style="right:28px;top:618px;width:248px;z-index:18" aria-label="System Telemetry"><div class="wm-widget-head"><span class="wm-widget-title">System Telemetry</span><span class="wm-widget-sub">Metal · 60 Hz</span></div><div class="wm-widget-row"><div class="wm-widget-row-line"><span>CPU</span><span>34%</span></div><div class="wm-widget-meter"><span class="wm-widget-meter-fill" style="width:34%"></span></div></div><div class="wm-widget-row"><div class="wm-widget-row-line"><span>MEM</span><span>12.4 GB</span></div><div class="wm-widget-meter"><span class="wm-widget-meter-fill" style="width:52%"></span></div></div></aside>`;
}

function motionRuntimeScript(root) {
  const file = path.join(root || REPO, "src/app/ui.electron/motion_runtime.js");
  return fs.existsSync(file) ? fs.readFileSync(file, "utf8") : "";
}

function renderShowcaseDocument({ theme, bodyHtml, cssOverride, extraCss, attrs, includeMotionRuntime, headExtra, root }) {
  const effectiveTheme = theme || DEFAULT_THEME;
  const attrPairs = attrs && typeof attrs === "object" ? Object.entries(attrs) : [];
  const attrText = attrPairs.map(([k, v]) => ` ${k}="${String(v).replace(/"/g, "&quot;")}"`).join("");
  const cssBlock = cssOverride ? fontFace() + "\n" + cssOverride : fullCss(effectiveTheme, root, "");
  const runtimeJs = includeMotionRuntime === false ? "" : `<script>${motionRuntimeScript(root)}</script>`;
  return `<!DOCTYPE html><html${attrText}><head><meta charset="utf-8"><style>${fontFace()}</style><style>${cssOverride || composedCss(effectiveTheme, root)}</style><style id="harness">${extraCss || ""}</style>${headExtra || ""}</head><body>${bodyHtml}${runtimeJs}</body></html>`;
}

function renderExampleInDesktopShell({ theme, title, context, exampleBodyHtml, extraCss, attrs, root }) {
  const effectiveTheme = theme || DEFAULT_THEME;
  const body = `<div id="wm-desktop">
${topMenuBarHtml()}
${wmWindowHtml("win_example", title, context || effectiveTheme, true, "left:28px;right:296px;top:56px;bottom:108px;z-index:22", exampleBodyHtml, { extraClass: "showcase-example-window" })}
${desktopWidgetsHtml()}
${taskbarHtml()}
</div>`;
  return renderShowcaseDocument({
    theme: effectiveTheme,
    bodyHtml: body,
    extraCss: GALLERY_LAYOUT_CSS + "\n" + EXAMPLE_SHELL_CSS + "\n" + (extraCss || ""),
    attrs: { "data-wm-theme": effectiveTheme, ...(attrs || {}) },
    includeMotionRuntime: true,
    root,
  });
}

module.exports = {
  THEMES,
  DEFAULT_THEME,
  GALLERY_LAYOUT_CSS,
  SCENE_CSS,
  EXAMPLE_SHELL_CSS,
  appLogoDataUri,
  resolveShowcaseImageSrc,
  roundIconHtml,
  wmWindowHtml,
  statusIconsBarHtml,
  simpleBrandIconSvg,
  topMenuBarHtml,
  taskbarItemHtml,
  taskbarHtml,
  desktopWidgetsHtml,
  motionRuntimeScript,
  renderShowcaseDocument,
  renderExampleInDesktopShell,
};
