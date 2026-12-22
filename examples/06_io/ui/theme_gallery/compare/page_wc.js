// Fluent UI web components and Material Web pages. LIB and MODE are build defines.
const S = require("./scene.js");
const t = S.toolbar;
const each = (a, f) => a.map(f).join("");
const table = `<table data-h="table" class="t"><thead><tr>${each(S.columns, c => `<th>${c}</th>`)}</tr></thead><tbody>${each(S.rows, r => `<tr>${each(r, c => `<td>${c}</td>`)}</tr>`)}</tbody></table>`;
const layout = `<style>
 .win{position:fixed;left:120px;top:60px;width:1200px;height:780px;display:grid;grid-template-columns:220px 1fr;overflow:hidden}
 .side{display:flex;flex-direction:column;gap:4px;padding:16px 8px}
 .main{display:flex;flex-direction:column;gap:14px;padding:16px 20px;min-width:0}
 .row{display:flex;gap:10px;align-items:center;flex-wrap:wrap}fluent-field:has(fluent-text-input,fluent-textarea),fluent-text-input,fluent-textarea{width:100%;max-width:none}
 .t{width:100%;border-collapse:collapse;text-align:left}.t th,.t td{padding:10px 8px;border-bottom:1px solid var(--line)}
 .sheet{position:fixed;left:120px;top:60px;width:1200px;height:780px;display:grid;grid-template-columns:1fr 1fr;gap:18px;padding:24px;overflow:hidden;align-content:start}
 h2,p{margin:0}
</style>`;

function fluent() {
  require("@fluentui/web-components/web-components-all.js");
  const { setTheme } = require("@fluentui/web-components");
  const tk = require("@fluentui/tokens");
  setTheme(MODE === "dark" ? tk.webDarkTheme : tk.webLightTheme);
  const btn = (h, label, a, extra = "") => `<fluent-button data-h="${h}" ${a ? `appearance="${a}"` : ""} ${extra}>${label}</fluent-button>`;
  const sw = (h, label, extra) => `<fluent-field label-position="after"><label slot="label">${label}</label><fluent-switch slot="input" data-h="${h}" ${extra}></fluent-switch></fluent-field>`;
  const cb = (h, label, extra) => `<fluent-field label-position="after"><label slot="label">${label}</label><fluent-checkbox slot="input" data-h="${h}" ${extra}></fluent-checkbox></fluent-field>`;
  const input = (h, label, attrs) => `<fluent-field label-position="above"><label slot="label">${label}</label><fluent-text-input slot="input" data-h="${h}" ${attrs}></fluent-text-input></fluent-field>`;
  const vars = `<style>body{color:var(--colorNeutralForeground1);font-family:var(--fontFamilyBase);font-size:var(--fontSizeBase300);--line:var(--colorNeutralStroke2)}
   .win,.sheet{background:var(--colorNeutralBackground1);border-radius:var(--borderRadiusXLarge);box-shadow:var(--shadow16)}.side{background:var(--colorNeutralBackground2)}</style>`;
  const app = `<div class="win" data-h="win"><nav class="side" data-h="sidebar">${each(S.nav, (n, i) => btn("nav" + i, n, "subtle", `style="justify-content:flex-start${i === S.navActive ? ";background:var(--colorSubtleBackgroundSelected);font-weight:600" : ""}"`))}</nav>
   <div class="main"><p>${S.crumb}</p><h2>${S.title}</h2>
   <div class="row" data-h="toolbar">${btn("btn-primary", t.primary, "primary")}${btn("btn-secondary", t.secondary)}${btn("btn-disabled", t.disabled, "", "disabled")}
    <fluent-menu><fluent-menu-button slot="trigger" data-h="menu-trigger">${t.menu}</fluent-menu-button><fluent-menu-list data-h="menu">${each(S.menu, m => `<fluent-menu-item>${m}</fluent-menu-item>`)}</fluent-menu-list></fluent-menu>
    ${btn("dialog-trigger", t.dialog, "outline")}${btn("toast-trigger", t.toast, "subtle")}</div>
   <fluent-tablist data-h="tabs" activeid="tab0">${each(S.tabs, (n, i) => `<fluent-tab id="tab${i}" data-h="tab${i}">${n}</fluent-tab>`)}</fluent-tablist>
   ${input("input", S.field.label, `value="${S.field.value}"`)}${input("search", S.search.label, `placeholder="${S.search.placeholder}"`)}
   <div class="row">${sw("switch", S.notify, "checked")}${cb("checkbox", S.agree, "")}</div>
   <p>${S.body}</p>${table}</div></div>
   <fluent-dialog data-h="dialog" type="modal"><fluent-dialog-body><h2 slot="title">${S.dialog.title}</h2><p>${S.dialog.body}</p>${`<fluent-button slot="action">${S.dialog.cancel}</fluent-button><fluent-button slot="action" appearance="primary">${S.dialog.ok}</fluent-button>`}</fluent-dialog-body></fluent-dialog>`;
  const q = S.sheet;
  const sheet = `<div class="sheet" data-h="win">
   <div class="row">${btn("btn-primary", "Primary", "primary")}${btn("btn-secondary", "Default")}${btn("outline", "Outline", "outline")}${btn("subtle", "Subtle", "subtle")}${btn("btn-disabled", "Disabled", "primary", "disabled")}</div>
   <div class="row">${sw("switch", "On", "checked")}${sw("switch-off", "Off", "")}${sw("switch-disabled", "Disabled", "disabled")}</div>
   ${input("input", "Text", `value="${S.field.value}"`)}${input("search", "Placeholder", `placeholder="${q.placeholder}"`)}
   ${input("input-disabled", "Disabled", `value="${S.field.value}" disabled`)}
   <fluent-field label-position="above"><label slot="label">Notes</label><fluent-textarea slot="input" data-h="textarea" block placeholder="${q.placeholder}"></fluent-textarea></fluent-field>
   <div class="row">${cb("checkbox", "Checked", "checked")}${cb("checkbox-off", "Unchecked", "")}${cb("checkbox-disabled", "Disabled", "disabled")}</div>
   <fluent-radio-group data-h="radio" orientation="horizontal" value="0">${each(q.radio, (r, i) => `<fluent-field label-position="after"><label slot="label">${r}</label><fluent-radio slot="input" value="${i}" ${i === 0 ? "checked" : ""}></fluent-radio></fluent-field>`)}</fluent-radio-group>
   <fluent-dropdown data-h="select" value="0"><fluent-listbox>${each(q.select, (o, i) => `<fluent-option value="${i}" ${i === 0 ? "selected" : ""}>${o}</fluent-option>`)}</fluent-listbox></fluent-dropdown>
   <fluent-progress-bar data-h="progress" value="${q.progress}" max="100"></fluent-progress-bar>
   <div class="row">${each(q.badges, b => `<fluent-badge>${b}</fluent-badge>`)}</div>
   <fluent-tablist activeid="s0">${each(S.tabs, (n, i) => `<fluent-tab id="s${i}" data-h="tab${i}" ${i === 2 && location.search.includes("disabledtab") ? "disabled" : ""}>${n}</fluent-tab>`)}</fluent-tablist></div>`;
  return { head: vars, app, sheet, wire(root) {
    const d = root.querySelector("[data-h=dialog]");
    const b = root.querySelector("[data-h=dialog-trigger]");
    if (b) b.addEventListener("click", () => d.show());
  } };
}

function material() {
  require("@material/web/all.js");
  let dark = "";
  if (MODE === "dark") {
    // The components ship light fallbacks only; dark roles are generated with
    // Google's material-color-utilities from the baseline seed #6750A4.
    const m = require("@material/material-color-utilities");
    const scheme = new m.SchemeTonalSpot(m.Hct.fromInt(m.argbFromHex("#6750A4")), true, 0);
    const roles = Object.values(Object.getOwnPropertyDescriptors(m.MaterialDynamicColors)).map(d => d.value).filter(v => v && typeof v.getArgb === "function");
    dark = ":root{" + roles.map(r => `--md-sys-color-${r.name.replace(/_/g, "-")}:${m.hexFromArgb(r.getArgb(scheme))};`).join("") + "}";
  }
  const vars = `<style>${dark}body{color:var(--md-sys-color-on-surface,#1d1b20);font-family:Roboto,sans-serif;font-size:14px;--line:var(--md-sys-color-outline-variant,#cac4d0);--md-ref-typeface-plain:Roboto,sans-serif;--md-ref-typeface-brand:Roboto,sans-serif}
   .win,.sheet{background:var(--md-sys-color-surface,#fef7ff);border-radius:28px}.side{background:var(--md-sys-color-surface-container,#f3edf7)}
   md-list{--md-list-container-color:transparent}</style>`;
  const tag = { primary: "md-filled-button", secondary: "md-outlined-button", text: "md-text-button", tonal: "md-filled-tonal-button" };
  const btn = (h, label, kind, extra = "") => `<${tag[kind]} data-h="${h}" ${extra}>${label}</${tag[kind]}>`;
  const sw = (h, label, extra) => `<label class="row"><md-switch data-h="${h}" ${extra}></md-switch>${label}</label>`;
  const cb = (h, label, extra) => `<label class="row"><md-checkbox data-h="${h}" touch-target="wrapper" ${extra}></md-checkbox>${label}</label>`;
  const input = (h, label, attrs) => `<md-outlined-text-field data-h="${h}" label="${label}" ${attrs}></md-outlined-text-field>`;
  const tabs = p => `<md-tabs data-h="tabs">${each(S.tabs, (n, i) => `<md-primary-tab data-h="tab${i}" ${i === 0 ? "active" : ""}>${n}</md-primary-tab>`)}</md-tabs>`;
  const app = `<div class="win" data-h="win"><nav class="side" data-h="sidebar"><md-list>${each(S.nav, (n, i) => `<md-list-item type="button" data-h="nav${i}" ${i === S.navActive ? 'style="background:var(--md-sys-color-secondary-container,#e8def8);border-radius:28px"' : ""}>${n}</md-list-item>`)}</md-list></nav>
   <div class="main"><p>${S.crumb}</p><h2>${S.title}</h2>
   <div class="row" data-h="toolbar">${btn("btn-primary", t.primary, "primary")}${btn("btn-secondary", t.secondary, "secondary")}${btn("btn-disabled", t.disabled, "secondary", "disabled")}
    <span style="position:relative">${btn("menu-trigger", t.menu, "tonal", 'id="anchor"')}<md-menu data-h="menu" anchor="anchor">${each(S.menu, m => `<md-menu-item><div slot="headline">${m}</div></md-menu-item>`)}</md-menu></span>
    ${btn("dialog-trigger", t.dialog, "secondary")}${btn("toast-trigger", t.toast, "text")}</div>
   ${tabs()}${input("input", S.field.label, `value="${S.field.value}"`)}${input("search", S.search.label, `placeholder="${S.search.placeholder}"`)}
   <div class="row">${sw("switch", S.notify, "selected")}${cb("checkbox", S.agree, "")}</div>
   <p>${S.body}</p>${table}</div></div>
   <md-dialog data-h="dialog"><div slot="headline">${S.dialog.title}</div><div slot="content">${S.dialog.body}</div><div slot="actions"><md-text-button>${S.dialog.cancel}</md-text-button><md-filled-button>${S.dialog.ok}</md-filled-button></div></md-dialog>`;
  const q = S.sheet;
  const sheet = `<div class="sheet" data-h="win">
   <div class="row">${btn("btn-primary", "Primary", "primary")}${btn("btn-secondary", "Default", "secondary")}${btn("outline", "Tonal", "tonal")}${btn("subtle", "Text", "text")}${btn("btn-disabled", "Disabled", "primary", "disabled")}</div>
   <div class="row">${sw("switch", "On", "selected")}${sw("switch-off", "Off", "")}${sw("switch-disabled", "Disabled", "disabled")}</div>
   ${input("input", "Text", `value="${S.field.value}"`)}${input("search", "Placeholder", `placeholder="${q.placeholder}"`)}
   ${input("input-disabled", "Disabled", `value="${S.field.value}" disabled`)}${input("textarea", "Notes", 'type="textarea"')}
   <div class="row">${cb("checkbox", "Checked", "checked")}${cb("checkbox-off", "Unchecked", "")}${cb("checkbox-disabled", "Disabled", "disabled")}</div>
   <div class="row" data-h="radio">${each(q.radio, (r, i) => `<label class="row"><md-radio name="r" ${i === 0 ? "checked" : ""}></md-radio>${r}</label>`)}</div>
   <md-outlined-select data-h="select">${each(q.select, (o, i) => `<md-select-option value="${i}" ${i === 0 ? "selected" : ""}><div slot="headline">${o}</div></md-select-option>`)}</md-outlined-select>
   <md-linear-progress data-h="progress" value="${q.progress / 100}"></md-linear-progress>
   <md-chip-set>${each(q.badges, b => `<md-assist-chip label="${b}"></md-assist-chip>`)}</md-chip-set>${tabs()}</div>`;
  return { head: vars, app, sheet, wire(root) {
    const menu = root.querySelector("md-menu"), dialog = root.querySelector("md-dialog");
    const on = (h, f) => { const e = root.querySelector(`[data-h=${h}]`); if (e) e.addEventListener("click", f); };
    on("menu-trigger", () => { menu.open = !menu.open; });
    on("dialog-trigger", () => dialog.show());
  } };
}

const lib = LIB === "fluent" ? fluent() : material();
const root = document.getElementById("root");
root.innerHTML = layout + lib.head + lib[PAGE];
lib.wire(root);
window.__ready = true;
