// Our column: the same scene in Simple widget markup (the element structure the
// theme CSS targets), styled by the theme-css worktree's composed package CSS.
"use strict";
const S = require("./scene.js");
const each = (a, f) => a.map(f).join("");
// Roles, actions and Tab stops as the ref's html_widgets.spl writes them; S.roles
// says which of its helpers that renderer has. items: html_item_attrs (one Tab
// stop per group), controls: html_control_attrs, tabs: tabs only (either one).
const act = a => S.roles.controls || S.roles.items ? ` data-action="${a}"` : "";
const control = (role, h, on, dis) => !S.roles.controls ? "" : dis ? ` role="${role}" aria-checked="${on}" aria-disabled="true"` : ` data-action="toggle_${h}" role="${role}" aria-checked="${on}" tabindex="0"`;
const item = (role, state, on, a) => ` data-action="${a}" role="${role}" ${state}="${on}" tabindex="${on ? 0 : -1}"`;
const group = role => S.roles.items ? ` role="${role}"` : "";
const btn = (h, label, cls = "", extra = "") => `<button type="button" class="widget-button${cls}" data-h="${h}"${act(h)} ${extra}>${label}</button>`;
const sw = (h, label, on, dis) => `<div class="widget-switch${on ? " switch-on" : ""}${dis ? " disabled" : ""}" data-h="${h}"${control("switch", h, !!on, dis)}><span class="switch-label">${label}</span><div class="switch-track"><div class="switch-thumb"></div></div></div>`;
const cb = (h, label, on, dis) => `<div class="widget-checkbox${on ? " checked" : ""}${dis ? " disabled" : ""}" data-h="${h}"${control("checkbox", h, !!on, dis)}><div class="check-box">${on ? "\u2713" : ""}</div><span>${label}</span></div>`;
const field = (h, label, attrs) => `<label class="ours-field"><span class="widget-text">${label}</span><input type="text" class="widget-textfield" data-h="${h}" ${attrs}></label>`;
const tabs = () => `<div class="widget-tabs" data-h="tabs"${S.roles.tabs ? ' role="tablist"' : ""}>${each(S.tabs, (n, i) => `<span class="tab-item${i === 0 ? " active" : ""}" data-h="tab${i}"${S.roles.tabs ? item("tab", "aria-selected", i === 0, "tab_tabs_" + i) : ""}>${n}</span>`)}</div>`;
const layout = `
.win{left:120px!important;top:60px!important;width:1200px!important;height:780px!important}
.ours-side{width:220px;min-width:220px;margin:8px}
.ours-main{display:flex;flex-direction:column;gap:14px;padding:16px 20px;flex:1;min-width:0}
.ours-row{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
.ours-field{display:flex;flex-direction:column;gap:6px}
.ours-sheet{display:grid;grid-template-columns:1fr 1fr;gap:18px;padding:24px;align-content:start}`;

function app() {
  const t = S.toolbar;
  return `<div class="wm-window focused win" data-h="win" style="position:fixed"><div class="wm-titlebar"><div class="wm-traffic-lights"><button class="wm-btn-close">x</button><button class="wm-btn-minimize">-</button><button class="wm-btn-maximize">+</button></div><div class="wm-title wm-title-text">${S.title}</div></div>
<div class="wm-body" style="display:flex;flex-direction:row;min-height:0"><div class="widget-sidebar ours-side" data-h="sidebar"><ul class="widget-list"${group("listbox")}>${each(S.nav, (n, i) => `<li class="list-item${i === S.navActive ? " selected" : ""}" data-h="nav${i}"${S.roles.items ? item("option", "aria-selected", i === S.navActive, "select_nav_" + i) : ""}>${i === S.navActive && S.roles.listPrefix ? "\u25b8 " : ""}${n}</li>`)}</ul></div>
<div class="ours-main"><div class="widget-text dim">${S.crumb}</div><h2 class="widget-heading">${S.title}</h2>
<div class="widget-command-bar ours-row" data-h="toolbar">${btn("btn-primary", t.primary, " primary")}${btn("btn-secondary", t.secondary)}${btn("btn-disabled", t.disabled, "", "disabled")}${btn("menu-trigger", t.menu)}${btn("dialog-trigger", t.dialog)}${btn("toast-trigger", t.toast)}</div>
${tabs()}${field("input", S.field.label, `value="${S.field.value}"`)}${field("search", S.search.label, `placeholder="${S.search.placeholder}"`)}
<div class="ours-row">${sw("switch", S.notify, true)}${cb("checkbox", S.agree, false)}</div><div class="widget-text">${S.body}</div>
<table class="widget-table" data-h="table"><thead><tr>${each(S.columns, c => `<th>${c}</th>`)}</tr></thead><tbody>${each(S.rows, r => `<tr>${each(r, c => `<td>${c}</td>`)}</tr>`)}</tbody></table></div></div></div>`;
}

function sheet() {
  const q = S.sheet;
  return `<div class="wm-window focused win" data-h="win" style="position:fixed"><div class="wm-body ours-sheet">
<div class="ours-row">${btn("btn-primary", "Primary", " primary")}${btn("btn-secondary", "Default")}${btn("btn-disabled", "Disabled", " primary", "disabled")}</div>
<div class="ours-row">${sw("switch", "On", true)}${sw("switch-off", "Off", false)}${sw("switch-disabled", "Disabled", false, true)}</div>
${field("input", "Text", `value="${S.field.value}"`)}${field("search", "Placeholder", `placeholder="${q.placeholder}"`)}${field("input-disabled", "Disabled", `value="${S.field.value}" disabled`)}
<label class="ours-field"><span class="widget-text">Notes</span><textarea class="widget-textarea" data-h="textarea" placeholder="${q.placeholder}" rows="3"></textarea></label>
<div class="ours-row">${cb("checkbox", "Checked", true)}${cb("checkbox-off", "Unchecked", false)}${cb("checkbox-disabled", "Disabled", false, true)}</div>
<div class="widget-radio-group" style="display:flex;flex-direction:row;gap:16px" data-h="radio" role="radiogroup">${each(q.radio, (r, i) => `<div class="widget-radio-option${i === 0 ? " checked" : ""}"${S.roles.items ? item("radio", "aria-checked", i === 0, "select_radio_" + i) : ""}><div class="radio-mark">${i === 0 ? '<div class="radio-dot"></div>' : ""}</div><span>${r}</span></div>`)}</div>
<select class="widget-dropdown" data-h="select">${each(q.select, o => `<option>${o}</option>`)}</select>
<div class="widget-progress" data-h="progress"><div class="progress-track"><div class="progress-bar" style="width:${q.progress}%"></div></div><span class="progress-label">${q.progress}%</span></div>
<div class="ours-row">${each(q.badges, (b, i) => `<span class="widget-status-chip ${["success", "warning", "info"][i]}">${b}</span>`)}</div>${tabs()}</div></div>`;
}

// Page behaviour: what a Simple server render would patch in after each event.
function wire(S) {
  const q = h => document.querySelector(`[data-h=${h}]`);
  const add = html => { const d = document.createElement("div"); d.innerHTML = html; const n = d.firstElementChild; document.getElementById("wm-desktop").appendChild(n); window.dispatchEvent(new Event("simple-render")); return n; };
  // One item of a group becomes the selected one, and its Tab stop.
  const choose = (el, all, cls, state) => { for (const t of all) { const on = t === el; t.classList.toggle(cls, on); if (t.hasAttribute("role")) { t.setAttribute(state, String(on)); t.tabIndex = on ? 0 : -1; } } };
  document.addEventListener("click", e => {
    const option = e.target.closest(".list-item, .widget-radio-option");
    if (option) {
      const radio = option.classList.contains("widget-radio-option");
      choose(option, option.parentElement.children, radio ? "checked" : "selected", radio ? "aria-checked" : "aria-selected");
      if (!radio && S.roles.listPrefix) for (const t of option.parentElement.children) t.textContent = (t === option ? "\u25b8 " : "") + t.textContent.replace(/^\u25b8 /, "");
      if (radio) for (const t of option.parentElement.children) t.querySelector(".radio-mark").innerHTML = t === option ? '<div class="radio-dot"></div>' : "";
    }
    const h = e.target.closest("[data-h]");
    if (!h) return;
    const id = h.getAttribute("data-h");
    const toggled = h.classList.contains("widget-switch") ? "switch-on" : h.classList.contains("widget-checkbox") ? "checked" : "";
    if (toggled && !h.classList.contains("disabled")) {
      const on = h.classList.toggle(toggled);
      if (h.hasAttribute("role")) h.setAttribute("aria-checked", String(on));
      if (toggled === "checked") h.querySelector(".check-box").textContent = on ? "\u2713" : "";
    }
    if (/^tab\d$/.test(id) && h.getAttribute("aria-disabled") !== "true") { choose(h, h.parentElement.querySelectorAll(".tab-item"), "active", "aria-selected"); window.dispatchEvent(new Event("simple-render")); }
    if (id === "menu-trigger") { const r = h.getBoundingClientRect(); add(`<div class="widget-context-menu" data-h="menu"${S.roles && S.roles.items ? ' role="menu"' : ""} style="position:fixed;left:${r.left}px;top:${r.bottom + 4}px;min-width:200px;z-index:41">${S.menu.map((m, i) => `<div class="context-item"${S.roles && S.roles.items ? ' role="menuitem" data-action="menu_' + i + '" tabindex="' + (i ? -1 : 0) + '"' : ""}>${m}</div>`).join("")}</div>`); }
    if (id === "dialog-trigger") add(`<div class="widget-dialog-overlay"><div class="widget-dialog" data-h="dialog"><div class="dialog-title">${S.dialog.title}</div><div class="dialog-content"><p>${S.dialog.body}</p><div style="display:flex;gap:10px;justify-content:flex-end"><button type="button" class="widget-button">${S.dialog.cancel}</button><button type="button" class="widget-button primary">${S.dialog.ok}</button></div></div></div></div>`);
    if (id === "toast-trigger") add(`<div class="widget-toast success" data-h="toast" style="position:fixed;right:32px;bottom:32px;z-index:40"><div><strong>${S.toast.title}</strong><div>${S.toast.body}</div></div></div>`);
  });
  // The third tab as the renderer writes a disabled one.
  const off = location.search.includes("disabledtab") && q("tab2");
  if (off && off.hasAttribute("role")) { off.setAttribute("aria-disabled", "true"); off.tabIndex = -1; off.removeAttribute("data-action"); }
  window.dispatchEvent(new Event("simple-render"));
  window.__ready = true;
}

module.exports = { layout, app, sheet, wire };
