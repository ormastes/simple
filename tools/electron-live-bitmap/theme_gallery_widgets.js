"use strict";
// Node mirror of the widget markup in src/app/ui.render/html_widgets.spl, used
// only while `simple run` cannot render widgets (init_state fails in
// common/ui/widget_store_ops.spl:270). CSS still comes from Simple. Only the
// widget kinds and props used by the theme gallery are covered; an unknown kind
// is an error. Run the runner with --simple-body to use the Simple renderer.

const { resolveShowcaseImageSrc } = require("../theme-four-config/showcase_shell.js");

function parseSdn(source) {
  const rootNode = {};
  const stack = [{ indent: -1, obj: rootNode }];
  for (const line of source.split(/\r?\n/)) {
    const m = line.match(/^( *)([^#\s][^:]*):(?:\s+(.*))?$/);
    if (!m) continue;
    const indent = m[1].length;
    while (stack[stack.length - 1].indent >= indent) stack.pop();
    const parent = stack[stack.length - 1].obj;
    if (m[3] === undefined || m[3] === "") {
      const child = {};
      parent[m[2]] = child;
      stack.push({ indent, obj: child });
    } else {
      parent[m[2]] = m[3].trim().replace(/^"([\s\S]*)"$/, "$1");
    }
  }
  return rootNode;
}

const prop = (n, k) => (typeof n[k] === "string" ? n[k] : "");
// html_icon: a name becomes an element the theme draws, anything else is text.
const icon = v => (/^[a-z][a-z0-9_-]+$/.test(v) ? `<span class="icon icon-${v}" data-icon="${v}" aria-hidden="true"></span>` : esc(v));
// The rest of a rail entry after its data-action: a picture also carries the name (render_html_utility_rail).
const railEntry = (name, label) => {
  const shown = name ? icon(name) : label;
  return label && shown.startsWith('<span class="icon ') ? ` role="button" aria-label="${label}">${shown}<span class="rail-label" hidden>${label}</span>` : `>${shown}`;
};
const kidsOf = n => Object.values(n.children || n.items || {});
// A node without an id gets its path (build_widget_node in common/ui/parse/sdn_tree.spl).
const named = (n, at) => {
  const kids = n.children ? "children" : "items";
  const inner = Object.entries(n[kids] || {}).map(([key, v]) => [key, named(v, `${at}_${kids}_${key}`)]);
  return { ...n, id: n.id || at, [kids]: Object.fromEntries(inner) };
};
const int = (s, d) => (/^-?\d+$/.test(s) ? Number(s) : d);
const esc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;").replace(/'/g, "&#39;");

function renderTree(root, app) {
  const all = n => kidsOf(n).map(render).join("");
  const map = (n, f) => kidsOf(n).map(f).join("");

  function treeNode(n) {
    const kids = kidsOf(n);
    const open = prop(n, "expanded") === "true";
    const cls = kids.length ? (open ? " expanded" : " collapsed") : " leaf";
    const toggle = kids.length ? `<span class="tree-toggle" id="ui_action_toggle_${n.id}" data-action="toggle_${n.id}">${open ? "\u25bc" : "\u25b6"}</span>` : "";
    const sub = kids.length && open ? `<ul>${kids.map(treeNode).join("")}</ul>` : "";
    return `<li class="tree-node${cls}">${toggle}<span class="tree-label">${prop(n, "label")}</span>${sub}</li>`;
  }

  function box(n, dir, hidden) {
    let style = `display: flex; flex-direction: ${dir}; gap: 12px; min-width: 0; min-height: 0;`;
    if (hidden) style += " overflow: hidden;";
    style += ` flex: ${prop(n, "flex") || "1"};`;
    return `<div class="layout-${dir === "row" ? "hbox" : "vbox"}" id="${n.id}" style="${style}">${all(n)}</div>`;
  }

  function items(n, activeKey, dflt, f) {
    const active = int(prop(n, activeKey), dflt);
    return map(n, (c, i) => f(c, i, i === active));
  }

  function render(n) {
    const id = n.id;
    const p = k => prop(n, k);
    const disabled = p("disabled") === "true" ? " disabled" : "";
    const field = () => ` value="${esc(p("value"))}" placeholder="${esc(p("placeholder"))}" data-target-id="${id}"`;
    switch (p("type")) {
      case "vbox": return box(n, "column", id === "root");
      case "hbox": return box(n, "row", !["", "none"].includes(p("flex")) || id === "main_hbox");
      case "panel": {
        const title = esc(p("title"));
        return `<div class="widget-panel layout-vbox" id="${id}" style="gap: 12px; min-width: 0; min-height: 0; flex: 1;">${title ? `<div class="panel-title">${title}</div>` : ""}<div class="panel-content">${all(n)}</div></div>`;
      }
      case "text": case "label": return `<div class="widget-text" id="${esc(id)}">${esc(p("content") || p("label"))}</div>`;
      case "heading": {
        const tag = { 1: "h1", 3: "h3" }[p("level")] || "h2";
        return `<${tag} class="widget-heading" id="${id}">${p("content") || p("label")}</${tag}>`;
      }
      case "list": return `<ul class="widget-list" id="${id}">${items(n, "selected_index", -1, (c, i, on) => `<li class="list-item${on ? " selected" : ""}" id="ui_action_select_${id}_${i}" data-index="${i}" data-action="select_${id}_${i}">${on ? '<span class="list-marker" aria-hidden="true">\u25b8 </span>' : ""}${prop(c, "label")}</li>`)}</ul>`;
      case "table": {
        const head = p("headers").split("|").map((h, i) => `<th id="ui_action_sort_col_${i}" data-action="sort_col_${i}">${h}</th>`).join("");
        const body = map(n, c => `<tr>${prop(c, "label").split("|").map(v => `<td>${v}</td>`).join("")}</tr>`);
        return `<input class="table-filter" placeholder="Filter..." data-action="filter_${id}" /><table class="widget-table" id="${id}"><thead><tr>${head}</tr></thead><tbody>${body}</tbody></table>`;
      }
      case "progress": {
        const label = p("label") ? `<div class="widget-text" style="font-size:12px;margin-bottom:4px;">${p("label")}</div>` : "";
        const v = p("value") || "0";
        return `${label}<div class="widget-progress" id="${id}"><div class="progress-track"><div class="progress-bar" style="width: ${v}%"></div></div><span class="progress-label">${v}%</span></div>`;
      }
      case "menubar": return `<div class="widget-menubar" id="${id}">${map(n, c => {
        if (prop(c, "is_separator") === "true") return `<span class="menu-separator">|</span>`;
        if (prop(c, "has_submenu") !== "true") return `<span class="menu-item">${prop(c, "label")}</span>`;
        const sub = map(c, s => prop(s, "is_separator") === "true" ? `<div class="menu-separator"></div>` : `<div class="submenu-item" data-action="${prop(s, "action")}">${prop(s, "label")}</div>`);
        return `<div class="menu-item has-submenu">${prop(c, "label")}<div class="menu-submenu">${sub}</div></div>`;
      })}</div>`;
      case "statusbar": {
        const expand = s => s.split("{app.mode}").join("NORMAL").split("{app.title}").join(app.title || "");
        return `<div class="widget-statusbar" id="${id}"><span class="status-left">${expand(p("left"))}</span><span class="status-right">${expand(p("right"))}</span></div>`;
      }
      case "input": return `<input class="widget-input" id="${id}"${field()}${disabled} />`;
      case "textfield": return `<input type="text" class="widget-textfield" id="${id}"${field()}${disabled} />`;
      case "textarea": return `<textarea class="widget-textarea" id="${id}" placeholder="${esc(p("placeholder"))}" data-target-id="${id}" rows="${p("rows") || "4"}"${disabled}>${esc(p("value"))}</textarea>`;
      case "tabs": return `<div class="widget-tabs" id="${id}">${items(n, "active_index", 0, (c, i, on) => `<span class="tab-item${on ? " active" : ""}" id="ui_action_tab_${id}_${i}" data-index="${i}" data-action="tab_${id}_${i}">${prop(c, "label")}</span>`)}</div>`;
      case "button": return `<button type="button" class="widget-button${["primary", "danger"].includes(p("variant")) ? " " + p("variant") : ""}" id="${esc(id)}" data-action="${esc(p("action"))}"${disabled}>${esc(p("label"))}</button>`;
      case "checkbox": {
        const on = p("checked") === "true";
        return `<div class="widget-checkbox${on ? " checked" : ""}${disabled}" id="${id}" data-action="toggle_${id}"><div class="check-box">${on ? "\u2713" : ""}</div><span>${p("label")}</span></div>`;
      }
      case "radio": return `<div class="widget-radio-group" id="${id}" role="radiogroup">${items(n, "selected_index", 0, (c, i, on) => `<div class="widget-radio-option${on ? " checked" : ""}" id="${c.id}" data-action="select_${id}_${i}"><div class="radio-mark">${on ? `<div class="radio-dot"></div>` : ""}</div><span>${prop(c, "label")}</span></div>`)}</div>`;
      case "dropdown": return `<select class="widget-dropdown" id="${id}"${disabled}>${items(n, "selected_index", 0, (c, i, on) => `<option${on ? " selected" : ""}>${prop(c, "label")}</option>`)}</select>`;
      case "image": {
        const resolved = resolveShowcaseImageSrc(p("src"));
        const isLogo = resolved.startsWith("data:image/svg+xml");
        const sizeAttr = isLogo ? ' width="56" height="56"' : "";
        return `<img class="widget-image" id="${id}" src="${esc(resolved)}" alt="${esc(p("alt"))}"${sizeAttr} />`;
      }
      case "divider": return `<hr class="widget-divider" id="${id}" />`;
      case "dialog": return `<div class="widget-dialog-overlay"><div class="widget-dialog" id="${id}"><div class="dialog-title">${p("title")}</div><div class="dialog-content">${all(n)}</div></div></div>`;
      case "tooltip": return `<div class="widget-tooltip" id="${id}" data-target="${p("target")}"><span class="tooltip-trigger">[?]</span><span class="tooltip-content">${p("content")}</span></div>`;
      case "tree": return `<div class="widget-tree" id="${id}"><ul class="tree-root">${map(n, treeNode)}</ul></div>`;
      case "scroll": {
        const max = int(p("max_height"), 0);
        const px = max <= 40 ? max * 22 : max;
        const style = max > 0 ? `max-height:${px}px; height:${px}px; overflow: hidden; overflow-y: auto; flex-shrink: 0;` : "overflow: hidden; overflow-y: auto; flex-shrink: 0;";
        return `<div class="widget-scroll" id="${id}" data-scroll-offset="0" style="${style}">${all(n)}</div>`;
      }
      case "navigation_bar": return `<nav class="widget-navigation-bar" id="${id}"><div class="nav-left"></div><div class="nav-title">${p("title")}</div><div class="nav-right"></div></nav>`;
      case "tab_bar": return `<div class="widget-tab-bar" id="${id}">${items(n, "active_index", 0, (c, i, on) => {
        const badge = prop(c, "badge") && prop(c, "badge") !== "0" ? `<span class="tab-bar-badge">${prop(c, "badge")}</span>` : "";
        return `<div class="tab-bar-item${on ? " tab-bar-item-active" : ""}" data-action="tab_${id}_${i}"><span class="tab-bar-icon">${icon(prop(c, "icon"))}${badge}</span><span class="tab-bar-label">${prop(c, "label")}</span></div>`;
      })}</div>`;
      case "card": {
        const header = p("title") ? `<div class="card-header"><div class="card-title">${p("title")}</div></div>` : "";
        return `<div class="widget-card" id="${id}">${header}<div class="card-content">${all(n)}</div></div>`;
      }
      case "switch": return `<div class="widget-switch${p("on") === "true" ? " switch-on" : ""}${disabled}" id="${id}" data-action="${p("action")}"><span class="switch-label">${p("label")}</span><div class="switch-track"><div class="switch-thumb"></div></div></div>`;
      case "segmented_control": return `<div class="widget-segmented-control" id="${id}">${items(n, "active_index", 0, (c, i, on) => `<div class="segment-item${on ? " segment-active" : ""}" data-action="segment_${id}_${i}">${prop(c, "label")}</div>`)}</div>`;
      case "search_bar": return `<div class="widget-search-bar" id="${id}"><span class="search-icon">\u{1F50D}</span><input class="search-input" type="text" placeholder="${esc(p("placeholder"))}" value="${esc(p("value"))}" data-action="change_${id}" /></div>`;
      case "glass_title_bar": return `<div class="widget-glass-title-bar" id="${id}"><div class="titlebar-title">${p("title")}</div>${all(n)}</div>`;
      case "sidebar": return `<div class="widget-sidebar" id="${id}">${all(n)}</div>`;
      case "command_bar": return `<div class="widget-command-bar" id="${id}">${all(n)}</div>`;
      case "workspace_tabs": return `<div class="widget-workspace-tabs" id="${id}">${items(n, "active_index", 0, (c, i, on) => `<div class="ws-tab${on ? " active" : ""}" data-action="ws_tab_${id}_${i}">${prop(c, "label")}</div>`)}</div>`;
      case "command_palette": return `<div class="widget-command-palette" id="${id}"><input class="palette-input" placeholder="${esc(p("placeholder"))}" data-action="palette_input_${id}" /><div class="palette-results">${map(n, c => `<div class="palette-item" data-action="${prop(c, "action")}">${prop(c, "label")}</div>`)}</div></div>`;
      case "toast": return `<div class="widget-toast${p("status") ? " " + p("status") : ""}" id="${id}">${p("message") || p("label")}</div>`;
      case "sheet_modal": return `<div class="widget-sheet-modal" id="${id}"><div class="sheet-handle"></div><div class="sheet-title">${p("title")}</div><div class="sheet-content">${all(n)}</div></div>`;
      case "context_menu": return `<div class="widget-context-menu" id="${id}">${map(n, c => `<div class="context-item" data-action="${prop(c, "action")}">${prop(c, "label")}</div>`)}</div>`;
      case "inspector": return `<div class="widget-inspector" id="${id}">${p("title") ? `<div class="inspector-title">${p("title")}</div>` : ""}<div class="inspector-content">${all(n)}</div></div>`;
      case "utility_rail": return `<div class="widget-utility-rail" id="${id}">${items(n, "active_index", -1, (c, i, on) => `<div class="rail-icon${on ? " active" : ""}" data-action="rail_${id}_${i}"${railEntry(prop(c, "icon"), esc(prop(c, "label")))}</div>`)}</div>`;
      case "status_chip": return `<span class="widget-status-chip${p("status") ? " " + p("status") : ""}" id="${id}">${p("label")}</span>`;
      case "selection_pill": return `<div class="widget-selection-pill" id="${id}">${items(n, "selected_index", 0, (c, i, on) => `<div class="pill-item${on ? " active" : ""}" data-action="pill_${id}_${i}">${prop(c, "label")}</div>`)}</div>`;
      case "empty_state": return `<div class="widget-empty-state" id="${id}">${p("icon") ? `<div class="empty-icon">${icon(p("icon"))}</div>` : ""}<div class="empty-title">${p("title")}</div>${p("subtitle") ? `<div class="empty-subtitle">${p("subtitle")}</div>` : ""}</div>`;
      default: throw new Error(`unsupported widget type '${p("type")}' for ${id}`);
    }
  }
  // The first focusable node, the root layout, starts focused.
  return render(named(root, "layout")).replace(/^<div class="layout-(\w+)"/, '<div class="layout-$1 focused"');
}

// Same document shell as web_render_full_html (common/ui/web_render_api.spl).
function pageHtml(sdnSource, css) {
  const doc = parseSdn(sdnSource);
  const body = renderTree(doc.layout, doc.app || {});
  return `<!DOCTYPE html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover"><style>${css}</style></head><body><div id="app">${body}</div></body></html>`;
}

module.exports = { parseSdn, renderTree, pageHtml };
