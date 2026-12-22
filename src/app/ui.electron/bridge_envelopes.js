function commonInputEnvelope(eventType, fields = {}) {
    return {
        type: 'input',
        target: 'electron',
        surface_id: fields.surface_id || 'main',
        event_type: eventType,
        target_id: fields.target_id || '',
        key: fields.key || '',
        value: fields.value || '',
        x: Number(fields.x || 0),
        y: Number(fields.y || 0),
        dx: Number(fields.dx || 0),
        dy: Number(fields.dy || 0),
        button: fields.button || ''
    };
}

function renderEnvelopeMetadata(msg) {
    return {
        target: msg.target || 'electron',
        surface_id: msg.surface_id || 'main',
        width: Number(msg.width || 0),
        height: Number(msg.height || 0)
    };
}

// Root attributes a render may set: what wm_root_data_attrs (ui.web/html.spl)
// emits plus the documentElement.dataset.wm* names wm.js writes.
const ROOT_ATTR_NAMES = [
    'theme', 'motion', 'animation-style', 'transparency', 'energy', 'feedback',
    'contrast', 'density', 'wallpaper', 'backdrop-motion', 'backdrop-intensity',
    'dock-magnification', 'dock-visibility', 'surface-depth', 'traffic-side',
    'chrome-verbosity', 'window-transition', 'accent', 'focus-mode', 'quiet-mode',
    'icon-mask', 'corner-radius', 'workspace',
    // Theme tiers of doc/05_design/theme_pro_four_config.md section 3.4.
    'fx', 'motion-driver'
].map(name => 'data-wm-' + name);

function parseRootAttrs(rootAttrs) {
    const attrs = {};
    const pattern = /([^\s"'<>\/=]+)(?:\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+)))?/g;
    for (const match of String(rootAttrs || '').matchAll(pattern)) {
        const name = match[1].toLowerCase();
        if (ROOT_ATTR_NAMES.includes(name)) {
            attrs[name] = match[2] ?? match[3] ?? match[4] ?? '';
        }
    }
    return attrs;
}

// Runs inside the page (embedded with toString), so it must stay self-contained.
function simpleDomRuntime() {
    var KEY_ATTRS = ['id', 'data-target-id', 'data-widget-id', 'data-id', 'data-key', 'data-action', 'data-index'];
    var appliedRootAttrs = [];
    var colorProbe = null;

    // Nodes added by page code (not the server) are never touched by a morph.
    function owned(node) {
        return node.nodeType === 1 && node.hasAttribute('data-simple-owned');
    }

    function matchKey(node) {
        if (node.nodeType !== 1) return node.nodeName;
        for (var i = 0; i < KEY_ATTRS.length; i++) {
            var value = node.getAttribute(KEY_ATTRS[i]);
            if (value) return node.nodeName + '|' + KEY_ATTRS[i] + '=' + value;
        }
        return node.nodeName;
    }

    function skipOwned(node) {
        while (node && owned(node)) node = node.nextSibling;
        return node;
    }

    // moveBefore (Chromium 133+) keeps focus and running animations; plain
    // re-insertion restarts them and remains the fallback.
    function place(parent, node, before) {
        if (node.parentNode === parent && parent.isConnected && typeof parent.moveBefore === 'function') {
            parent.moveBefore(node, before);
        } else {
            parent.insertBefore(node, before);
        }
    }

    function morphChildren(current, next) {
        var queues = new Map();
        Array.from(current.childNodes).forEach(function(node) {
            if (owned(node)) return;
            var key = matchKey(node);
            if (!queues.has(key)) queues.set(key, []);
            queues.get(key).push(node);
        });
        var plan = Array.from(next.childNodes).map(function(node) {
            var queue = queues.get(matchKey(node));
            return { node: node, old: queue && queue.length ? queue.shift() : null };
        });
        queues.forEach(function(queue) {
            queue.forEach(function(node) { current.removeChild(node); });
        });
        var cursor = skipOwned(current.firstChild);
        plan.forEach(function(step) {
            var target = step.old || step.node;
            // Re-inserting a node drops focus and restarts its animations, so
            // move the siblings around the focused subtree instead.
            var focused = document.activeElement;
            if (step.old && focused && target.nodeType === 1 && target.contains(focused)) {
                while (cursor && cursor !== target) {
                    var skipped = cursor;
                    cursor = skipOwned(cursor.nextSibling);
                    place(current, skipped, target.nextSibling);
                }
            }
            if (target === cursor) {
                cursor = skipOwned(cursor.nextSibling);
            } else {
                place(current, target, cursor);
            }
            if (step.old) morphNode(step.old, step.node);
        });
    }

    function selectedMarkup(select) {
        return Array.from(select.options || []).map(function(option) {
            return option.hasAttribute('selected') ? '1' : '0';
        }).join('');
    }

    // Form properties are written only when the server's markup for them
    // changed, so an unrelated re-render does not discard what the user typed.
    function morphNode(current, next) {
        if (current.nodeType !== 1) {
            if (current.nodeValue !== next.nodeValue) current.nodeValue = next.nodeValue;
            return;
        }
        var tag = current.nodeName;
        var oldValue = tag === 'INPUT' ? current.getAttribute('value') : null;
        var oldChecked = tag === 'INPUT' && current.hasAttribute('checked');
        var oldSelected = tag === 'SELECT' ? selectedMarkup(current) : '';
        Array.from(current.attributes).forEach(function(attr) {
            if (!next.hasAttribute(attr.name)) current.removeAttribute(attr.name);
        });
        Array.from(next.attributes).forEach(function(attr) {
            if (current.getAttribute(attr.name) === attr.value) return;
            if (attr.namespaceURI) current.setAttributeNS(attr.namespaceURI, attr.name, attr.value);
            else current.setAttribute(attr.name, attr.value);
        });
        if (tag === 'TEXTAREA') {
            if (current.textContent !== next.textContent) {
                current.textContent = next.textContent;
                setValue(current, next.textContent);
            }
            return;
        }
        morphChildren(current, next);
        if (tag === 'INPUT') {
            var type = (next.getAttribute('type') || '').toLowerCase();
            if (type === 'checkbox' || type === 'radio') {
                if (oldChecked !== next.hasAttribute('checked')) current.checked = next.hasAttribute('checked');
            } else if (type !== 'file' && oldValue !== next.getAttribute('value')) {
                setValue(current, next.getAttribute('value') || '');
            }
        } else if (tag === 'SELECT' && oldSelected !== selectedMarkup(next)) {
            current.selectedIndex = next.selectedIndex;
        }
    }

    // The server stays authoritative for values; keep the caret where it was.
    function setValue(el, value) {
        if (el.value === value) return;
        var start = el === document.activeElement ? el.selectionStart : null;
        var end = start === null || start === undefined ? null : el.selectionEnd;
        el.value = value;
        if (end !== null) el.setSelectionRange(start, end);
    }

    return {
        morphHtml: function(el, html) {
            // Nothing to preserve in an empty container.
            if (!el.firstChild) {
                el.innerHTML = html;
                return;
            }
            var template = document.createElement('template');
            template.innerHTML = html;
            morphChildren(el, template.content);
        },
        // attrs replaces what earlier renders applied; {} clears.
        applyRootAttrs: function(attrs) {
            var root = document.documentElement;
            appliedRootAttrs.forEach(function(name) {
                if (!Object.prototype.hasOwnProperty.call(attrs, name)) root.removeAttribute(name);
            });
            appliedRootAttrs = Object.keys(attrs);
            appliedRootAttrs.forEach(function(name) {
                if (root.getAttribute(name) !== attrs[name]) root.setAttribute(name, attrs[name]);
            });
        },
        // Computed theme background/foreground, for the native window chrome.
        themeColors: function() {
            if (typeof getComputedStyle !== 'function') return null;
            var dark = !!(window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches);
            if (!colorProbe || !colorProbe.parentNode) {
                colorProbe = document.createElement('span');
                colorProbe.setAttribute('data-simple-owned', '');
                colorProbe.style.display = 'none';
                document.body.appendChild(colorProbe);
            }
            colorProbe.style.backgroundColor = 'var(--wm-bg, var(--app-bg, var(--ui-bg, ' + (dark ? '#1e1e1e' : '#f5f5f5') + ')))';
            colorProbe.style.color = 'var(--wm-fg, var(--ui-fg, ' + (dark ? '#f5f5f5' : '#1e1e1e') + '))';
            var computed = getComputedStyle(colorProbe);
            return { background: computed.backgroundColor, foreground: computed.color, dark: dark };
        }
    };
}

function simpleDomInstallScript() {
    return `window.__simpleDom = window.__simpleDom || (${simpleDomRuntime.toString()})();\n`;
}

// Window chrome colours used before a theme is known.
function neutralColors(dark) {
    return dark
        ? { background: '#1e1e1e', foreground: '#f5f5f5' }
        : { background: '#f5f5f5', foreground: '#1e1e1e' };
}

// Opaque rgb()/rgba() computed colour to #rrggbb; '' for anything else.
function cssColorToHex(color) {
    const match = /^rgba?\(\s*(\d+)[,\s]+(\d+)[,\s]+(\d+)(?:\s*[,/]\s*([\d.]+))?\s*\)$/.exec(String(color || ''));
    if (!match || (match[4] !== undefined && Number(match[4]) < 1)) return '';
    return '#' + match.slice(1, 4).map(part => Number(part).toString(16).padStart(2, '0')).join('');
}

function renderEnvelopeScript(msg) {
    const metadata = renderEnvelopeMetadata(msg);
    const bodyHtml = msg.body_html || msg.html || '';
    const css = msg.css || '';
    // Omitted root_attrs preserves the current ones; an empty string clears.
    const applyRootAttrs = typeof msg.root_attrs === 'string'
        ? `window.__simpleDom.applyRootAttrs(${JSON.stringify(parseRootAttrs(msg.root_attrs))});`
        : '';
    return `
        ${simpleDomInstallScript()}
        ${applyRootAttrs}
        window.__SIMPLE_WEB_RENDER_ENVELOPE__ = ${JSON.stringify(metadata)};
        (function() {
            var cssText = ${JSON.stringify(css)};
            if (cssText) {
                var styleEl = document.getElementById('simple-server-css');
                if (!styleEl) {
                    styleEl = document.createElement('style');
                    styleEl.id = 'simple-server-css';
                    document.head.appendChild(styleEl);
                }
                if (styleEl.textContent !== cssText) {
                    styleEl.textContent = cssText;
                }
            }
            var el = document.getElementById('app');
            if (!el) {
                document.body.innerHTML = '<div id="app"></div>';
                el = document.getElementById('app');
            }
            var activeEl = document.activeElement;
            var activeId = (activeEl && activeEl.id) ? activeEl.id : '';
            var activeSelStart = null;
            var activeSelEnd = null;
            if (activeEl && (activeEl.tagName === 'INPUT' || activeEl.tagName === 'TEXTAREA')) {
                try {
                    if (typeof activeEl.selectionStart === 'number') activeSelStart = activeEl.selectionStart;
                    if (typeof activeEl.selectionEnd === 'number') activeSelEnd = activeEl.selectionEnd;
                } catch (_e) {}
            }
            var winScrollX = typeof window.scrollX === 'number' ? window.scrollX : 0;
            var winScrollY = typeof window.scrollY === 'number' ? window.scrollY : 0;
            var appScrollTop = el.scrollTop || 0;
            var scrollById = {};
            if (el.querySelectorAll) {
                var scrollNodes = el.querySelectorAll('[id]');
                for (var si = 0; si < scrollNodes.length; si++) {
                    var sn = scrollNodes[si];
                    if (sn && sn.id && sn.scrollTop) {
                        scrollById[sn.id] = { node: sn, top: sn.scrollTop };
                    }
                }
            }
            window.__simpleDom.morphHtml(el, ${JSON.stringify(bodyHtml)});
            if (appScrollTop) {
                el.scrollTop = appScrollTop;
            }
            var scrollIds = Object.keys(scrollById);
            for (var sj = 0; sj < scrollIds.length; sj++) {
                var sid = scrollIds[sj];
                var restoredScroll = document.getElementById(sid);
                if (restoredScroll && restoredScroll !== scrollById[sid].node) {
                    restoredScroll.scrollTop = scrollById[sid].top;
                }
            }
            if (typeof window.scrollTo === 'function' && (winScrollX || winScrollY)) {
                window.scrollTo(winScrollX, winScrollY);
            }
            if (activeId) {
                var restoredFocus = document.getElementById(activeId);
                if (restoredFocus && restoredFocus !== activeEl && typeof restoredFocus.focus === 'function') {
                    restoredFocus.focus();
                    if ((restoredFocus.tagName === 'INPUT' || restoredFocus.tagName === 'TEXTAREA') &&
                        activeSelStart !== null && typeof restoredFocus.setSelectionRange === 'function') {
                        try {
                            restoredFocus.setSelectionRange(activeSelStart, activeSelEnd !== null ? activeSelEnd : activeSelStart);
                        } catch (_e2) {}
                    }
                }
            }
        })();
        window.dispatchEvent(new CustomEvent('simple-render', {
            detail: { html: ${JSON.stringify(bodyHtml)}, envelope: window.__SIMPLE_WEB_RENDER_ENVELOPE__ }
        }));
        window.__simpleDom.themeColors();
    `;
}

module.exports = {
    ROOT_ATTR_NAMES,
    commonInputEnvelope,
    cssColorToHex,
    neutralColors,
    parseRootAttrs,
    renderEnvelopeMetadata,
    renderEnvelopeScript,
    simpleDomInstallScript
};
