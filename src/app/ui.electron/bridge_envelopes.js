// The helper of the web window manager: one behaviour for every element that leaves.
const { simpleElementLifecycle } = require('../ui.web/wm.js');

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
function simpleDomRuntime(lifecycle) {
    // Identity: two nodes with different values are different elements.
    var ID_ATTRS = ['id', 'data-target-id', 'data-widget-id', 'data-id', 'data-key'];
    // State that tells siblings apart in a reorder but may change on one element
    // (a play button becomes a pause button).
    var HINT_ATTRS = ['data-action', 'data-index'];
    var appliedRootAttrs = [];
    var colorProbe = null;

    // ---- The user's text against the server's value ----
    // The server answers every keystroke with a render, later than the user types.
    // Rule, for inputs, textareas and contenteditable hosts:
    //  1. Only a value whose markup changed is looked at; a render that repeats
    //     the last value says nothing about the field.
    //  2. While an IME composition runs in the field, nothing in it is touched. The
    //     newest render waits for the end of the composition and is then judged.
    //  3. A field without focus takes the server's value.
    //  4. A focused field ignores a value the user typed and the server had not
    //     answered yet: that is a late echo. The echo acknowledges it and all that
    //     was typed before it. It is remembered as held and, if the field still
    //     differs, applied by the first render after the field lost focus.
    //  5. Any other value is the server's own decision (reformatted, cleared, undone)
    //     and wins, with the caret kept at its offset.
    // Protocol limit: renders carry no input sequence number, so a server change
    // that equals an unanswered keystroke is taken for its echo until rule 4 ends.
    var MAX_TYPED = 256;
    var edits = new WeakMap(); // field -> { typed, held, html }
    var composing = null;      // field with a running composition
    var waiting = null;        // { field, next, detail }: the render held by rule 2
    var detail = null;         // event detail of the render being applied

    function editOf(field) {
        if (!edits.has(field)) edits.set(field, { typed: [], held: false, html: null });
        return edits.get(field);
    }

    function isTextField(el) {
        return !!el && (el.nodeName === 'TEXTAREA' || el.isContentEditable === true ||
            (el.nodeName === 'INPUT' && !/^(checkbox|radio|file)$/i.test(el.getAttribute('type') || '')));
    }

    function isEditingHost(el) {
        return el.isContentEditable === true && !(el.parentNode && el.parentNode.isContentEditable);
    }

    function isComposing(el) {
        return composing === el && el === document.activeElement;
    }

    function serverWins(field, value) {
        var edit = edits.get(field);
        if (!edit) return true;
        var at = field === document.activeElement ? edit.typed.indexOf(value) : -1;
        edit.held = at >= 0;
        edit.typed = at >= 0 ? edit.typed.slice(at + 1) : [];
        return at < 0;
    }

    // A held value is due once the field has no focus.
    function heldIsDue(field) {
        var edit = edits.get(field);
        return !!edit && edit.held && field !== document.activeElement;
    }

    function bindEdits() {
        document.addEventListener('beforeinput', function(ev) {
            // The last moment at which an editing host still is the server's markup.
            if (ev.target.isContentEditable && editOf(ev.target).html === null) editOf(ev.target).html = ev.target.innerHTML;
        }, true);
        document.addEventListener('input', function(ev) {
            if (!isTextField(ev.target)) return;
            var typed = editOf(ev.target).typed;
            var value = ev.target.isContentEditable ? ev.target.textContent : ev.target.value;
            if (typed[typed.length - 1] !== value) typed.push(value);
            if (typed.length > MAX_TYPED) typed.shift();
        }, true);
        document.addEventListener('compositionstart', function(ev) { composing = ev.target; }, true);
        document.addEventListener('compositionend', function() {
            composing = null;
            // After the browser has finished the commit; the next syllable may have
            // started by then, and the render goes on waiting.
            setTimeout(function() {
                if (!waiting || isComposing(waiting.field)) return;
                var held = waiting;
                waiting = null;
                if (!held.field.isConnected) return;
                morphNode(held.field, held.next);
                window.dispatchEvent(new CustomEvent('simple-render', { detail: held.detail }));
            }, 0);
        }, true);
    }

    // Runs change() and puts the caret of a focused text field back at its offset.
    function keepCaret(field, change) {
        if (field !== document.activeElement) return change();
        if (!field.isContentEditable) {
            var start = field.selectionStart, end = field.selectionEnd, direction = field.selectionDirection;
            change();
            // null: this input type has no text selection.
            if (typeof start === 'number' && (field.selectionStart !== start || field.selectionEnd !== end)) {
                field.setSelectionRange(start, end, direction);
            }
            return;
        }
        var selection = getSelection();
        var offset = function(node, at) {
            if (!node || !field.contains(node)) return null;
            var range = document.createRange();
            range.selectNodeContents(field);
            range.setEnd(node, at);
            return range.toString().length;
        };
        var anchor = offset(selection.anchorNode, selection.anchorOffset);
        var focus = offset(selection.focusNode, selection.focusOffset);
        change();
        if (anchor === null || focus === null) return;
        var point = function(left) {
            var walker = document.createTreeWalker(field, NodeFilter.SHOW_TEXT);
            var last = null;
            while (walker.nextNode()) {
                last = walker.currentNode;
                if (left <= last.length) return [last, left];
                left -= last.length;
            }
            return last ? [last, last.length] : [field, 0];
        };
        var a = point(anchor), f = point(focus);
        selection.setBaseAndExtent(a[0], a[1], f[0], f[1]);
    }

    function morphEditingHost(host, next) {
        var html = next.innerHTML;
        var edit = editOf(host);
        if (edit.html === html && !heldIsDue(host)) return;
        edit.html = html;
        if (serverWins(host, next.textContent)) morphChildren(host, next);
    }

    // Nodes added by page code (not the server), or left to it for their exit, are
    // never touched by a morph.
    function owned(node) {
        return node.nodeType === 1 && node.hasAttribute('data-simple-owned');
    }

    function keyFrom(node, attrs) {
        for (var i = 0; i < attrs.length; i++) {
            var value = node.getAttribute(attrs[i]);
            if (value) return node.nodeName + '|' + attrs[i] + '=' + value;
        }
        return '';
    }

    // Surfaces that come and go over the page; a theme has an exit for them.
    var SURFACES = ['widget-dialog-overlay', 'widget-sheet-overlay', 'widget-dialog', 'widget-sheet-modal', 'widget-toast',
        'widget-context-menu', 'widget-command-palette', 'widget-dropdown-popup'];

    function surfaceOf(node) {
        return node.nodeType === 1 && node.classList && SURFACES.find(function(name) { return node.classList.contains(name); }) || '';
    }

    // Takes a surface out of the page, for the server and for input at once, for the
    // eye when its exit is over. Its layout place is free from now on.
    function leave(node, parent) {
        var popup = surfaceOf(node) ? node : node.nodeType === 1 && node.querySelector('.widget-dropdown-popup');
        if (!popup || lifecycle.motionIsOff() || !popup.getClientRects().length) {
            parent.removeChild(node);
            return;
        }
        if (waiting && popup.contains(waiting.field)) waiting = null;
        var box = popup.getBoundingClientRect();
        var size = [popup.offsetWidth, popup.offsetHeight];
        if (popup !== node) {
            // A popup leaves with its wrapper, which is replaced by the bare select.
            place(parent, popup, node);
            parent.removeChild(node);
        }
        popup.setAttribute('data-simple-owned', '');
        [popup].concat(Array.from(popup.querySelectorAll('[id]'))).forEach(function(el) { el.removeAttribute('id'); });
        if (popup !== node || !/^(fixed|absolute)$/.test(getComputedStyle(popup).position)) {
            var style = popup.style;
            style.position = 'absolute';
            style.boxSizing = 'border-box';
            style.margin = style.left = style.top = '0';
            style.right = style.bottom = 'auto';
            style.width = size[0] + 'px';
            style.height = size[1] + 'px';
            var moved = popup.getBoundingClientRect();
            style.left = box.left - moved.left + 'px';
            style.top = box.top - moved.top + 'px';
        }
        lifecycle.mark(popup, 'closing');
    }

    function matchKey(node) {
        if (node.nodeType !== 1) return node.nodeName;
        var surface = surfaceOf(node);
        return keyFrom(node, ID_ATTRS) || (surface && node.nodeName + '|' + surface) || keyFrom(node, HINT_ATTRS) || node.nodeName;
    }

    function skipOwned(node) {
        while (node && owned(node)) node = node.nextSibling;
        return node;
    }

    function skipOwnedBack(node) {
        while (node && owned(node)) node = node.previousSibling;
        return node;
    }

    // The marker belongs to page code; in server markup it would make a node that
    // no later render can patch or remove.
    function dropMarker(root) {
        root.querySelectorAll('[data-simple-owned]').forEach(function(node) { node.removeAttribute('data-simple-owned'); });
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
        var left = new Set();
        queues.forEach(function(queue) { queue.forEach(function(node) { left.add(node); }); });
        // Second pass: a new element without a match takes the leftover old one that
        // stands in its place, next to the same neighbour.
        plan.forEach(function(step, i) {
            if (step.old || step.node.nodeType !== 1 || keyFrom(step.node, ID_ATTRS)) return;
            var before = i > 0 ? plan[i - 1].old : null;
            var after = i + 1 < plan.length ? plan[i + 1].old : null;
            var candidates = [
                before ? skipOwned(before.nextSibling) : (i === 0 ? skipOwned(current.firstChild) : null),
                after ? skipOwnedBack(after.previousSibling) : (i + 1 === plan.length ? skipOwnedBack(current.lastChild) : null)
            ];
            step.old = candidates.find(function(node) {
                return node && left.has(node) && node.nodeName === step.node.nodeName && !keyFrom(node, ID_ATTRS) &&
                    surfaceOf(node) === surfaceOf(step.node);
            }) || null;
            left.delete(step.old);
        });
        left.forEach(function(node) { leave(node, current); });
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
        if (isComposing(current)) {
            waiting = { field: current, next: next, detail: detail };
            return;
        }
        if (waiting && waiting.field === current) waiting = null;
        if (isTextField(current)) keepCaret(current, function() { patchNode(current, next); });
        else patchNode(current, next);
    }

    function patchNode(current, next) {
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
            var changed = current.textContent !== next.textContent;
            if (changed) current.textContent = next.textContent;
            if (changed || heldIsDue(current)) setValue(current, next.textContent);
            return;
        }
        if (isEditingHost(current)) {
            morphEditingHost(current, next);
            return;
        }
        morphChildren(current, next);
        if (tag === 'INPUT') {
            var type = (next.getAttribute('type') || '').toLowerCase();
            if (type === 'checkbox' || type === 'radio') {
                if (oldChecked !== next.hasAttribute('checked')) current.checked = next.hasAttribute('checked');
            } else if (type !== 'file' && (oldValue !== next.getAttribute('value') || heldIsDue(current))) {
                setValue(current, next.getAttribute('value') || '');
            }
        } else if (tag === 'SELECT' && oldSelected !== selectedMarkup(next)) {
            current.selectedIndex = next.selectedIndex;
        }
    }

    function setValue(field, value) {
        if (serverWins(field, value) && field.value !== value) field.value = value;
    }

    function morphHtml(el, html) {
        // Nothing to preserve in an empty container.
        if (!el.firstChild) {
            el.innerHTML = html;
            dropMarker(el);
            return;
        }
        var template = document.createElement('template');
        template.innerHTML = html;
        dropMarker(template.content);
        morphChildren(el, template.content);
    }

    function byId(el, id) {
        return Array.from(el.querySelectorAll('[id]')).find(function(node) { return node.id === id; }) || null;
    }

    bindEdits();
    return {
        morphHtml: morphHtml,
        // The one render path, for the main view and for every MDI window body:
        // patch, restore what a replaced node lost, then tell the page runtime.
        // beforeEvent (optional) runs once the new markup is in place.
        render: function(el, html, envelope, beforeEvent) {
            var active = document.activeElement;
            var activeId = active && active.id && el.contains(active) ? active.id : '';
            var selection = null;
            if (activeId && (active.tagName === 'INPUT' || active.tagName === 'TEXTAREA') && typeof active.selectionStart === 'number') {
                selection = [active.selectionStart, active.selectionEnd];
            }
            var pageX = window.scrollX, pageY = window.scrollY, ownTop = el.scrollTop;
            var scrolled = Array.from(el.querySelectorAll('[id]')).filter(function(node) { return node.scrollTop; })
                .map(function(node) { return { node: node, id: node.id, top: node.scrollTop }; });
            detail = { html: html, envelope: envelope };
            morphHtml(el, html);
            // Nodes that were kept still have their state; only look for replaced ones.
            scrolled.forEach(function(old) {
                var now = byId(el, old.id);
                if (now && now !== old.node) now.scrollTop = old.top;
            });
            if (ownTop) el.scrollTop = ownTop;
            if (pageX || pageY) window.scrollTo(pageX, pageY);
            var focus = activeId ? byId(el, activeId) : null;
            if (focus && focus !== active) {
                focus.focus();
                if (selection) {
                    // Throws for input types without a text selection.
                    try { focus.setSelectionRange(selection[0], selection[1]); } catch (_e) {}
                }
            }
            if (beforeEvent) beforeEvent();
            window.dispatchEvent(new CustomEvent('simple-render', { detail: detail }));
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
    return `window.__simpleLifecycle = window.__simpleLifecycle || (${simpleElementLifecycle.toString()})();
        window.__simpleDom = window.__simpleDom || (${simpleDomRuntime.toString()})(window.__simpleLifecycle);\n`;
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
            window.__simpleDom.render(el, ${JSON.stringify(bodyHtml)}, window.__SIMPLE_WEB_RENDER_ENVELOPE__);
        })();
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
