const { contextBridge, ipcRenderer } = require('electron');

function sendInput(envelope) {
    ipcRenderer.send('simple-input', envelope);
}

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

function handleFormValueEvent(event) {
    const el = event.target && event.target.closest
        ? event.target.closest('input[id], textarea[id], select[id]')
        : null;
    if (!el || !el.id) {
        return;
    }
    if (el.tagName === 'SELECT') {
        sendInput(commonInputEnvelope('action', { value: 'select_' + el.id + '_' + el.selectedIndex }));
        return;
    }
    sendInput(commonInputEnvelope('input', { target_id: el.id, value: el.value }));
}

// The keyboard for the controls that are no native elements, after the WAI-ARIA
// patterns. The renderer (html_control_attrs and html_item_attrs in
// html_widgets.spl) gives them their role, state and tabindex; an operation
// here ends in click(), so the program gets the same action as from the mouse.
//
// Groups with one Tab stop, and the keys that go back and forward in them.
// Moving selects at once in a tab list and a radio group.
const HORIZONTAL = { ArrowLeft: -1, ArrowRight: 1 };
const VERTICAL = { ArrowUp: -1, ArrowDown: 1 };
const GROUPS = {
    tablist: { item: 'tab', keys: HORIZONTAL, selects: true },
    radiogroup: { item: 'radio', keys: Object.assign({}, HORIZONTAL, VERTICAL), selects: true },
    toolbar: { item: 'button', keys: Object.assign({}, HORIZONTAL, VERTICAL) },
    listbox: { item: 'option', keys: VERTICAL },
    tree: { item: 'treeitem', keys: VERTICAL },
    menu: { item: 'menuitem', keys: VERTICAL },
    menubar: { item: 'menuitem', keys: HORIZONTAL }
};
const GROUP_SELECTOR = Object.keys(GROUPS).map(role => `[role="${role}"]`).join();
const isDisabled = el => el.getAttribute('aria-disabled') === 'true';

function groupOf(el) {
    const role = el && el.getAttribute ? el.getAttribute('role') : '';
    const list = role && el.closest ? el.closest(GROUP_SELECTOR) : null;
    const kind = list && GROUPS[list.getAttribute('role')];
    if (!kind || kind.item !== role) {
        return null;
    }
    const items = Array.from(list.querySelectorAll(`[role="${role}"]`)).filter(e => e.closest(GROUP_SELECTOR) === list);
    return { list, kind, items };
}

// The focused item is the Tab stop of its group, so that Tab leaves the group.
function markStop(el) {
    const group = groupOf(el);
    if (!group || !el.hasAttribute('tabindex')) {
        return;
    }
    for (const item of group.items) {
        if (item.hasAttribute('tabindex')) {
            item.setAttribute('tabindex', item === el ? '0' : '-1');
        }
    }
}

// The first item that is not disabled, from `at` on in the direction `step`,
// around the ends; `at` itself comes last.
function nextItem(items, at, step) {
    for (let n = 1; n <= items.length; n++) {
        const item = items[(((at + n * step) % items.length) + items.length) % items.length];
        if (!isDisabled(item)) {
            return item;
        }
    }
    return null;
}

// The open menu of a menu bar: the bar's item. The class shows it (theme CSS).
let openMenu = null;
const menuOf = item => (item && item.getAttribute('aria-haspopup') === 'true' ? item.querySelector('[role="menu"]') : null);

function showMenu(item) {
    if (openMenu && openMenu !== item) {
        openMenu.classList.remove('open');
        openMenu.removeAttribute('data-simple-class');
        openMenu.setAttribute('aria-expanded', 'false');
    }
    openMenu = item;
    if (item) {
        item.classList.add('open');
        // Kept over a render (patchNode in bridge_envelopes.js).
        item.setAttribute('data-simple-class', 'open');
        item.setAttribute('aria-expanded', 'true');
    }
}

function enterMenu(item, last) {
    const items = Array.from(menuOf(item).querySelectorAll('[role="menuitem"]'));
    showMenu(item);
    const target = last ? nextItem(items, 0, -1) : nextItem(items, -1, 1);
    if (target) {
        target.focus();
    }
}

function handleMenuKey(el, group, key) {
    const inBar = group.list.getAttribute('role') === 'menubar';
    const owner = inBar ? el : group.list.closest('[aria-haspopup="true"]');
    if (!owner) {
        return false;
    }
    if (inBar && menuOf(el) && (key === 'ArrowDown' || key === 'ArrowUp' || key === 'Enter' || key === ' ')) {
        enterMenu(el, key === 'ArrowUp');
        return true;
    }
    if (key === 'Escape' && openMenu === owner) {
        owner.focus();
        showMenu(null);
        return true;
    }
    if (HORIZONTAL[key] && openMenu) {
        const bar = groupOf(owner);
        const next = nextItem(bar.items, bar.items.indexOf(owner), HORIZONTAL[key]);
        if (menuOf(next)) {
            enterMenu(next, false);
        } else if (next) {
            next.focus();
            showMenu(null);
        }
        return true;
    }
    if (!inBar && (key === 'Enter' || key === ' ')) {
        el.click();
        owner.focus();
        showMenu(null);
        return true;
    }
    // A bar item without a menu: the vertical keys mean nothing.
    return inBar && key in VERTICAL;
}

function handleTreeKey(el, key) {
    if (!HORIZONTAL[key]) {
        return false;
    }
    const open = el.getAttribute('aria-expanded');
    if (key === 'ArrowRight' && open === 'true') {
        el.querySelector('[role="treeitem"]')?.focus();
    } else if (open === (key === 'ArrowRight' ? 'false' : 'true')) {
        activate(el);
    } else if (key === 'ArrowLeft') {
        el.parentElement.closest('[role="treeitem"]')?.focus();
    }
    return true;
}

function activate(el) {
    // A tree item itself has no action, its open/close mark has.
    const toggle = el.getAttribute('role') === 'treeitem' ? el.querySelector(':scope > [data-action]') : el;
    if (toggle) {
        toggle.click();
    }
}

// True when the key belongs to the focused control; the program does not get it
// as a key press then.
function handleControlKey(event) {
    const el = event.target;
    if (!el || !el.matches || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) {
        return false;
    }
    const key = event.key;
    const operates = key === 'Enter' || key === ' ';
    if (el.matches('button')) {
        // The browser makes the click.
        return operates;
    }
    if (el.matches('input, textarea, select') || el.isContentEditable || el.matches('a') || !el.matches('[tabindex]')) {
        return false;
    }
    const role = el.getAttribute('role') || '';
    const group = groupOf(el);
    let handled = false;
    if (group && role === 'menuitem') {
        handled = handleMenuKey(el, group, key);
    } else if (group && role === 'treeitem') {
        handled = handleTreeKey(el, key);
    }
    if (!handled && group && (key in group.kind.keys || key === 'Home' || key === 'End')) {
        const at = group.items.indexOf(el);
        const next = key === 'Home' ? nextItem(group.items, -1, 1)
            : key === 'End' ? nextItem(group.items, 0, -1)
                : nextItem(group.items, at, group.kind.keys[key]);
        if (next && next !== el) {
            next.focus();
            if (group.kind.selects) {
                next.click();
            }
        }
        handled = true;
    }
    if (!handled && operates && (el.hasAttribute('data-action') || group)) {
        // A held key operates once. Enter is no key of a checkbox or a radio button.
        if (!event.repeat && !isDisabled(el) && (key === ' ' || (role !== 'checkbox' && role !== 'radio'))) {
            activate(el);
        }
        handled = true;
    }
    if (handled) {
        event.preventDefault();
    }
    return handled;
}

function registerPreloadListeners(doc) {
    doc.addEventListener('keydown', event => {
        if (handleControlKey(event)) {
            return;
        }
        const isFormControl = !!(event.target && event.target.matches && event.target.matches('input, textarea, select'));
        if (isFormControl) {
            if (event.key === 'Escape' || event.key === 'Tab') {
                sendInput(commonInputEnvelope('key', { key: event.key }));
            }
            return;
        }
        const allowed = event.key.length === 1 || [
            'Enter', 'Escape', 'Backspace', 'Tab',
            'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'
        ].includes(event.key);
        if (allowed) {
            sendInput(commonInputEnvelope('key', { key: event.key }));
        }
    });

    doc.addEventListener('click', event => {
        const target = event.target;
        if (target && target.closest && target.closest('[aria-disabled="true"]')) {
            return;
        }
        const action = target && target.closest
            ? target.closest('[data-action]')
            : null;
        if (action) {
            sendInput(commonInputEnvelope('action', { value: action.getAttribute('data-action') || '' }));
            return;
        }
        const listItem = target && target.closest
            ? target.closest('.list-item[data-index]')
            : null;
        if (listItem) {
            const list = listItem.closest('.widget-list[id]');
            const idx = listItem.getAttribute('data-index') || '';
            if (list && list.id && idx !== '') {
                sendInput(commonInputEnvelope('action', { value: 'select_' + list.id + '_' + idx }));
            }
        }
    });

    doc.addEventListener('input', handleFormValueEvent);
    doc.addEventListener('change', handleFormValueEvent);

    doc.addEventListener('focusin', event => {
        markStop(event.target);
        const group = groupOf(event.target);
        const known = group ? null : event.target.closest('input[id], textarea[id], select[id], button[id], [data-action][id]:not([id^="ui_action_"])');
        if (known) {
            sendInput(commonInputEnvelope('focus', { target_id: known.id }));
            return;
        }
        // An item or a part of a widget: the widget has the focus. Not every one
        // can have it in the program, so the last one loses it first; else that
        // one keeps its focus ring next to the real one, and gets the keys.
        const owner = (group ? group.list : event.target).closest('[class^="widget-"][id]');
        sendInput(commonInputEnvelope('blur'));
        if (owner) {
            sendInput(commonInputEnvelope('focus', { target_id: owner.id }));
        }
    });

    doc.addEventListener('focusout', event => {
        if (openMenu && !openMenu.contains(event.relatedTarget)) {
            showMenu(null);
        }
    });

    // A render writes the attributes of the program's HTML: put back what the
    // keyboard set.
    window.addEventListener('simple-render', () => {
        markStop(doc.activeElement);
        if (openMenu && !openMenu.isConnected) {
            openMenu = null;
        }
        if (openMenu) {
            showMenu(openMenu);
        }
    });
}

window.addEventListener('DOMContentLoaded', () => {
    registerPreloadListeners(document);
});

contextBridge.exposeInMainWorld('simpleElectron', {
    sendInput,
    envelope() {
        return window.__SIMPLE_WEB_RENDER_ENVELOPE__ || null;
    }
});
