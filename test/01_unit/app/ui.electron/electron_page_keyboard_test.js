// Every control of the renderer's HTML with the keyboard only, WAI-ARIA patterns.
// The HTML is the gallery's (its mirror is compared with the real program in
// electron_app_run_test.js, which uses the keyboard there as well).
const assert = require('assert');
const fs = require('fs');
const path = require('path');
const { run } = require('./electron_page_harness.js');
const root = path.join(__dirname, '../../../..');
const { parseSdn, renderTree } = require(path.join(root, 'tools/electron-live-bitmap/theme_gallery_widgets.js'));

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

const gallery = name => {
  const doc = parseSdn(fs.readFileSync(path.join(root, `examples/06_io/ui/theme_gallery/gallery_${name}.ui.sdn.in`), 'utf8'));
  return renderTree(doc.layout, doc.app);
};
const labels = (names, extra = {}) => Object.fromEntries(names.map((label, i) => [i, Object.assign({ label, action: `act_${label}` }, extra[i])]));
const off = { disabled: 'true' };
const widget = (type, props) => renderTree({ type: 'vbox', id: 'box', children: { w: Object.assign({ type, id: 'w' }, props) } }, {});

const CODES = { ArrowLeft: 37, ArrowUp: 38, ArrowRight: 39, ArrowDown: 40, Home: 36, End: 35, Tab: 9, Escape: 27, Enter: 13, ' ': 32 };
const TEXT = { Enter: '\r', ' ': ' ' };
async function press(p, key, { modifiers = 0, repeat = false } = {}) {
  const text = TEXT[key] || (key.length === 1 ? key : '');
  const code = CODES[key] || key.toUpperCase().charCodeAt(0);
  await p.cdp('Input.dispatchKeyEvent', { type: text ? 'keyDown' : 'rawKeyDown', key, text, windowsVirtualKeyCode: code, modifiers, autoRepeat: repeat });
  if (!repeat) await p.cdp('Input.dispatchKeyEvent', { type: 'keyUp', key, windowsVirtualKeyCode: code, modifiers });
  await p.js('new Promise(r => setTimeout(() => r(1), 20))');
}
const actions = p => p.sent().filter(e => e.event_type === 'action').map(e => e.value);
const keys = p => p.sent().filter(e => e.event_type === 'key').map(e => e.key);
const focus = (p, selector) => p.js(`(e => { e.focus(); return document.activeElement === e; })(document.querySelector(${JSON.stringify(selector)}))`);
// The focused element: its text without that of a menu or a branch in it.
const at = p => p.js(`(e => (e.querySelector(':scope > .tree-label') || (e.matches('[role="menuitem"]') ? e.firstChild : e)).textContent.replace('\\u25b8 ', '').trim())(document.activeElement)`);
const stops = p => p.js(`[...document.querySelectorAll('#w [tabindex="0"], #w[tabindex="0"]')].length`);
// What a key press sends, and where the focus is after it.
async function does(p, key, options) {
  const [a, k] = [actions(p).length, keys(p).length];
  await press(p, key, options);
  return { focus: await at(p), sent: actions(p).slice(a), keys: keys(p).slice(k) };
}
const is = (focused, ...sent) => ({ focus: focused, sent, keys: [] });

const CONTROL = '[data-action], button, input, select, textarea, ' + ['button', 'checkbox', 'radio', 'switch', 'tab', 'option', 'treeitem', 'menuitem', 'slider'].map(r => `[role="${r}"]`).join();
const GROUP = ['tablist', 'radiogroup', 'toolbar', 'listbox', 'tree', 'menu', 'menubar'].map(r => `[role="${r}"]`).join();
for (const name of ['controls', 'data', 'shell']) {
  test(`${name} page: every control is focusable and has a role, a group is one Tab stop, and Tab goes to each`, async p => {
    await p.render(MENU_CSS + gallery(name));
    const found = await p.js(`(() => {
      const wrong = [], expected = [];
      const say = e => e.outerHTML.slice(0, 110);
      for (const e of document.querySelectorAll(${JSON.stringify(CONTROL)})) {
        if (e.disabled || e.getAttribute('aria-disabled') === 'true' || !e.getClientRects().length) continue;
        const native = e.matches('button, input, select, textarea');
        const own = e.matches('.tree-toggle') ? e.closest('[role="treeitem"]') : e;
        if (!native && !own.hasAttribute('tabindex')) wrong.push('no tabindex: ' + say(e));
        if (!native && !own.getAttribute('role') && own.tagName !== 'TH') wrong.push('no role: ' + say(e));
        const list = own.closest(${JSON.stringify(GROUP)});
        if (own === e && !expected.some(x => list && x.list === list)) expected.push({ e, list });
      }
      for (const list of document.querySelectorAll(${JSON.stringify(GROUP)})) {
        const n = [...list.querySelectorAll('[tabindex="0"]')].filter(e => e.closest(${JSON.stringify(GROUP)}) === list).length;
        if (n !== 1 && !list.closest('[aria-haspopup]')) wrong.push(n + ' Tab stops: ' + say(list));
      }
      window.__expected = expected;
      return { wrong, count: expected.length };
    })()`);
    assert.deepStrictEqual(found.wrong, []);
    assert(found.count > 4, `${found.count} stops`);
    const seen = [];
    for (let i = 0; i < found.count; i++) {
      await press(p, 'Tab');
      seen.push(await p.js(`window.__expected.findIndex(x => x.e === document.activeElement || (x.list && x.list.contains(document.activeElement)))`));
    }
    assert.deepStrictEqual(seen, seen.map((_, i) => i), 'the Tab order');
  });
}

test('a checkbox, a switch and a radio button turn with Space; a held key turns once', async p => {
  for (const [type, props, action, role, enter] of [['checkbox', {}, 'toggle_w', 'checkbox', []], ['switch', {}, 'toggle_w', 'switch', ['toggle_w']], ['switch', { action: 'own' }, 'own', 'switch', ['own']]]) {
    await p.render('<button id="before">x</button>' + widget(type, Object.assign({ label: 'L' }, props)));
    await focus(p, '#before');
    assert.deepStrictEqual(await p.js(`(e => [e.getAttribute('role'), e.getAttribute('aria-checked'), e.tabIndex])(document.getElementById('w'))`), [role, 'false', 0]);
    await press(p, 'Tab');
    assert.strictEqual(await p.js('document.activeElement.id'), 'w');
    assert.deepStrictEqual((await does(p, ' ')).sent, [action], `${type} Space`);
    assert.deepStrictEqual((await does(p, 'Enter')).sent, enter, `${type} Enter`);
    assert.deepStrictEqual((await does(p, ' ', { repeat: true })).sent, [], `${type} held Space`);
  }
});

test('disabled controls are no Tab stop, say so, and do nothing on a click', async p => {
  for (const [type, props] of [['checkbox', {}], ['switch', { action: 'own' }], ['button', { action: 'own' }], ['radio', { children: labels(['a', 'b']) }]]) {
    await p.render('<button id="before">x</button>' + widget(type, Object.assign({ label: 'L' }, off, props)) + '<button id="after">x</button>');
    const before = actions(p).length;
    await p.js(`[document.getElementById('w'), ...document.querySelectorAll('#w *')].forEach(e => e.click()); 1`);
    await focus(p, '#before');
    await press(p, 'Tab');
    assert.strictEqual(await p.js('document.activeElement.id'), 'after', type);
    assert.deepStrictEqual(actions(p).slice(before), [], type);
    if (type !== 'button') assert(await p.js(`!!document.querySelector('#w[aria-disabled="true"], #w [aria-disabled="true"]')`), type);
  }
});

test('a native button acts once on Enter and on Space, and the program gets no key', async p => {
  await p.render(widget('button', { label: 'Go', action: 'go' }));
  await focus(p, '#w');
  assert.deepStrictEqual(await does(p, 'Enter'), is('Go', 'go'));
  assert.deepStrictEqual(await does(p, ' '), is('Go', 'go'));
});

for (const [type, action, active] of [['radio', 'select_w_', 'selected_index'], ['segmented_control', 'segment_w_', 'active_index'], ['selection_pill', 'pill_w_', 'selected_index']]) {
  test(`${type}: one Tab stop, the arrow keys select, go around and pass over a disabled choice`, async p => {
    const draw = i => p.render(widget(type, { [active]: String(i), children: labels(['a', 'b', 'c', 'd'], { 2: off }) }));
    await draw(1);
    await press(p, 'Tab');
    assert.strictEqual(await at(p), 'b');
    for (const [key, to] of [['ArrowRight', 3], ['ArrowDown', 0], ['ArrowLeft', 3], ['ArrowUp', 1], ['Home', 0], ['End', 3]]) {
      const r = await does(p, key);
      assert.deepStrictEqual([r.sent, r.keys], [[action + to], []], key);
      await draw(to);
      assert.deepStrictEqual(await p.js(`[...document.querySelectorAll('#w [role="radio"]')].map(e => e.getAttribute('aria-checked') + e.tabIndex + (e === document.activeElement))`),
        [0, 1, 2, 3].map(i => `${i === to}${i === to ? 0 : -1}${i === to}`), key);
    }
    assert.deepStrictEqual((await does(p, ' ')).sent, [action + 3], 'Space');
  });
}

test('list: the arrow keys move, Enter and Space select; the place survives a render', async p => {
  const draw = i => p.render(widget('list', { selected_index: String(i), children: labels(['a', 'b', 'c', 'd'], { 2: off }) }));
  await draw(1);
  await press(p, 'Tab');
  assert.strictEqual(await at(p), 'b');
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('d'));
  await draw(1);
  assert.deepStrictEqual([await at(p), await stops(p)], ['d', 1], 'after a render');
  assert.deepStrictEqual(await does(p, 'Enter'), is('d', 'select_w_3'));
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('a'));
  assert.deepStrictEqual(await does(p, ' '), is('a', 'select_w_0'));
  assert.deepStrictEqual(await does(p, 'ArrowUp'), is('d'));
  assert.deepStrictEqual(await does(p, 'Home'), is('a'));
  assert.deepStrictEqual(await does(p, 'End'), is('d'));
});

test('utility rail: the arrow keys move, Enter and Space press', async p => {
  await p.render(widget('utility_rail', { active_index: '0', children: labels(['a', 'b', 'c'], { 1: off }) }));
  await press(p, 'Tab');
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('c'));
  assert.deepStrictEqual(await does(p, 'Enter'), is('c', 'rail_w_2'));
  assert.deepStrictEqual(await does(p, 'ArrowUp'), is('a'));
  assert.deepStrictEqual(await does(p, ' '), is('a', 'rail_w_0'));
});

test('command palette: Tab goes from the field to the results, Enter runs one', async p => {
  await p.render(widget('command_palette', { children: labels(['open', 'save']) }));
  await press(p, 'Tab');
  assert.strictEqual(await p.js('document.activeElement.className'), 'palette-input');
  await press(p, 'Tab');
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('save'));
  assert.deepStrictEqual(await does(p, 'Enter'), is('save', 'act_save'));
});

test('context menu: the arrow keys pass over separators and disabled items, Enter runs one', async p => {
  await p.render(widget('context_menu', { children: labels(['cut', '-', 'copy', 'paste'], { 1: { is_separator: 'true' }, 2: off }) }));
  await press(p, 'Tab');
  assert.strictEqual(await at(p), 'cut');
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('paste'));
  assert.deepStrictEqual(await does(p, ' '), is('paste', 'act_paste'));
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('cut'));
});

test('table: a column header is a button for the keyboard', async p => {
  await p.render(gallery('data'));
  await focus(p, 'th');
  assert.deepStrictEqual(await does(p, 'Enter'), is('Name', 'sort_col_0'));
  await press(p, 'Tab');
  assert.deepStrictEqual(await does(p, ' '), is('Age', 'sort_col_1'));
});

test('tree: the arrow keys walk, open and close', async p => {
  const draw = open => p.render(widget('tree', { children: { a: { id: 'a', label: 'src', expanded: String(open), children: { b: { id: 'b', label: 'main' } } }, c: { id: 'c', label: 'docs' } } }));
  await draw(false);
  await press(p, 'Tab');
  assert.deepStrictEqual(await does(p, 'ArrowRight'), is('src', 'toggle_a'));
  await draw(true);
  assert.deepStrictEqual(await p.js(`[document.activeElement.getAttribute('aria-expanded'), document.querySelectorAll('#w [tabindex="0"]').length]`), ['true', 1]);
  assert.deepStrictEqual(await does(p, 'ArrowRight'), is('main'));
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('docs'));
  assert.deepStrictEqual(await does(p, 'Enter'), is('docs'));
  assert.deepStrictEqual(await does(p, 'ArrowUp'), is('main'));
  assert.deepStrictEqual(await does(p, 'ArrowLeft'), is('src'));
  assert.deepStrictEqual(await does(p, 'ArrowLeft'), is('src', 'toggle_a'));
  assert.deepStrictEqual(await does(p, ' '), is('src', 'toggle_a'));
});

const MENUS = { children: {
  0: { label: 'File', has_submenu: 'true', children: labels(['New', '-', 'Open', 'Close'], { 1: { is_separator: 'true' }, 2: off }) },
  1: { label: 'Edit' },
  2: { label: 'View', has_submenu: 'true', children: labels(['Zoom']) } } };
// Only the rules that show a menu, as in the theme's defaults.css.
const MENU_CSS = '<style>.menu-submenu { display: none } .menu-item.has-submenu.open > .menu-submenu { display: block }</style>';
const shown = p => p.js(`[...document.querySelectorAll('#w [aria-haspopup]')].filter(e => e.querySelector('[role="menu"]').getClientRects().length).map(e => e.firstChild.textContent + e.getAttribute('aria-expanded')).join()`);

test('menu bar: opens with Down, Enter and Space, walks around, runs an item, and Escape closes it', async p => {
  await p.render(MENU_CSS + widget('menubar', MENUS) + '<button id="after">x</button>');
  await press(p, 'Tab');
  assert.deepStrictEqual([await at(p), await shown(p)], ['File', '']);
  for (const key of ['Enter', ' ', 'ArrowDown']) {
    assert.deepStrictEqual(await does(p, key), is('New'), key);
    assert.strictEqual(await shown(p), 'Filetrue', key);
    assert.deepStrictEqual(await does(p, 'Escape'), is('File'), 'Escape goes back and is no key for the program');
    assert.strictEqual(await shown(p), '', 'closed');
  }
  assert.deepStrictEqual(await does(p, 'ArrowUp'), is('Close'), 'Up opens at the end');
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('New'));
  assert.deepStrictEqual(await does(p, 'ArrowDown'), is('Close'), 'over the separator and the disabled item');
  assert.deepStrictEqual(await does(p, 'Enter'), is('File', 'act_Close'));
  assert.strictEqual(await shown(p), '', 'closed after the item ran');
  assert.deepStrictEqual(await does(p, 'Escape'), { focus: 'File', sent: [], keys: ['Escape'] }, 'without an open menu Escape is for the program');
});

test('menu bar: Left and Right change the menu, and it closes when the focus leaves', async p => {
  await p.render(MENU_CSS + widget('menubar', MENUS) + '<button id="after">x</button>');
  await press(p, 'Tab');
  assert.deepStrictEqual(await does(p, 'ArrowRight'), is('Edit'));
  assert.deepStrictEqual(await does(p, 'ArrowRight'), is('View'));
  assert.strictEqual(await shown(p), '');
  await press(p, 'ArrowDown');
  assert.strictEqual(await shown(p), 'Viewtrue');
  assert.deepStrictEqual(await does(p, 'ArrowRight'), is('New'));
  assert.strictEqual(await shown(p), 'Filetrue');
  assert.deepStrictEqual(await does(p, 'ArrowLeft'), is('Zoom'));
  await press(p, 'Tab');
  assert.deepStrictEqual([await p.js('document.activeElement.id'), await shown(p)], ['after', '']);
});

test('an open menu stays open over a render, and a removed one is forgotten', async p => {
  const html = extra => MENU_CSS + widget('menubar', MENUS) + `<p>${extra}</p>`;
  await p.render(html('one'));
  await press(p, 'Tab');
  await press(p, 'ArrowDown');
  await p.render(html('two'));
  assert.deepStrictEqual([await at(p), await shown(p)], ['New', 'Filetrue']);
  await p.render('<p>three</p>');
  await p.render(html('four'));
  assert.strictEqual(await shown(p), '');
});

test('keys of a control do not reach the text field the program still holds', async p => {
  await p.render(widget('list', { children: labels(['a', 'b']) }) + '<input id="q">');
  await focus(p, '#q');
  await p.commit('x');
  await focus(p, '#w li');
  for (const key of [' ', 'ArrowDown', 'Home', 'End', 'Enter']) assert.deepStrictEqual((await does(p, key)).keys, [], key);
  assert.strictEqual(p.sent().filter(e => e.event_type === 'focus').pop().target_id, 'w', 'the program hears that the list has the focus');
  // Keys with a modifier are no keys of the control.
  assert.deepStrictEqual((await does(p, 'ArrowUp', { modifiers: 1 })).focus, 'b');
});

test('the program hears which widget has the focus, or that none has', async p => {
  const heard = () => p.sent().filter(e => ['focus', 'blur'].includes(e.event_type)).map(e => `${e.event_type} ${e.target_id}`.trim());
  await p.render(widget('radio', { children: labels(['a', 'b']) }) + '<input id="q"><table id="t"><tr><th data-action="sort_col_0" tabindex="0">A</th></tr></table>');
  await press(p, 'Tab');
  await press(p, 'Tab');
  await press(p, 'Tab');
  assert.deepStrictEqual(heard(), ['blur', 'focus w', 'focus q', 'blur']);
});

run(__filename, tests);
