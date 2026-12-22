// Who wins, the user's text or the server's value, with real key, IME and caret behaviour.
const assert = require('assert');
const { run } = require('./electron_page_harness.js');

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

const KINDS = {
  input: v => `<input id="q" value="${v}">`,
  textarea: v => `<textarea id="q">${v}</textarea>`,
  contenteditable: v => `<div id="q" contenteditable="true">${v}</div>`
};
const state = () => {
  const q = document.getElementById('q');
  const s = getSelection();
  return {
    value: q.isContentEditable ? q.textContent : q.value,
    caret: q.isContentEditable ? (() => { const r = document.createRange(); r.selectNodeContents(q); r.setEnd(s.focusNode, s.focusOffset); return r.toString().length; })() : q.selectionStart,
    active: document.activeElement === q, ends: window.__ends
  };
};
const focus = p => p.js(`window.__ends = 0; addEventListener('compositionend', () => window.__ends++, true); document.getElementById('q').focus(); 1`);
const settle = p => p.js('new Promise(r => setTimeout(() => r(1), 30))');
async function type(p, text) { for (const c of text) await p.commit(c); }
const caretTo = (p, n) => p.js(`(() => { const q = document.getElementById('q');
  if (q.isContentEditable) getSelection().collapse(q.firstChild, ${n}); else q.setSelectionRange(${n}, ${n}); return 1; })()`);

for (const [kind, html] of Object.entries(KINDS)) {
  test(`${kind}: late echoes of earlier keystrokes leave the typed text and caret alone`, async p => {
    await p.render(html(''));
    await focus(p);
    await type(p, 'abcd');
    await caretTo(p, 2);
    for (const echo of ['a', 'ab', 'abcd']) {
      await p.render(html(echo) + `<p>${echo}</p>`);
      assert.deepStrictEqual(await p.call(state), { value: 'abcd', caret: 2, active: true, ends: 0 }, `echo ${echo}`);
    }
  });

  test(`${kind}: a server value that is no echo wins, and the caret stays`, async p => {
    await p.render(html(''));
    await focus(p);
    await type(p, 'abcd');
    await caretTo(p, 2);
    await p.render(html('ABCD'));
    assert.deepStrictEqual(await p.call(state), { value: 'ABCD', caret: 2, active: true, ends: 0 });
    // Typing goes on from there, and its echo is recognised again.
    await type(p, 'xy');
    await p.render(html('ABxCD'));
    assert.deepStrictEqual(await p.call(state), { value: 'ABxyCD', caret: 4, active: true, ends: 0 });
  });

  test(`${kind}: a value already acknowledged can be set again by the server`, async p => {
    await p.render(html(''));
    await focus(p);
    await type(p, 'ab');
    await p.render(html('a'));
    await p.render(html('ab'));
    await p.render(html('a'));
    assert.strictEqual((await p.call(state)).value, 'a', 'undo');
    await p.render(html(''));
    assert.strictEqual((await p.call(state)).value, '', 'cleared after submit');
  });

  test(`${kind}: without focus the server wins, also over a value it held back`, async p => {
    await p.render(html('') + '<button id="b">b</button>');
    await focus(p);
    await type(p, 'abc');
    await p.render(html('ab') + '<button id="b">b</button>');
    assert.strictEqual((await p.call(state)).value, 'abc');
    await p.js(`document.getElementById('b').focus(); 1`);
    await p.render(html('ab') + '<button id="b">c</button>');
    assert.strictEqual(await p.js(`(q => q.isContentEditable ? q.textContent : q.value)(document.getElementById('q'))`), 'ab');
    await p.render(html('a') + '<button id="b">c</button>');
    assert.strictEqual(await p.js(`(q => q.isContentEditable ? q.textContent : q.value)(document.getElementById('q'))`), 'a');
  });

  test(`${kind}: without focus an unanswered keystroke is no reason to ignore the server`, async p => {
    await p.render(html(''));
    await focus(p);
    await type(p, 'abc');
    await p.js(`document.activeElement.blur(); 1`);
    await p.render(html('ab'));
    assert.strictEqual((await p.js(`(q => q.isContentEditable ? q.textContent : q.value)(document.getElementById('q'))`)), 'ab');
  });

  test(`${kind}: Korean composition is not touched by echoes, attribute changes or moved siblings`, async p => {
    await p.render(html('') + '<p id="s1">1</p><p id="s2">2</p>');
    await focus(p);
    await p.ime('ㅎ');
    await p.ime('하');
    await p.render('<p id="s2">2</p>' + html('ㅎ').replace('id="q"', 'id="q" class="busy" maxlength="9"') + '<p id="s1">new</p>');
    assert.deepStrictEqual(await p.call(state), { value: '하', caret: 1, active: true, ends: 0 });
    await p.ime('한');
    await p.commit('한');
    // The echo of a composing step arrives after the syllable is committed.
    await p.render(html('하'));
    await settle(p);
    assert.deepStrictEqual(await p.call(state), { value: '한', caret: 1, active: true, ends: 1 });
    await p.ime('ㄱ');
    await p.render(html('한'));
    await p.ime('그');
    await p.commit('글');
    await p.render(html('한ㄱ'));
    await p.render(html('한글'));
    await settle(p);
    assert.deepStrictEqual(await p.call(state), { value: '한글', caret: 2, active: true, ends: 2 });
  });

  test(`${kind}: a real server change during composition waits for its end`, async p => {
    await p.render(html(''));
    await focus(p);
    await p.ime('하');
    await p.render(html('X'));
    await p.render(html('Y').replace('id="q"', 'id="q" class="late"'));
    assert.deepStrictEqual(await p.call(state), { value: '하', caret: 1, active: true, ends: 0 });
    await p.commit('한');
    await settle(p);
    const r = await p.call(state);
    assert.deepStrictEqual([r.value, r.ends, await p.js(`document.getElementById('q').className`)], ['Y', 1, 'late']);
  });
}

test('contenteditable: a render that says nothing new about it keeps the typed text', async p => {
  const html = n => `<div id="q" contenteditable="true">hi <b>there</b></div><p>${n}</p>`;
  await p.render(html(1));
  await focus(p);
  await p.js(`getSelection().collapse(document.querySelector('b').firstChild, 5); 1`);
  await type(p, '!!');
  await p.render(html(2));
  assert.deepStrictEqual(await p.call(state), { value: 'hi there!!', caret: 10, active: true, ends: 0 });
});

test('a field that was focused but not typed in follows the server and keeps its caret', async p => {
  for (const html of Object.values(KINDS)) {
    await p.render('');
    await p.render(html('hello'));
    await focus(p);
    await caretTo(p, 2);
    await p.render(html('help'));
    const r = await p.call(state);
    assert.deepStrictEqual([r.value, r.caret], ['help', 2]);
  }
});

test('input types without a text selection follow the same rule', async p => {
  const html = v => `<input id="q" type="number" value="${v}">`;
  await p.render(html(''));
  await focus(p);
  await type(p, '12');
  await p.render(html('1'));
  assert.strictEqual(await p.js(`document.getElementById('q').value`), '12');
  await p.render(html('7'));
  assert.strictEqual(await p.js(`document.getElementById('q').value`), '7');
});

test('echo loop through the real preload, with a server two keystrokes behind', async p => {
  const html = v => `<input id="q" value="${v}">`;
  await p.render(html(''));
  await focus(p);
  const queue = [];
  let seen = 0;
  const pull = () => { const all = p.sent().filter(m => m.event_type === 'input'); while (seen < all.length) queue.push(all[seen++].value); };
  for (const c of 'hello world') {
    await p.commit(c);
    pull();
    if (queue.length > 2) await p.render(html(queue.shift()));
  }
  assert.strictEqual((await p.call(state)).value, 'hello world');
  pull();
  while (queue.length) await p.render(html(queue.shift()));
  assert.deepStrictEqual(await p.call(state), { value: 'hello world', caret: 11, active: true, ends: 0 });
});

test('composition inside an MDI window is protected too', async p => {
  const html = v => `<input id="q" value="${v}">`;
  await p.render('<p>main</p>');
  await p.message({ type: 'openWindow', windowId: 'w1', html: html('') });
  await focus(p);
  await p.ime('ㅎ');
  await p.ime('하');
  await p.message({ type: 'renderWindow', windowId: 'w1', html: html('ㅎ') });
  await p.render('<p>main 2</p>');
  await p.commit('한');
  await settle(p);
  assert.deepStrictEqual(await p.call(state), { value: '한', caret: 1, active: true, ends: 1 });
});

// The keyboard in a tab list, WAI-ARIA tabs pattern. electron_app_run_test.js does the same with the real program.
const KEY = { ArrowLeft: 37, ArrowRight: 39, Home: 36, End: 35, Tab: 9 };
const press = async (p, k) => { for (const type of ['rawKeyDown', 'keyUp']) await p.cdp('Input.dispatchKeyEvent', { type, key: k, code: k, windowsVirtualKeyCode: KEY[k] }); };
const tabList = (selected, disabled) => `<div id="tl" role="tablist">${[0, 1, 2, 3, 4].map(i =>
  `<span id="t${i}" role="tab" aria-selected="${i === selected}" tabindex="${i === selected ? 0 : -1}"${disabled.includes(i) ? ' aria-disabled="true"' : ''} data-action="tab_tl_${i}">T${i}</span>`).join('')}</div>`;
const actions = p => p.sent().filter(e => e.event_type === 'action').map(e => e.value);

test('arrow keys, Home and End skip disabled tabs and go around the ends', async p => {
  await p.render(tabList(1, [0, 2, 4]));
  await p.js(`document.getElementById('t1').focus()`);
  for (const [k, to] of [['ArrowRight', 3], ['ArrowRight', 1], ['ArrowLeft', 3], ['ArrowLeft', 1], ['End', 3], ['Home', 1]]) {
    const before = actions(p).length;
    await press(p, k);
    await settle(p);
    assert.strictEqual(await p.js('document.activeElement.id'), `t${to}`, k);
    assert.deepStrictEqual(actions(p).slice(before), [`tab_tl_${to}`], k);
    await p.render(tabList(to, [0, 2, 4]));
  }
});

test('from a selected tab that is disabled the arrow keys go to its neighbours', async p => {
  for (const [k, to] of [['ArrowRight', 3], ['ArrowLeft', 1]]) {
    await p.render(tabList(2, [2]));
    await p.js(`document.getElementById('t2').focus()`);
    await press(p, k);
    await settle(p);
    assert.strictEqual(await p.js('document.activeElement.id'), `t${to}`, k);
  }
});

test('the arrow keys stay where they are when no other tab is enabled, and a click on a disabled tab sends nothing', async p => {
  await p.render(tabList(1, [0, 2, 3, 4]));
  await p.js(`document.getElementById('t1').focus()`);
  const before = actions(p).length;
  for (const k of ['ArrowRight', 'ArrowLeft', 'Home', 'End']) await press(p, k);
  await p.js(`document.getElementById('t3').click()`);
  await settle(p);
  assert.strictEqual(await p.js('document.activeElement.id'), 't1');
  assert.deepStrictEqual(actions(p).slice(before), []);
});

run(__filename, tests);
