// DOM patching of server renders in a real page.
const assert = require('assert');
const { run } = require('./electron_page_harness.js');

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

test('scroll, focus and caret of a node the render had to replace are restored', async p => {
  const html = tag => `<${tag}><div id="sc" style="height:50px;overflow:auto"><div style="height:500px">x</div></div><input id="in" value="hello"></${tag}><div style="height:2000px">tall</div>`;
  await p.render(html('div'));
  await p.js(`scrollTo(0, 300); document.getElementById('sc').scrollTop = 120; window.__in = document.getElementById('in');
    window.__in.focus({ preventScroll: true }); window.__in.setSelectionRange(2, 4); 1`);
  await p.render(html('section'));
  assert.deepStrictEqual(await p.js(`(() => { const i = document.getElementById('in');
    return [i !== window.__in, document.activeElement === i, i.selectionStart, i.selectionEnd, document.getElementById('sc').scrollTop]; })()`),
    [true, true, 2, 4, 120]);
});

test('page scroll survives a render that is shorter for a moment', async p => {
  // The tall block is replaced, so the page is short while it is patched and
  // the content reads layout (a focused element forces it).
  await p.render('<div id="t" style="height:3000px">tall</div>');
  await p.js(`scrollTo(0, 900);
    const insert = Node.prototype.insertBefore;
    Node.prototype.insertBefore = function (n, r) { document.documentElement.scrollHeight; window.__seen = Math.min(window.__seen ?? 1e9, scrollY); return insert.call(this, n, r); }; 1`);
  await p.render('<section id="t" style="height:3000px">tall</section>');
  assert.deepStrictEqual(await p.js('[window.__seen, scrollY]'), [0, 900]);
});

test('own scroll of the app element survives too', async p => {
  await p.render({ css: '#app{height:200px;overflow:auto}', body_html: '<div id="t" style="height:3000px">tall</div>' });
  await p.js(`document.getElementById('app').scrollTop = 700;
    const insert = Node.prototype.insertBefore;
    Node.prototype.insertBefore = function (n, r) { document.getElementById('app').scrollTop; return insert.call(this, n, r); }; 1`);
  await p.render('<section id="t" style="height:3000px">tall</section>');
  assert.strictEqual(await p.js(`document.getElementById('app').scrollTop`), 700);
});

// ---- identity ----

const hold = p => p.js(`window.__n = document.activeElement; 1`);
const held = p => p.js(`[window.__n.isConnected, document.activeElement === window.__n, window.__n.getAttribute('data-action')]`);

test('a button whose action flips in place keeps its node and focus', async p => {
  const html = (action, before) => `<div>${before}<button data-action="${action}">${action}</button> <button data-action="stop">s</button><span>x</span></div>`;
  await p.render(html('play', ''));
  await p.js(`document.querySelector('button').focus(); 1`);
  await hold(p);
  await p.render(html('pause', ''));
  assert.deepStrictEqual(await held(p), [true, true, 'pause']);
  // Also when a sibling appears in front of it in the same render.
  await p.render(html('play', '<i>new</i><p>new</p>'));
  assert.deepStrictEqual(await held(p), [true, true, 'play']);
  assert.strictEqual(await p.js(`document.querySelector('div').innerText.replace(/\\s+/g, ' ').trim()`), 'new new play sx');
});

test('buttons without an id follow their action when they are reordered or removed', async p => {
  const html = list => list.map(a => `<button data-action="${a}">${a}</button>`).join('');
  await p.render(html(['a', 'b', 'c']));
  await p.js(`document.querySelectorAll('button')[1].focus(); 1`);
  await hold(p);
  for (const list of [['c', 'b', 'a'], ['b', 'c', 'a'], ['x', 'a', 'b'], ['b', 'y'], ['b']]) {
    await p.render(html(list));
    assert.deepStrictEqual(await held(p), [true, true, 'b'], list.join());
    assert.deepStrictEqual(await p.js(`[...document.querySelectorAll('button')].map(b => b.textContent + b.dataset.action)`), list.map(a => a + a));
  }
});

test('a new button elsewhere does not inherit the focus of a removed one', async p => {
  await p.render('<button data-action="delete">d</button><p>1</p><button data-action="keep">k</button>');
  await p.js(`document.querySelector('button').focus(); 1`);
  await p.render('<p>1</p><button data-action="keep">k</button><button data-action="share">s</button>');
  assert.strictEqual(await p.js('document.activeElement.tagName'), 'BODY');
});

test('an element with another id is another element', async p => {
  await p.render('<input id="user" value="u">');
  await p.js(`window.__n = document.getElementById('user'); window.__n.value = 'typed'; 1`);
  await p.render('<input id="password" value="">');
  assert.deepStrictEqual(await p.js(`[document.getElementById('password') !== window.__n, document.getElementById('password').value]`), [true, '']);
});

test('list rows keep their node when a row is inserted above', async p => {
  const html = rows => `<ul class="widget-list" id="l">${rows.map((r, i) => `<li class="list-item" data-index="${i}">${r}</li>`).join('')}</ul>`;
  await p.render(html(['a', 'b']));
  await p.render(html(['new', 'a', 'b']));
  assert.deepStrictEqual(await p.js(`[...document.querySelectorAll('li')].map(l => l.dataset.index + l.textContent)`), ['0new', '1a', '2b']);
});

test('server markup that carries data-simple-owned is patched like any other', async p => {
  const html = n => `<div data-simple-owned="" class="srv">${n}<b data-simple-owned>${n}</b></div><p>${n}</p>`;
  await p.render(html(0));
  await p.js(`(() => { const s = document.createElement('i'); s.className = 'page'; s.setAttribute('data-simple-owned', ''); document.getElementById('app').prepend(s);
    document.querySelector('.srv').append(s.cloneNode()); return 1; })()`);
  for (let n = 1; n <= 5; n++) await p.render(html(n));
  assert.deepStrictEqual(await p.js(`[document.querySelectorAll('.srv').length, document.querySelectorAll('b').length, document.querySelector('.srv').textContent, document.querySelectorAll('.page').length]`),
    [1, 1, '55', 2]);
  await p.render('<p>end</p>');
  assert.deepStrictEqual(await p.js(`[document.querySelectorAll('.srv').length, document.querySelectorAll('.page').length]`), [0, 1]);
});

// ---- patching ----

test('nodes the server no longer sends are removed, attributes and text follow', async p => {
  await p.render('<div id="a" title="t" data-x="1">one</div><p>two</p>text<span>three</span>');
  await p.js(`window.__n = document.getElementById('a'); 1`);
  await p.render('<div id="a" title="u">uno</div>texte');
  assert.strictEqual(await p.js(`document.getElementById('app').innerHTML`), '<div id="a" title="u">uno</div>texte');
  assert.strictEqual(await p.js(`document.getElementById('a') === window.__n`), true);
});

test('checkbox, radio, select and textarea follow a changed server state after the user changed them', async p => {
  const html = (on, pick, text) => `<input type="checkbox" id="c"${on ? ' checked' : ''}><input type="radio" id="r"${on ? ' checked' : ''}>`
    + `<select id="s">${['x', 'y', 'z'].map(o => `<option${o === pick ? ' selected' : ''}>${o}</option>`).join('')}</select><textarea id="t">${text}</textarea>`;
  const read = () => p.js(`['c', 'r'].map(i => document.getElementById(i).checked).concat(document.getElementById('s').value, document.getElementById('t').value)`);
  await p.render(html(false, 'x', 'one'));
  // Make every control dirty: from now on markup alone no longer moves it.
  await p.js(`c.checked = true; c.checked = false; r.checked = true; r.checked = false; s.selectedIndex = 0; s.selectedIndex = 1; s.selectedIndex = 2; t.value = 'mine'; 1`);
  await p.render(html(false, 'x', 'one') + '<p>1</p>');
  assert.deepStrictEqual(await read(), [false, false, 'z', 'mine'], 'an unrelated render changes nothing');
  await p.render(html(true, 'y', 'two'));
  assert.deepStrictEqual(await read(), [true, true, 'y', 'two']);
  await p.render(html(false, 'x', ''));
  assert.deepStrictEqual(await read(), [false, false, 'x', '']);
});

test('a reorder keeps running animations, scroll and an open composition target', async p => {
  const x = '<div id="x" class="an" style="height:40px;overflow:auto"><div style="height:400px">x</div></div>';
  await p.render({ css: '@keyframes k{from{opacity:0}to{opacity:1}}.an{animation:k 60s linear both}', body_html: x + '<div id="y">y</div><div id="z">z</div>' });
  await p.js(`x.scrollTop = 90; window.__a = x.getAnimations()[0]; window.__a.currentTime = 5000; window.__moves = 0;
    const move = Element.prototype.moveBefore; Element.prototype.moveBefore = function (...a) { window.__moves++; return move.apply(this, a); }; 1`);
  await p.render('<div id="z">z</div><div id="y">y</div>' + x);
  assert.deepStrictEqual(await p.js(`[x.getAnimations()[0] === window.__a, window.__a.currentTime >= 5000, x.scrollTop, window.__moves > 0]`), [true, true, 90, true]);
});

test('an unchanged render does not touch the document', async p => {
  const html = '<div id="a" class="c">one<b data-action="x">two</b></div><input value="v"><textarea>t</textarea><select><option selected>o</option></select>';
  await p.render({ css: 'b{color:red}', body_html: html });
  await p.js(`window.__records = []; new MutationObserver(r => window.__records.push(...r.map(x => x.type + ' ' + x.target.nodeName)))
    .observe(document.documentElement, { subtree: true, childList: true, attributes: true, characterData: true }); 1`);
  await p.render({ css: 'b{color:red}', body_html: html });
  // The colour probe of the window chrome is page-owned and restyled each time.
  assert.deepStrictEqual((await p.js('window.__records')).filter(r => r !== 'attributes SPAN'), []);
});

run(__filename, tests);
