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

run(__filename, tests);
