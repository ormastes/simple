// Driven motion in a real page: seek(ms), effectAt(ms) and real-time play agree.
const assert = require('assert');
const { run } = require('./electron_page_harness.js');
const { EFFECTS } = require('../../../../src/app/ui.electron/motion_runtime.js');

const DRIVEN = theme => `data-wm-theme="${theme}" data-wm-motion-driver="js"`;
const THEMES = { liquid: 'liquid_dark', glass: 'glass_dark' };
// Effects the page wiring starts by itself, by markup or by window class.
const MOUNTED = [['widget-dialog', 'dialog-in', 'translate(-50%, -50%) '], ['widget-toast', 'toast-in', ''], ['widget-sheet-modal', 'sheet-in', ''],
  ['widget-context-menu', 'popup-in', ''], ['widget-dialog-overlay', 'scrim-in', '']];
const CLASSES = { opening: 'window-open', closing: 'window-close', 'snap-committed': 'snap-settle' };

// In the page: what #el shows against what effectAt says, at time t.
function compare(name, t, base) {
  const el = document.getElementById('el');
  const want = window.__simpleMotion.effectAt(name, t).values;
  const ref = document.createElement('div');
  ref.style.cssText = `position:fixed;width:${el.offsetWidth}px;height:${el.offsetHeight}px;opacity:${'opacity' in want ? want.opacity : 1}`;
  const parts = [];
  if ('translateY' in want) parts.push(`translateY(${want.translateY}px)`);
  if ('translateYPercent' in want) parts.push(`translateY(${want.translateYPercent}%)`);
  if ('scale' in want) parts.push(`scale(${want.scale})`);
  if (parts.length) ref.style.transform = base + parts.join(' ');
  document.body.appendChild(ref);
  const a = getComputedStyle(el), b = getComputedStyle(ref);
  const out = [[a.opacity, a.transform], [b.opacity, b.transform]];
  ref.remove();
  return { shown: out[0], wanted: out[1], drawn: parts.length + ('opacity' in want ? 1 : 0), values: want,
    current: window.__simpleMotion.current(name, el) };
}

const times = end => [...new Set([0, 16, 33, 67, 100, end / 2, end - 1, end, end + 50])];
const endOf = tracks => Math.max(...tracks.map(t => t[4] + (t[5] || 0)));

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

test('seek shows the exact table value for every effect the page starts', async p => {
  await p.motion();
  let checked = 0;
  for (const [family, theme] of Object.entries(THEMES)) {
    for (const [cls, name, base] of MOUNTED) {
      await p.render('');
      await p.render({ root_attrs: DRIVEN(theme), body_html: `<div id="el" class="${cls}">x</div>` });
      for (const t of times(endOf(EFFECTS[family][name]))) {
        await p.js(`window.__simpleMotion.seek(${t}); 1`);
        const r = await p.call(compare, name, t, base);
        assert.deepStrictEqual(r.shown, r.wanted, `${family} ${name} at ${t} ms`);
        checked += 1;
      }
      await p.js('window.__simpleMotion.resume(); 1');
    }
    for (const [cls, name] of Object.entries(CLASSES)) {
      if (!EFFECTS[family][name]) continue;
      await p.render('');
      await p.render({ root_attrs: DRIVEN(theme), body_html: '<div id="el" class="wm-window">x</div>' });
      await p.js(`document.getElementById('el').classList.add('${cls}'); 1`);
      for (const t of times(endOf(EFFECTS[family][name]))) {
        await p.js(`window.__simpleMotion.seek(${t}); 1`);
        const r = await p.call(compare, name, t, '');
        assert.deepStrictEqual(r.shown, r.wanted, `${family} ${name} at ${t} ms`);
        checked += 1;
      }
      await p.js('window.__simpleMotion.resume(); 1');
    }
  }
  assert(checked >= 100, `only ${checked} comparisons`);
});

test('every effect of the table: seek, effectAt and real-time play agree', async p => {
  await p.motion({ clock: true });
  for (const [family, theme] of Object.entries(THEMES)) {
    for (const [name, tracks] of Object.entries(EFFECTS[family])) {
      const end = endOf(tracks);
      for (const mode of ['play', 'seek']) {
        await p.render('');
        await p.render({ root_attrs: DRIVEN(theme), body_html: '<div id="el">x</div>' });
        await p.js(`window.__simpleMotion.play('${name}', document.getElementById('el')); window.__t0 = window.__clock; 1`);
        for (const t of [...times(end), end / 3, 12.34].sort((a, b) => a - b)) {
          if (mode === 'play') { await p.js(`window.__clock = window.__t0 + ${t}; 1`); await p.frames(); }
          else await p.js(`window.__simpleMotion.seek(${t}); 1`);
          const r = await p.call(compare, name, t, '');
          assert.deepStrictEqual(r.shown, r.wanted, `${family} ${name} ${mode} at ${t} ms`);
          // Tracks the page cannot draw (ring, dock target) are still valued.
          if (mode === 'seek' || t < end) assert.deepStrictEqual(r.current, r.values, `${family} ${name} ${mode} values at ${t} ms`);
        }
        if (mode === 'seek') await p.js('window.__simpleMotion.resume(); 1');
      }
    }
  }
});

test('an effect that has finished can still be sought, and resumes to its end', async p => {
  await p.motion({ clock: true });
  await p.render({ root_attrs: DRIVEN('liquid_dark'), body_html: '<div id="el" class="widget-toast">x</div>' });
  await p.advance(3000);
  assert.strictEqual(await p.js("getComputedStyle(document.getElementById('el')).opacity"), '1');
  await p.js('window.__simpleMotion.seek(33); 1');
  let r = await p.call(compare, 'toast-in', 33, '');
  assert.deepStrictEqual(r.shown, r.wanted);
  await p.js('window.__simpleMotion.resume(); 1');
  await p.frames();
  r = await p.call(compare, 'toast-in', 450, '');
  assert.deepStrictEqual(r.shown, r.wanted);
});

test('resume after a seek continues in real time from the sought time', async p => {
  await p.motion({ clock: true });
  await p.render({ root_attrs: DRIVEN('liquid_dark'), body_html: '<div id="el" class="widget-toast">x</div>' });
  await p.js('window.__simpleMotion.seek(100); 1');
  await p.advance(5000);
  await p.js('window.__simpleMotion.resume(); 1');
  await p.advance(50);
  const r = await p.call(compare, 'toast-in', 150, '');
  assert.deepStrictEqual(r.shown, r.wanted);
});

test('a render during a frozen or running effect does not change its value', async p => {
  await p.motion();
  const html = n => `<div id="el" class="widget-toast" style="opacity:0.9" data-n="${n}">x</div><p>${n}</p>`;
  await p.render({ root_attrs: DRIVEN('liquid_dark'), body_html: html(1) });
  await p.js('window.__simpleMotion.seek(67); 1');
  await p.render(html(2));
  const r = await p.call(compare, 'toast-in', 67, '');
  assert.deepStrictEqual(r.shown, r.wanted);
});

test('the capture tool sequence (pause all, set currentTime, seek, two frames) is exact', async p => {
  await p.motion();
  await p.render({ root_attrs: DRIVEN('liquid_dark'), body_html: '<div id="el" class="widget-context-menu">x</div>' });
  await p.js('document.getAnimations().forEach(a => a.pause()); 1');
  for (const t of [33, 0, 67, 150]) {
    await p.js(`(async () => { for (const a of document.getAnimations()) { a.pause(); a.currentTime = ${t}; }
      await window.__simpleMotion.seek(${t});
      await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r))); return 1; })()`);
    const r = await p.call(compare, 'popup-in', t, '');
    assert.deepStrictEqual(r.shown, r.wanted, `at ${t}`);
  }
});

test('reduced motion keeps the 80 ms fade, off is final at once', async p => {
  await p.motion({ clock: true });
  await p.render({ root_attrs: DRIVEN('liquid_dark') + ' data-wm-motion="reduced"', body_html: '<div id="el" class="widget-toast">x</div>' });
  await p.js('window.__simpleMotion.seek(40); 1');
  assert.deepStrictEqual((await p.call(compare, 'toast-in', 40, '')).shown[0], '0.5');
  await p.js('window.__simpleMotion.resume(); 1');
  await p.render('');
  await p.render({ root_attrs: DRIVEN('liquid_dark') + ' data-wm-motion="off"', body_html: '<div id="el" class="widget-toast">x</div>' });
  assert.deepStrictEqual((await p.call(compare, 'toast-in', 0, '')).shown[0], '1');
});

test('removed targets are dropped: no work and no frames are left', async p => {
  await p.motion({ clock: true });
  await p.js(`window.__calls = 0; window.__simpleMotion.register('probe', (s, t) => { window.__calls++; return { style: {}, done: false }; });
    window.__el = document.createElement('i'); document.body.appendChild(window.__el);
    window.__simpleMotion.start('probe', window.__el, {}); 1`);
  await p.advance(16);
  const live = await p.js('window.__calls');
  assert(live >= 2);
  await p.js('window.__el.remove(); 1');
  await p.advance(16);
  const after = await p.js('window.__calls');
  await p.advance(16);
  await p.js('window.__simpleMotion.seek(5); 1');
  assert.strictEqual(await p.js('window.__calls'), after);
  assert(after <= live + 1);
});

run(__filename, tests);
