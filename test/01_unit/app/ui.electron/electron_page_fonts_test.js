// The bundled fonts reach the page: no download, no @font-face in the page, and
// also under a security policy that allows no font source at all.
const assert = require('assert');
const fs = require('fs');
const path = require('path');
const { run } = require('./electron_page_harness.js');
const root = path.resolve(__dirname, '../../../..');

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

// The fonts Chromium really drew #id with. A variable font reports its default instance (Nunito's is ExtraLight).
async function drawn(p, id) {
  await p.cdp('DOM.enable');
  await p.cdp('CSS.enable');
  const { root: doc } = await p.cdp('DOM.getDocument');
  const { nodeId } = await p.cdp('DOM.querySelector', { nodeId: doc.nodeId, selector: '#' + id });
  const { fonts } = await p.cdp('CSS.getPlatformFontsForNode', { nodeId });
  return fonts.map(f => [f.familyName, f.isCustomFont]);
}
const TEXT = '<p id="main" style="font-family:Nunito,system-ui">Theme 123</p><p id="code" style="font-family:\'Noto Sans Mono\',monospace">code 123</p>';

test('Nunito and Noto Sans Mono are drawn from the bundled files', async p => {
  await p.fonts();
  await p.render(TEXT);
  await p.frames();
  assert.deepStrictEqual(await drawn(p, 'main'), [['Nunito ExtraLight', true]]);
  assert.deepStrictEqual(await drawn(p, 'code'), [['Noto Sans Mono', true]]);
});

test('a page policy without any font source does not stop them', async p => {
  const policy = "default-src 'none'; style-src 'unsafe-inline'";
  await p.win.loadURL('data:text/html;charset=utf-8,' + encodeURIComponent(`<!doctype html><html><head><meta http-equiv="Content-Security-Policy" content="${policy}"></head><body><div id="app">${TEXT}</div></body></html>`));
  await p.fonts();
  await p.frames();
  assert.deepStrictEqual(await drawn(p, 'main'), [['Nunito ExtraLight', true]]);
  assert.deepStrictEqual(await drawn(p, 'code'), [['Noto Sans Mono', true]]);
});

test('the weights of the themes are real weights, not a synthetic bold', async p => {
  await p.fonts();
  await p.render('<div style="font:40px Nunito">' + [400, 600, 700].map(w => `<span id="w${w}" style="font-weight:${w}">Handgloves</span><br>`).join('') + '</div>');
  await p.frames();
  const widths = await p.js(`[400, 600, 700].map(w => document.getElementById('w' + w).getBoundingClientRect().width)`);
  assert(widths[0] < widths[1] && widths[1] < widths[2], widths.join(' '));
});

test('a second injection adds nothing', async p => {
  await p.fonts();
  await p.fonts();
  assert.strictEqual(await p.js('[...document.fonts].length'), 2);
});

test('a packaged app finds the fonts below its resources folder; a missing file is reported', async p => {
  const resources = fs.mkdtempSync(path.join(process.env.SIMPLE_ELECTRON_PAGE_PROFILE, 'resources-'));
  assert.strictEqual(p.bridge.bundledFonts([resources]).fonts.length, 0);
  assert.strictEqual(p.bridge.bundledFonts([resources]).missing.length, 2);
  fs.cpSync(path.join(root, 'assets/fonts/google-fonts/ofl/nunito'), path.join(resources, 'assets/fonts/google-fonts/ofl/nunito'), { recursive: true });
  const found = p.bridge.bundledFonts([path.join(resources, 'nowhere'), resources]);
  assert.deepStrictEqual([found.fonts.map(f => f.family), found.missing.length], [['Nunito'], 1]);
});

run(__filename, tests);
