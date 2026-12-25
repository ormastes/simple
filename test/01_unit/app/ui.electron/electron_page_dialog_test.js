// Opening a dialog over and over with the real theme CSS: the page keeps drawing,
// keeps answering, and the open animation ends, whichever side drives it.
const assert = require('assert');
const path = require('path');
const { run } = require('./electron_page_harness.js');
const { packageCss } = require('../../../../tools/electron-live-bitmap/theme_gallery_css.js');

const root = path.resolve(__dirname, '../../../..');
const DIALOG = '<div class="widget-dialog-overlay"><div class="widget-dialog" id="d"><div class="dialog-title">T</div><div class="dialog-content">text</div></div></div>';
const tests = [];
for (const theme of ['liquid_light', 'liquid_dark', 'glass_light', 'glass_dark']) for (const driver of ['css', 'js']) {
  tests.push([`${theme}, ${driver}: a dialog opened six times animates each time and settles`, async page => {
    const root_attrs = `data-wm-theme="${theme}" data-wm-motion-driver="${driver}"`;
    await page.call(css => { document.head.appendChild(document.createElement('style')).textContent = css; }, packageCss(root, theme));
    await page.motion();
    const opens = async () => {
      const seen = [];
      for (let i = 0; i < 6; i++) {
        await page.render({ root_attrs, body_html: '<p id="base">page</p>' });
        await page.call(() => {
          window.seen = { frames: 0, between: 0, faded: 0 };
          const until = performance.now() + 560;
          const step = () => {
            const d = document.getElementById('d');
            // The dialog grows; its surface is opaque from the first frame, only the scrim fades.
            const scale = d ? new DOMMatrix(getComputedStyle(d).transform).a : 1;
            window.seen.frames += 1;
            if (scale < 1) window.seen.between += 1;
            if (d && getComputedStyle(d).opacity !== '1') window.seen.faded += 1;
            if (performance.now() < until) requestAnimationFrame(step);
          };
          requestAnimationFrame(step);
        });
        await page.render({ root_attrs, body_html: '<p id="base">page</p>' + DIALOG });
        await page.sleep(600);
        seen.push(await page.call(() => window.seen));
      }
      await page.sleep(700);
      return seen;
    };
    const seen = await Promise.race([opens(), page.sleep(25000)]);
    assert(seen, 'the page did not answer within 25 s');
    assert(seen.every(s => s.frames >= 3 && s.between >= 1 && s.faded === 0), JSON.stringify(seen));
    assert.deepStrictEqual(await page.call(() => [getComputedStyle(document.getElementById('d')).opacity,
      document.getAnimations().filter(a => a.playState === 'running').length]), ['1', 0]);
  }]);
}
run(__filename, tests);
