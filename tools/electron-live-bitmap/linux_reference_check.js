"use strict";
// Proves the Linux Chromium text reference against pixels the chrome159 specs pin, all exact.
//   node linux_reference_check.js pages <folder>   write the pages
//   node linux_reference_check.js check <folder>   compare the captures; exit 1 on any difference
// node: ELECTRON_RUN_AS_NODE=1 <folder>/electron/electron. linux_reference_check.shs does it all.
const fs = require("fs");
const path = require("path");
const [mode, dir] = process.argv.slice(2);

const letter = (bg, fg, text) =>
  `<!doctype html><html><body style="margin:0;background:${bg};font-family:sans-serif"><p style="margin:0;position:absolute;left:1px;top:0px;font-size:16px;line-height:1;color:${fg}">${text}</p></body></html>`;
const row = (top, size, text) =>
  `<p style="position:absolute;left:10px;top:${top}px;margin:0;white-space:pre;color:#000;font-size:${size}px;line-height:20px">${text}</p>`;
const glyphs = "a b g m o p s y";
const words = "employs gamma";
const inRow = (y, x0, colours) => colours.split(" ").map((c, i) => [x0 + i, y, c]);
const at = list => list.split(" ").map(p => { const [x, y, c] = p.split(","); return [Number(x), Number(y), c]; });

// The page text and the pixels are the ones in test/01_unit/browser_engine/<spec>_chrome159_spec.spl.
const pins = {
  lcd_l: { spec: "lcd_subpixel_text", html: letter("#fff", "#000", "l"), px: inRow(6, 1, "ffe7b7 5f1f07 2f77cf f7ffff") },
  lcd_lll: { spec: "lcd_subpixel_text", html: letter("#fff", "#000", "lll"),
    px: inRow(6, 1, "ffe7b7 5f1f07 2f77cf f7fff7 d78f3f 0f174f a7e7ff ffe7b7 5f1f07 2f77cf f7ffff") },
  lcd_white: { spec: "lcd_subpixel_text", html: letter("#000", "#fff", "l"), px: inRow(6, 1, "071f57 afe7f7 d7973f 0f0000") },
  phase_tie: { spec: "lcd_quarter_phase_tie",
    html: `<!doctype html><html><body style="margin:0;background:#fff;font:16px/1.5 sans-serif;color:#172033"><p style="margin:0;position:absolute;left:4px;top:0px;letter-spacing:5px">abcdefghijklmnopqrstuvwxyz</p></body></html>`,
    px: at("195,12,f0ce8c 196,12,422646 197,12,6ec0f2 197,18,75c0f2") },
  hinted: { spec: "lcd_af_latin_hinted_outline",
    html: `<!doctype html><html><body style="margin:0;background:#fff;font-family:'Liberation Sans'">` +
      row(6, 16, glyphs) + row(30, 16, words) + row(54, 13, `${glyphs}  ${words}`) + row(78, 14, `${glyphs}  ${words}`) + `</body></html>`,
    px: at("56,12,679fc7 11,16,571f00 86,19,dfcfaf 70,20,a7875f 25,36,679fc7 98,36,8fbfdf 111,36,476fa7 84,40,571f00 37,43,dfcfaf " +
      "116,61,77573f 15,67,8f4f1f 33,67,975f37 167,67,5f270f 196,67,370f17 36,69,cf9747 88,88,8fa7bf 158,88,4f6f8f 159,88,a7b7c7 170,94,cf8f47") },
};

let bad = 0;
for (const [name, pin] of Object.entries(pins)) {
  if (mode === "pages") {
    fs.writeFileSync(path.join(dir, `${name}.html`), pin.html);
    continue;
  }
  const shot = JSON.parse(fs.readFileSync(path.join(dir, `${name}_t0.json`), "utf8"));
  let exact = 0;
  for (const [x, y, want] of pin.px) {
    const got = (shot.pixels[y * shot.width + x] & 0xffffff).toString(16).padStart(6, "0");
    if (got === want) exact += 1;
    else console.log(`${name} (${x},${y}) pinned ${want}, captured ${got}`);
  }
  bad += pin.px.length - exact;
  console.log(`${name}: ${exact} of ${pin.px.length} pixels of ${pin.spec} exact`);
}
process.exitCode = bad === 0 ? 0 : 1;
