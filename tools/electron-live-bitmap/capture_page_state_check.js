// Checks that a capture does not change the page under test without saying so.
// usage: ELECTRON_BIN=<electron> node tools/electron-live-bitmap/capture_page_state_check.js
"use strict";
const assert = require("assert");
const { spawnSync } = require("child_process");
const fs = require("fs");
const os = require("os");
const path = require("path");

const dir = fs.mkdtempSync(path.join(os.tmpdir(), "capture_state_"));
const LINE = "event proof acted: yes";

function capture(name, body, eventProof, seek = "") {
  const html = path.join(dir, name + ".html");
  const output = path.join(dir, name + ".json");
  const proof = path.join(dir, name + ".proof.json");
  fs.writeFileSync(html, "<!doctype html><body style='margin:0;background:#fff'>" + body);
  const env = { ...process.env, ELECTRON_CAPTURE_HTML: html, ELECTRON_CAPTURE_WIDTH: "240", ELECTRON_CAPTURE_HEIGHT: "80",
    ELECTRON_CAPTURE_OUTPUT: output, ELECTRON_CAPTURE_PROOF_PATH: proof, ELECTRON_CAPTURE_SETTLE_MS: "300", ELECTRON_CAPTURE_EVENT_PROOF: eventProof, ELECTRON_CAPTURE_SEEK_MS: seek, ELECTRON_CAPTURE_STATIC_EQUIVALENT: seek ? "1" : "" };
  delete env.ELECTRON_RUN_AS_NODE;
  const r = spawnSync(process.env.ELECTRON_BIN, ["--disable-gpu", path.join(__dirname, "capture_html_argb.js")], { env, encoding: "utf8", timeout: 60000 });
  assert.strictEqual(r.status, 0, `${name}: ${r.error || r.stderr}`);
  const facts = JSON.parse(fs.readFileSync(proof, "utf8"));
  const picture = JSON.parse(fs.readFileSync(output, "utf8"));
  assert.strictEqual(picture["event proof acted"], facts["event proof acted"]);
  return { acted: facts["event proof acted"], unchanged: facts.page_state_unchanged, said: r.stdout.includes(LINE), at: t => JSON.parse(fs.readFileSync(path.join(dir, `${name}_t${t}.json`), "utf8")).pixels, pixels: picture.pixels };
}

try {
  const both = "<button>Go</button><input value='abc'>";
  const off = capture("off", both, "0");
  assert.deepStrictEqual([off.acted, off.unchanged, off.said], ["no", true, false]);
  const on = capture("on", both, "");
  assert.deepStrictEqual([on.acted, on.unchanged, on.said], ["yes", false, true]);
  assert.notDeepStrictEqual(on.pixels, off.pixels); // the picture itself was wrong
  const noButton = capture("no_button", "<input value='abc'>", "");
  assert.deepStrictEqual([noButton.acted, noButton.unchanged, noButton.said], ["no", true, false]);
  // At rest an animated page must equal the same page without the animation. (In the
  // middle of a scale Chromium's raster depends on the seek history, so no such check.)
  const panel = anim => `<style>@keyframes in { 0% { transform: translateY(10px) scale(0.985) } 100% { transform: none } }
    div { ${anim}; will-change: transform; margin: 10px; border: 1px solid #456; border-radius: 9px; font: 14px sans-serif }</style><div>Panels render with text</div>`;
  const rest = capture("rest", panel("animation: in 420ms both"), "0", "0,1000");
  const still = capture("still", panel("animation: none"), "0", "1000");
  const atRest = rest.at(1000);
  const apart = still.at(1000).filter((v, i) => v !== atRest[i]).length;
  assert.strictEqual(apart, 0);
  assert.notDeepStrictEqual(rest.at(0), still.at(1000));
  // The static equivalent must equal a page written by hand with the start values,
  // also for a pseudo element, and must not keep the script or the animation.
  const pseudo = x => `<style>@keyframes w { from { width: 20px } to { width: 90px } } p::before { content: ""; display: block; height: 9px; background: #369; ${x} }</style><p>x</p>`;
  const moving = capture("moving", panel("animation: in 420ms both") + pseudo("animation: w 400ms linear both") + "<script>document.body.dataset.x = 1</script>", "0", "0");
  const hand = capture("hand", panel("animation: none; transform: translateY(10px) scale(0.985)") + pseudo("width: 20px"), "0", "0");
  assert.deepStrictEqual(moving.at("0_static"), hand.at(0));
  const frozen = fs.readFileSync(path.join(dir, "moving_t0_static.html"), "utf8");
  assert.ok(!frozen.includes("<script"));
  const turning = (c, t) => JSON.parse(fs.readFileSync(path.join(dir, `${c}_t${t}.json`), "utf8")).turning;
  assert.deepStrictEqual([turning("rest", 0), turning("rest", 1000), turning("still", 1000)], [true, false, false]);
  console.log("capture_page_state_check: PASS");
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
