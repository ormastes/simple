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

function capture(name, body, eventProof) {
  const html = path.join(dir, name + ".html");
  const output = path.join(dir, name + ".json");
  const proof = path.join(dir, name + ".proof.json");
  fs.writeFileSync(html, "<!doctype html><body style='margin:0;background:#fff'>" + body);
  const env = { ...process.env, ELECTRON_CAPTURE_HTML: html, ELECTRON_CAPTURE_WIDTH: "240", ELECTRON_CAPTURE_HEIGHT: "80",
    ELECTRON_CAPTURE_OUTPUT: output, ELECTRON_CAPTURE_PROOF_PATH: proof, ELECTRON_CAPTURE_SETTLE_MS: "300", ELECTRON_CAPTURE_EVENT_PROOF: eventProof };
  delete env.ELECTRON_RUN_AS_NODE;
  const r = spawnSync(process.env.ELECTRON_BIN, ["--disable-gpu", path.join(__dirname, "capture_html_argb.js")], { env, encoding: "utf8", timeout: 60000 });
  assert.strictEqual(r.status, 0, `${name}: ${r.error || r.stderr}`);
  const facts = JSON.parse(fs.readFileSync(proof, "utf8"));
  const picture = JSON.parse(fs.readFileSync(output, "utf8"));
  assert.strictEqual(picture["event proof acted"], facts["event proof acted"]);
  return { acted: facts["event proof acted"], unchanged: facts.page_state_unchanged, said: r.stdout.includes(LINE), pixels: picture.pixels };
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
  console.log("capture_page_state_check: PASS");
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
