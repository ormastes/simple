"use strict";
// Write a scratch .spl that evaluates the real legacy fallback sheet (the first
// part of app.ui.web.html generate_css). The only change to the copied source is
// StringBuilder -> [text], because StringBuilder.push fails under `simple run`
// ("mutating method on a non-variable receiver", 2026-12-22). responsive_css is
// left out: its rules apply only below 840 px (inactive in the 1440 px gallery),
// and importing it overflows the stack of `simple run`.

const fs = require("fs");
const path = require("path");

function legacyScript(repo, outputs) {
  const read = f => fs.readFileSync(path.join(repo, "src/app/ui.web", f), "utf8").replace(/\r\n/g, "\n");
  const replace = (src, from, to) => { if (!src.includes(from)) throw new Error("legacy css source changed, missing: " + from); return src.split(from).join(to); };
  let main = read("html_css_legacy.spl");
  main = replace(main, "use common.string_builder.{StringBuilder}\n", "");
  main = replace(main, "use app.ui.web.html_css_legacy_wm.{append_legacy_wm_css}\n", "");
  main = replace(main, "val parts = StringBuilder.new()", "var parts: [text] = []");
  main = replace(main, "    append_legacy_wm_css(parts, ", "    parts = append_legacy_wm_css(parts, ");
  main = replace(main, "parts.to_text()", 'parts.join("")');
  let wm = read("html_css_legacy_wm.spl");
  wm = wm.slice(wm.indexOf("pub fn append_legacy_wm_css"));
  wm = replace(wm, "(parts: StringBuilder, ", "(input: [text], ");
  wm = wm.replace(/(accent_rgb: text, panel_bg: text, hover_bg: text)\):/, "$1) -> [text]:\n    var parts = input");
  wm = wm.trimEnd() + "\n    parts\n";
  const jobs = Object.entries(outputs).map(([theme, out]) =>
    `    if not write_file("${out}", generate_legacy_fallback_css("${theme}")):\n        return 1\n    print "Wrote legacy css ${theme}"\n`).join("");
  const uses = "use std.io_runtime.{write_file}\n";
  return `${uses}${main}\n${wm}\nfn main() -> i64:\n${jobs}    print "legacy done"\n    0\n`;
}

module.exports = { legacyScript };
