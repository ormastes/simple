#!/usr/bin/env node
'use strict';

// "Copied" is a promise to the user: it is shown only after the clipboard took the text.

const assert = require('assert');
const fs = require('fs');
const path = require('path');
const vm = require('vm');

const file = path.join(__dirname, '../../../../src/app/ui.web/wm.js');
const source = fs.readFileSync(file, 'utf8');

function managerWith(clipboard) {
  const context = vm.createContext({
    navigator: { clipboard }, console, setTimeout: () => 0, clearTimeout: () => {},
    document: { addEventListener: () => {} }, window: { addEventListener: () => {} }
  });
  const Manager = vm.runInContext(source + '\n;SimpleWindowManager', context, { filename: file });
  const manager = Object.create(Manager.prototype);
  manager.messages = [];
  manager._showSystemHud = (label, detail) => manager.messages.push(label + ': ' + detail);
  manager._sendWindowCmd = () => {};
  manager._markWindowContextActionFeedback = () => {};
  manager._windowContextMenu = { dataset: { windowId: 'w1', windowTitle: 'Notes' } };
  manager._qualityReportText = () => 'Score: 90%';
  return manager;
}

const copies = {
  title: manager => manager._activateWindowContextAction('copy_title', 'w1'),
  report: manager => manager._copyQualityReport()
};

async function main() {
  for (const [name, copy] of Object.entries(copies)) {
    let taken = '';
    let finish;
    let manager = managerWith({ writeText: text => new Promise(resolve => { finish = () => { taken = text; resolve(); }; }) });
    copy(manager);
    await new Promise(setImmediate);
    assert.ok(!manager.messages.join().includes('Copied'), name + ': nothing is promised before the text arrived');
    finish();
    await new Promise(setImmediate);
    assert.ok(taken !== '');
    assert.ok(manager.messages.join().includes('Copied'), name + ': says so afterwards');

    for (const refusing of [{ writeText: () => Promise.reject(new Error('NotAllowedError')) }, undefined]) {
      manager = managerWith(refusing);
      copy(manager);
      await new Promise(setImmediate);
      assert.ok(!manager.messages.join().includes('Copied'), name + ': a refused copy is not called copied');
      assert.ok(manager.messages.join().includes('Copy failed'), name + ': a refused copy is said');
    }
  }
  console.log('wm_copied_message_test: PASS');
}

main().catch(error => { console.error(error); process.exit(1); });
