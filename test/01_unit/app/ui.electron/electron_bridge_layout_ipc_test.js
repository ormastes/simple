const assert = require('assert');
const fs = require('fs');
const Module = require('module');
const path = require('path');
const vm = require('vm');

const { electronWmInitScript } = require('../../../../src/app/ui.electron/bridge.js');

// 1. bridge.js: #wm-desktop must allow pointer pass-through while .wm-window accepts events.
{
  const wmScript = electronWmInitScript();
  assert(
    wmScript.includes('#wm-desktop{position:fixed;inset:0;overflow:hidden;isolation:isolate;pointer-events:none}'),
    'expected #wm-desktop CSS rule to include pointer-events:none'
  );
  assert(
    wmScript.includes('#wm-desktop .wm-window{position:absolute;display:flex;flex-direction:column;overflow:hidden;pointer-events:auto}'),
    'expected #wm-desktop .wm-window CSS rule to include pointer-events:auto'
  );
}

// 2. Focus, selection and scroll across renders: electron_page_morph_test.js (real page).

// 3. preload.js: action/list/select/input/focusin/keydown routing.
{
  const sentEnvelopes = [];
  const docListeners = {};
  const winListeners = {};
  let exposedApi = null;

  const origLoad = Module._load;
  Module._load = function(request, parent, isMain) {
    if (request === 'electron') {
      return {
        contextBridge: {
          exposeInMainWorld(name, api) {
            assert.strictEqual(name, 'simpleElectron');
            exposedApi = api;
          }
        },
        ipcRenderer: {
          send(channel, envelope) {
            assert.strictEqual(channel, 'simple-input');
            sentEnvelopes.push(envelope);
          }
        }
      };
    }
    return origLoad.apply(this, arguments);
  };

  global.window = {
    addEventListener(name, fn) {
      winListeners[name] = fn;
    }
  };
  global.document = {
    addEventListener(name, fn) {
      docListeners[name] = fn;
    }
  };

  const preloadPath = path.resolve(__dirname, '../../../../src/app/ui.electron/preload.js');
  delete require.cache[preloadPath];
  try {
    require(preloadPath);
  } finally {
    Module._load = origLoad;
  }

  assert(typeof winListeners.DOMContentLoaded === 'function');
  assert(exposedApi && typeof exposedApi.sendInput === 'function');
  winListeners.DOMContentLoaded();

  // Click on [data-action]
  docListeners.click({
    target: {
      closest(sel) {
        if (sel === '[data-action]') {
          return { getAttribute: attr => (attr === 'data-action' ? 'tab_nav_tabs_1' : '') };
        }
        return null;
      }
    }
  });
  assert.deepStrictEqual(sentEnvelopes.pop(), {
    type: 'input', target: 'electron', surface_id: 'main',
    event_type: 'action', target_id: '', key: '', value: 'tab_nav_tabs_1',
    x: 0, y: 0, dx: 0, dy: 0, button: ''
  });

  // Click on .list-item[data-index] inside .widget-list[id] (no [data-action])
  const fakeList = { id: 'sidebar_list' };
  const fakeListItem = {
    getAttribute: attr => (attr === 'data-index' ? '2' : ''),
    closest(sel) {
      return sel === '.widget-list[id]' ? fakeList : null;
    }
  };
  docListeners.click({
    target: {
      closest(sel) {
        if (sel === '[data-action]') return null;
        if (sel === '.list-item[data-index]') return fakeListItem;
        return null;
      }
    }
  });
  assert.deepStrictEqual(sentEnvelopes.pop(), {
    type: 'input', target: 'electron', surface_id: 'main',
    event_type: 'action', target_id: '', key: '', value: 'select_sidebar_list_2',
    x: 0, y: 0, dx: 0, dy: 0, button: ''
  });

  // Input event on <input id="search_input">
  const fakeInput = { tagName: 'INPUT', id: 'search_input', value: 'typed' };
  docListeners.input({
    target: {
      closest(sel) {
        return sel.includes('input[id]') ? fakeInput : null;
      }
    }
  });
  assert.deepStrictEqual(sentEnvelopes.pop(), {
    type: 'input', target: 'electron', surface_id: 'main',
    event_type: 'input', target_id: 'search_input', key: '', value: 'typed',
    x: 0, y: 0, dx: 0, dy: 0, button: ''
  });

  // Change event on <select id="mode_dropdown">
  const fakeSelect = { tagName: 'SELECT', id: 'mode_dropdown', selectedIndex: 1 };
  docListeners.change({
    target: {
      closest(sel) {
        return sel.includes('select[id]') ? fakeSelect : null;
      }
    }
  });
  assert.deepStrictEqual(sentEnvelopes.pop(), {
    type: 'input', target: 'electron', surface_id: 'main',
    event_type: 'action', target_id: '', key: '', value: 'select_mode_dropdown_1',
    x: 0, y: 0, dx: 0, dy: 0, button: ''
  });

  // Focusin on interactive control with id
  docListeners.focusin({
    target: {
      closest(sel) {
        return sel.includes('button[id]') ? { id: 'action_btn' } : null;
      }
    }
  });
  assert.deepStrictEqual(sentEnvelopes.pop(), {
    type: 'input', target: 'electron', surface_id: 'main',
    event_type: 'focus', target_id: 'action_btn', key: '', value: '',
    x: 0, y: 0, dx: 0, dy: 0, button: ''
  });

  // Keydown inside input/textarea/select: drop character keys, forward Escape and Tab
  const countBeforeFormKeys = sentEnvelopes.length;
  docListeners.keydown({
    key: 'a',
    target: { matches: sel => sel === 'input, textarea, select' }
  });
  docListeners.keydown({
    key: 'Enter',
    target: { matches: sel => sel === 'input, textarea, select' }
  });
  assert.strictEqual(sentEnvelopes.length, countBeforeFormKeys);

  docListeners.keydown({
    key: 'Escape',
    target: { matches: sel => sel === 'input, textarea, select' }
  });
  assert.strictEqual(sentEnvelopes.pop().key, 'Escape');

  docListeners.keydown({
    key: 'Tab',
    target: { matches: sel => sel === 'input, textarea, select' }
  });
  assert.strictEqual(sentEnvelopes.pop().key, 'Tab');

  // Keydown outside form control forwards character keys normally
  docListeners.keydown({
    key: 'j',
    target: { matches: () => false }
  });
  assert.strictEqual(sentEnvelopes.pop().key, 'j');

  delete global.window;
  delete global.document;
}

console.log('electron_bridge_layout_ipc_test ok');
