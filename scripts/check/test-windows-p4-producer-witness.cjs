'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { phase3Origin, verifyTerminalTrace, writeTerminal } = require('./run-windows-p4-producer-witness.cjs');

test('rejects missing, out-of-order and unsuccessful stock P4 terminal traces', () => {
    const rows = ['[build-phase3-phase4] build-mode=file (stock)',
        '=== [P4b:cli-release] Building Stage 4 Release CLI (/c/bin/simple.exe) ===',
        '=== [P4b:simple_test_runner] Building Stage 5 tool (/c/essentials/simple_test_runner.exe) ===',
        '=== [P4b:simple_build_runner] Building Stage 5 tool (/c/essentials/simple_build_runner.exe) ===',
        '=== [P4b] PASS ===', '=== [P4] PASS ==='];
    verifyTerminalTrace(rows.join('\r\n'));
    for (const broken of [rows.slice(0, -1), rows.filter((_, i) => i !== 2),
        [...rows, 'failure after stale PASS'], [rows[0], rows[1], rows[3], rows[2], ...rows.slice(4)],
        ['build-mode=shard', ...rows.slice(1)], [rows[0], rows[1], ...rows.slice(1)]]) {
        assert.throws(() => verifyTerminalTrace(broken.join('\n')), /terminal producer evidence|finish ordinary file mode/);
    }
});

test('rejects a producer whose Windows Phase 3 role or bytes disagree', () => {
    const hash = 'a'.repeat(64);
    const source = 'b'.repeat(40);
    const record = [
        'provenance:', '  schema: simple-win-stage-provenance/1', '  stage: stage3', '  phase: 3',
        '  cli_role: bootstrap_only', '  target: x86_64-pc-windows-msvc', '  abi: msvc',
        '  asset_sha256: ' + hash, '  phase3_bootstrap_sha256: ' + hash, '  source_commit: ' + source,
    ].join('\n');
    assert.equal(phase3Origin(record, hash), source);
    assert.throws(() => phase3Origin(record, 'c'.repeat(64)), /wrong Windows Phase 3/);
    assert.throws(() => phase3Origin(record.replace('stage: stage3', 'stage: stage4'), hash), /wrong Windows Phase 3/);
    assert.throws(() => phase3Origin(record + '\n  phase: 3', hash), /duplicate Windows producer/);
});

test('publishes a witness without overwriting previous evidence or creating PHASE', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'windows-p4-witness.'));
    const file = path.join(root, 'terminal-producer.sdn');
    t.after(() => {
        for (const name of ['terminal-producer.sdn', 'terminal-producer.sdn.new']) {
            const filename = path.join(root, name);
            if (fs.existsSync(filename)) fs.unlinkSync(filename);
        }
        fs.rmdirSync(root);
    });
    writeTerminal(file, { status: 'original' });
    assert.throws(() => writeTerminal(file, { status: 'replacement' }), { code: 'EEXIST' });
    assert.equal(fs.readFileSync(file, 'utf8'), 'status: "original"\n');
    assert.equal(fs.existsSync(path.join(root, 'PHASE')), false);
});
