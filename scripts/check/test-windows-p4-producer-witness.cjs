'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { execFileSync } = require('node:child_process');
const { gitEnvironment } = require('./git-input-verifier.cjs');
const { phase3Origin, verifyTerminalTrace, writeTerminal, verifyExpectedSnapshot, verifyInputIndex, verifyX64Pe } = require('./run-windows-p4-producer-witness.cjs');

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

test('requires the separately approved physical source snapshot', () => {
    const expected = 'a'.repeat(64);
    verifyExpectedSnapshot(expected, expected);
    for (const wrong of ['', 'b'.repeat(64)]) {
        assert.throws(() => verifyExpectedSnapshot(wrong, expected), /independently pinned input/);
    }
    assert.throws(() => verifyExpectedSnapshot('', ''), /independently pinned input/);
});

test('refuses real Git ignored source and hidden tracked build inputs', t => {
    const temporary = fs.realpathSync(os.tmpdir());
    const root = fs.realpathSync(fs.mkdtempSync(path.join(temporary, 'p4-witness-inputs.')));
    t.after(() => {
        assert.equal(path.dirname(root), temporary);
        assert.match(path.basename(root), /^p4-witness-inputs\./);
        fs.rmSync(root, { recursive: true, force: true });
    });
    const config = path.join(root, 'empty.gitconfig');
    fs.writeFileSync(config, '', { flag: 'wx' });
    const env = { ...gitEnvironment(), GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: config };
    const git = args => execFileSync('git', ['--no-replace-objects', '-C', root, ...args],
        { env, encoding: 'utf8' });
    git(['init', '-q']);
    fs.mkdirSync(path.join(root, 'src/app'), { recursive: true });
    const tracked = 'src/app/tracked.spl';
    const ignored = 'src/app/private.spl';
    fs.writeFileSync(path.join(root, '.gitignore'), ignored + '\n');
    fs.writeFileSync(path.join(root, tracked), 'tracked\n');
    git(['add', '.gitignore', tracked]);
    git(['-c', 'user.name=Contract Fixture', '-c', 'user.email=fixture@example.invalid',
        '-c', 'commit.gpgSign=false', 'commit', '-qm', 'Fixture']);
    verifyInputIndex(git);
    fs.writeFileSync(path.join(root, ignored), 'ignored\n');
    assert.throws(() => verifyInputIndex(git), /ignored source.*private\.spl/);
    fs.unlinkSync(path.join(root, ignored));
    git(['update-index', '--skip-worktree', tracked]);
    fs.writeFileSync(path.join(root, tracked), 'changed\n');
    assert.throws(() => verifyInputIndex(git), /skipped or assumed-unchanged build input/);
    git(['update-index', '--no-skip-worktree', tracked]);
    git(['update-index', '--assume-unchanged', tracked]);
    assert.throws(() => verifyInputIndex(git), /skipped or assumed-unchanged build input/);
});

test('requires the stock products to be Windows x64 PE32+ executables', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'p4-witness-pe.'));
    const file = path.join(root, 'product.exe');
    t.after(() => {
        fs.unlinkSync(file);
        fs.rmdirSync(root);
    });
    const bytes = Buffer.alloc(1025);
    bytes.writeUInt16LE(0x5a4d);
    bytes.writeUInt32LE(128, 60);
    bytes.writeUInt32LE(0x4550, 128);
    bytes.writeUInt16LE(0x8664, 132);
    bytes.writeUInt16LE(1, 134);
    bytes.writeUInt16LE(2, 148);
    bytes.writeUInt16LE(0x20b, 152);
    fs.writeFileSync(file, bytes);
    verifyX64Pe(file);
    bytes.writeUInt16LE(0xaa64, 132);
    fs.writeFileSync(file, bytes);
    assert.throws(() => verifyX64Pe(file), /not a Windows x64 PE/);
    bytes.writeUInt16LE(0x8664, 132);
    bytes.writeUInt16LE(0x10b, 152);
    fs.writeFileSync(file, bytes);
    assert.throws(() => verifyX64Pe(file), /not a Windows x64 PE/);
});
