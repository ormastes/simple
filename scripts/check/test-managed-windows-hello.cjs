'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { proof, verifyMemory, checkNativeFiles, resultRecord, verifyRoleReceipt } = require('./run-managed-windows-hello.cjs');

const sha = 'a'.repeat(64);
const output = 'hello-evidence.zip';

test('requires the exact verified manager artifact and a successful settled Windows job', () => {
    const rows = ['SIMPLE-BUILD-RESULT-1', 'hello', '1', sha, 'windows', 'OK', '0',
        'unused', 'unused', 'unused', '1', output, sha];
    const memory = proof(rows.join('\n'), sha, '2048');
    assert.equal(memory.root, path.join('attempts', 'hello', '1', 'windows'));
    assert.throws(() => proof(rows.join('\n'), 'b'.repeat(64), '2048'), /result receipt/);
    for (const [index, value] of [[2, '0'], [4, '..\\foreign'], [6, '1'], [10, '0'], [11, 'other.zip']]) {
        const broken = rows.slice();
        broken[index] = value;
        assert.throws(() => proof(broken.join('\n'), sha, '2048'), /result receipt/);
    }
    const memoryRows = Object.entries(memory.content).map(([key, value]) => key + '=' + value);
    memoryRows.push('observed_peak_bytes=1');
    verifyMemory(memoryRows.join('\r\n'), memory.content);
    assert.throws(() => verifyMemory(memoryRows.join('\n').replace('job-memory', 'none'), memory.content),
        /JobObject memory/);
    assert.throws(() => verifyMemory(memoryRows.slice(1).join('\n'), memory.content), /JobObject memory/);
});

test('requires x64 native artifact shapes and binds the exact Hello bytes', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'managed-hello-proof.'));
    for (const name of ['hello.obj', 'hello.exe', 'hello.stdout', 'object.log', 'link.log']) {
        t.after(() => fs.unlinkSync(path.join(root, name)));
        fs.writeFileSync(path.join(root, name), 'fixture');
    }
    t.after(() => fs.rmdirSync(root));
    const object = Buffer.alloc(24);
    object.writeUInt16LE(0x8664);
    fs.writeFileSync(path.join(root, 'hello.obj'), object);
    const exe = Buffer.alloc(1025);
    exe.writeUInt16LE(0x5a4d);
    exe.writeUInt32LE(64, 60);
    exe.writeUInt32LE(0x4550, 64);
    exe.writeUInt16LE(0x8664, 68);
    fs.writeFileSync(path.join(root, 'hello.exe'), exe);
    fs.writeFileSync(path.join(root, 'hello.stdout'), 'hello\r\n');
    checkNativeFiles(root);
    const expected = { source: 'b'.repeat(40), compiler: sha, runtime: sha };
    const original = resultRecord(root, expected);
    assert.match(original, /executed_count: 1/);
    fs.writeFileSync(path.join(root, 'hello.stdout'), 'hello\n');
    checkNativeFiles(root);
    assert.notEqual(resultRecord(root, expected), original);
    fs.writeFileSync(path.join(root, 'hello.stdout'), 'hello\r\nhello\r\n');
    assert.throws(() => checkNativeFiles(root), /stdout/);
    fs.writeFileSync(path.join(root, 'hello.obj'), '');
    assert.throws(() => checkNativeFiles(root), /COFF/);
});

test('requires the separately pinned Windows manager images role', () => {
    const config = Object.fromEntries(['runner', 'writer', 'template', 'clang', 'linker']
        .map(name => [name + '-sha256', sha]));
    const receipt = ['format=SIMPLE-PROVISIONAL-IMAGES-1', 'stage=manager', 'diagnostic_only=1',
        'target=x86_64-pc-windows-msvc', 'builder_sha256=' + sha, 'manifest_sha256=' + sha,
        'template_sha256=' + sha, 'compiler_tool_digest=' + sha, 'linker_tool_digest=' + sha,
        'worker_sha256=' + sha].join('\n');
    verifyRoleReceipt(receipt, config);
    assert.throws(() => verifyRoleReceipt(receipt, { ...config, 'runner-sha256': 'b'.repeat(64) }), /image role/);
    assert.throws(() => verifyRoleReceipt(receipt.replace('windows-msvc', 'linux-gnu'), config), /image role/);
    assert.throws(() => verifyRoleReceipt(receipt + '\ntarget=x86_64-pc-windows-msvc', config), /receipt field/);
});
