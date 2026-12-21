'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { spawnSync } = require('node:child_process');
const { proof, verifyMemory, checkNativeFiles, resultRecord, verifyRoleReceipt, resolveTemplateWorker, verifyFilePool, portable, managerInvocations } = require('./run-managed-windows-hello.cjs');

const sha = 'a'.repeat(64);
const output = 'hello-evidence.zip';
const pool = '[file-worker] completed_workers=1 failed_workers=0 failed_modules=0 unfinished=0 peak_live_workers=1/1 ledger=private';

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
    const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'managed-hello-proof.')));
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
    fs.writeFileSync(path.join(root, 'link.log'), pool + '\n');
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
        'worker_sha256=' + sha, 'worker_program=C:/owner/worker.exe'].join('\n');
    const expected = verifyRoleReceipt(receipt, config);
    const prefix = ['SIMPLE-BUILD-RUN-4', '1', '1', '1', 'bootstrap-local', 'local', '', 'C:/owner/work'];
    const template = program => [...prefix, program, sha, '1', '1'].join('\n');
    assert.equal(resolveTemplateWorker(template(expected.program), expected, path => path), expected.program);
    assert.throws(() => resolveTemplateWorker(template('C:/foreign/worker.exe'), expected, path => path), /worker differs/);
    assert.throws(() => resolveTemplateWorker(template(expected.program), { ...expected, digest: 'b'.repeat(64) },
        path => path), /worker differs/);
    assert.throws(() => verifyRoleReceipt(receipt, { ...config, 'runner-sha256': 'b'.repeat(64) }), /image role/);
    assert.throws(() => verifyRoleReceipt(receipt.replace('windows-msvc', 'linux-gnu'), config), /image role/);
    assert.throws(() => verifyRoleReceipt(receipt + '\ntarget=x86_64-pc-windows-msvc', config), /receipt field/);
});

test('requires one positive file-worker completion in the linked compile', () => {
    verifyFilePool(pool + '\r\n');
    for (const broken of ['', pool + '\n' + pool, pool.replace('completed_workers=1', 'completed_workers=0'),
        pool.replace('failed_workers=0', 'failed_workers=1'), pool.replace('unfinished=0', 'unfinished=1')]) {
        assert.throws(() => verifyFilePool(broken), /completed file-worker pool/);
    }
});

test('rejects ambient Node option hooks before any manager launch', { skip: process.platform !== 'win32' }, () => {
    const entry = path.join(__dirname, 'run-managed-windows-hello.cjs');
    const env = Object.fromEntries(Object.entries(process.env)
        .filter(([name]) => !/^(NODE_OPTIONS|NODE_PATH)$/i.test(name)));
    for (const result of [
        spawnSync(process.execPath, [entry], { env: { ...env, NODE_PATH: 'unused' }, encoding: 'utf8' }),
        spawnSync(process.execPath, ['--require', 'node:assert', entry], { env, encoding: 'utf8' }),
    ]) {
        assert.equal(result.status, 1);
        assert.match(result.stderr, /without preload options/);
    }
});

test('documents all independently pinned tool roles, including Git and the archiver', () => {
    const entry = path.join(__dirname, 'run-managed-windows-hello.cjs');
    const result = spawnSync(process.execPath, [entry, '--help'], { encoding: 'utf8' });
    assert.equal(result.status, 0);
    for (const role of ['compiler', 'runner', 'writer', 'template', 'clang', 'linker', 'tar', 'git']) {
        assert.match(result.stdout, new RegExp('--' + role + ' VALUE\\b'));
        assert.match(result.stdout, new RegExp('--' + role + '-sha256 VALUE\\b'));
    }
    for (const role of ['runtime', 'runtime-sha256', 'node-sha256', 'roles-receipt', 'roles-receipt-sha256']) {
        assert.match(result.stdout, new RegExp('--' + role + ' VALUE\\b'));
    }
});

test('requires absolute, independently pinned Git before accessing the fixture checkout',
    { skip: process.platform !== 'win32' }, () => {
        const entry = path.join(__dirname, 'run-managed-windows-hello.cjs');
        const env = Object.fromEntries(Object.entries(process.env)
            .filter(([name]) => !/^(NODE_OPTIONS|NODE_PATH)$/i.test(name)));
        const base = ['checkout', 'source', 'harness', 'output', 'memory-bytes', 'runtime', 'runtime-sha256',
            'node-sha256', 'roles-receipt', 'roles-receipt-sha256'];
        for (const role of ['compiler', 'runner', 'writer', 'template', 'clang', 'linker', 'tar']) {
            base.push(role, role + '-sha256');
        }
        const args = base.flatMap(name => ['--' + name, 'unused']);
        function refuses(extra, diagnostic) {
            const result = spawnSync(process.execPath, [entry, ...args, ...extra], { env, encoding: 'utf8' });
            assert.equal(result.status, 1);
            assert.match(result.stderr, diagnostic);
        }
        refuses([], /missing --git/);
        refuses(['--git', process.execPath], /missing --git-sha256/);
        for (const program of ['git.exe', '\\git.exe']) {
            refuses(['--git', program, '--git-sha256', sha], /absolute Windows executable path/);
        }
        refuses(['--git', process.execPath, '--git-sha256', sha], /input identity changed/);
    });

test('normalizes Windows manager paths to forward slashes for writer and runner', () => {
    assert.equal(portable('C:\\owner\\work\\job.sdn'), 'C:/owner/work/job.sdn');
    const { writerArgs, jobArgs } = managerInvocations({
        roles: {
            template: 'C:\\owner\\template.sdn',
            clang: 'C:\\tools\\clang.exe',
            linker: 'C:\\tools\\lld-link.exe',
            tar: 'C:\\Windows\\System32\\tar.exe',
        },
        node: 'C:\\Program Files\\nodejs\\node.exe',
        stage: 'C:\\work\\lane\\source',
        manifest: 'C:\\work\\lane\\job.sdn',
        state: 'C:\\work\\lane\\state',
        output: 'C:\\work\\lane\\published',
        config: {
            'memory-bytes': '2048',
            source: 'b'.repeat(40),
            'compiler-sha256': sha,
            'runtime-sha256': sha,
            'clang-sha256': sha,
            'linker-sha256': sha,
            'tar-sha256': sha,
        },
    });
    assert.equal(writerArgs[1], 'C:/owner/template.sdn');
    assert.equal(writerArgs[2], 'C:/Program Files/nodejs/node.exe');
    assert.equal(writerArgs[3], 'C:/work/lane/source');
    assert.equal(writerArgs[15], 'C:/work/lane/job.sdn');
    assert.deepEqual(jobArgs, [
        '--manifest', 'C:/work/lane/job.sdn',
        '--state', 'C:/work/lane/state',
        '--source-root', 'C:/work/lane/source',
        '--output-root', 'C:/work/lane/published',
    ]);
    for (const value of [writerArgs[1], writerArgs[2], writerArgs[3], writerArgs[15], ...jobArgs]) {
        assert.doesNotMatch(value, /\\/);
    }
});
