'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const test = require('node:test');
const adapter = require('../../../scripts/check/check-spipe-managed-host.cjs');
const { gitEnvironment, resolveExecutable, verifyGitInputs } = require('../../../scripts/check/git-input-verifier.cjs');

function sandbox(t) {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'spipe-managed-controls-'));
    t.after(() => fs.rmSync(directory, { recursive: true, force: true }));
    return directory;
}

function gitSource(t, name, content) {
    const checkout = sandbox(t);
    const git = resolveExecutable('git');
    const input = path.join(checkout, name);
    fs.mkdirSync(path.dirname(input), { recursive: true });
    fs.writeFileSync(input, content);
    const run = (...args) => execFileSync(git,
        ['--no-replace-objects', '-C', checkout, '-c', 'core.autocrlf=false', ...args],
        { env: gitEnvironment(), encoding: 'utf8' }).trim();
    run('init', '-q');
    run('add', '--', name);
    const commit = message => run('-c', 'user.name=SPipe Fixture', '-c', 'user.email=fixture@example.invalid',
        '-c', 'commit.gpgsign=false', 'commit', '-qm', message);
    commit('Reviewed input');
    return { checkout, git, gitSha256: adapter.sha(git), revision: run('rev-parse', 'HEAD'), run, commit, input };
}

test('only the selected final ledger profile marker is accepted', () => {
    for (const [profile, marker] of Object.entries(adapter.LEDGER_MARKERS)) {
        const stdout = 'ledger evidence\n' + marker + '\n';
        assert.equal(adapter.ledgerPassed(profile, 0, stdout), true);
        for (const [status, output] of [[1, stdout], [0, ''], [0, stdout + marker + '\n'],
            [0, stdout + 'trailing output\n'], [0, stdout.replace(marker, 'PASS SPipe unrelated')]]) {
            assert.equal(adapter.ledgerPassed(profile, status, output), false);
        }
    }
    assert.equal(adapter.ledgerPassed('concurrence', 0, adapter.LEDGER_MARKERS.settlement + '\n'), false);
});

test('published binary must match the exact task receipt', t => {
    const root = sandbox(t);
    const binary = path.join(root, 'spipe');
    const receipt = path.join(root, 'spipe.sdn');
    fs.writeFileSync(binary, 'artifact');
    fs.writeFileSync(receipt, ['SIMPLE-BUILD-RESULT-1', 'spipe', '1', 'a'.repeat(64), 'linux',
        'OK', '0', '0', '1', '1', '1', 'spipe', adapter.sha(binary)].join('\n') + '\n');
    adapter.verifyReceipt(receipt, binary);
    assert.throws(() => adapter.verifyReceipt(receipt, binary, 'spipe-dispatcher'), /BuildRunner receipt/);
    fs.writeFileSync(binary, 'replacement');
    assert.throws(() => adapter.verifyReceipt(receipt, binary), /BuildRunner receipt/);
});

test('TLS verification rejects missing versioned import or dependency', t => {
    const readelf = path.join(sandbox(t), 'readelf');
    fs.writeFileSync(readelf, 'fixture tool');
    const digest = adapter.sha(readelf);
    const symbol = '4: 0 0 FUNC GLOBAL DEFAULT UND SSL_connect@OPENSSL_3.0.0';
    const dynamic = '0 (NEEDED) [libssl.so.3]\n0 (NEEDED) [libcrypto.so.3]';
    const verify = (symbols, libraries) => {
        const output = [Buffer.from(symbols), Buffer.from(libraries)];
        return adapter.verifyTls(readelf, digest, 'spipe', () => output.shift());
    };
    assert.equal(verify(symbol, dynamic).toString(), symbol + '\n' + dynamic);
    assert.throws(() => verify('', dynamic), /SSL_connect/);
    assert.throws(() => verify(symbol, '0 (NEEDED) [libssl.so.3]'), /libcrypto.so.3/);
});

test('TLS verification rechecks readelf before the second launch', t => {
    const readelf = path.join(sandbox(t), 'readelf');
    fs.writeFileSync(readelf, 'tool');
    const digest = adapter.sha(readelf);
    let launches = 0;
    assert.throws(() => adapter.verifyTls(readelf, digest, 'spipe', () => {
        launches++;
        fs.writeFileSync(readelf, 'changed tool');
        return Buffer.from('symbol output');
    }), /supplied digest does not match/);
    assert.equal(launches, 1);
});

test('Git source members must match the review revision', t => {
    const stage = sandbox(t);
    const member = 'tracked.spl';
    const content = 'val actual = 1\n';
    const source = gitSource(t, member, content);
    fs.writeFileSync(path.join(stage, member), content);
    verifyGitInputs({ ...source, stage, inventory: [member] });
    fs.writeFileSync(path.join(stage, member), 'val altered = 2\n');
    assert.throws(() => verifyGitInputs({ ...source, stage, inventory: [member] }), /staged source differs/);
});

test('resolution receipt binds exact source, host and CLI', t => {
    const receipt = path.join(sandbox(t), 'resolution-receipt.sdn');
    const source = 'b'.repeat(40);
    const digest = 'a'.repeat(64);
    const passing = [
        'whole_test_cli_resolution:', '  schema: simple-whole-test-cli-resolution-v1',
        '  source_commit: "' + source + '"', '  compiler_source_commit: "' + source + '"',
        '  host_triple: "x86_64-unknown-linux-gnu"', '  cli_digest: "' + digest + '"',
        '  compiler_phase_floor: 3', '  producer_phase: 3', '  status: resolved', '',
    ].join('\n');
    fs.writeFileSync(receipt, passing);
    adapter.verifyResolutionReceipt(receipt, source, digest);
    for (const invalid of [passing.replace('source_commit: "' + source + '"', 'source_commit: "' + 'c'.repeat(40) + '"'),
        passing.replace('linux-gnu', 'windows-msvc'), passing.replace(digest, 'b'.repeat(64)),
        passing.replace('producer_phase: 3', 'producer_phase: 2'), passing + '  status: blocked\n']) {
        fs.writeFileSync(receipt, invalid);
        assert.throws(() => adapter.verifyResolutionReceipt(receipt, source, digest));
    }
});

test('host execution receipt never grants acceptance credit', t => {
    const filename = path.join(sandbox(t), 'host-ledger-result.sdn');
    for (const [passed, outcome, status] of [[true, 'pass', 0], [false, 'fail', 3]]) {
        const digest = 'b'.repeat(64);
        adapter.writeResult(filename, 'host-ledger', 'a'.repeat(40), status, passed,
            { resolution_receipt: digest }, 'concurrence');
        const fields = fs.readFileSync(filename, 'utf8').trimEnd().split('\n');
        assert.equal(fields.filter(field => field === 'acceptance_credit: none').length, 1);
        assert(fields.includes('host_check_outcome: "' + outcome + '"'));
        assert(fields.includes('source_scope: "selected-pinned-inventory"'));
        assert(fields.includes('ledger_exit: ' + status));
        assert(fields.includes('resolution_receipt_sha256: "' + digest + '"'));
    }
});

test('dispatcher receipt pins the reviewed submodule and grants no acceptance credit', t => {
    const filename = path.join(sandbox(t), 'submodule-dispatcher-result.sdn');
    const digest = 'b'.repeat(64);
    adapter.writeResult(filename, 'submodule-dispatcher', 'a'.repeat(40), 0, true, { dispatcher: digest });
    const fields = fs.readFileSync(filename, 'utf8').trimEnd().split('\n');
    assert(fields.includes('acceptance_credit: none'));
    assert(fields.includes('transport_outcome: "pass"'));
    assert(fields.includes('submodule_source_sha: "e3f82e2c748fd87f07c7acdee194d5e66d500697"'));
    assert(fields.includes('dispatcher_sha256: "' + digest + '"'));
});

test('dispatcher TAP requires the three pinned unskipped cases in order', () => {
    const first = 'native artifact dispatch preserves argv, cwd, streams and status for one hop';
    const second = 'native artifact dispatch requires an explicit absolute host';
    const third = 'native artifact dispatch checks the operation before the host';
    const footer = '# tests 3\n# pass 3\n# fail 0\n# cancelled 0\n# skipped 0\n# todo 0\n';
    const transcript = names => 'TAP version 13\n# Verified native CLI synthetic format fixture\n' +
        names.map((name, index) => '# Subtest: ' + name + '\nok ' + (index + 1) + ' - ' + name +
            '\n  ---\n  duration_ms: 1\n  ...\n').join('') + '1..3\n' + footer;
    const passing = transcript([first, second, third]);
    assert.equal(adapter.transportPassed(0, passing), true);
    assert.equal(adapter.transportPassed(1, passing), false);
    for (const invalid of ['', footer, passing.replace('TAP version 13', 'TAP version 12'),
        passing.replace('1..3\n', ''), passing.replace('1..3\n', '1..3\n1..3\n'),
        passing.replace('ok 2 - ' + second, 'not ok 2 - ' + second),
        passing.replace('ok 3 - ' + third, 'ok 3 - ' + third + '\nnot ok 4 - unexpected'),
        passing.replace('ok 2 - ' + second, 'ok 1 - ' + second),
        transcript([first + ' # SKIP', second, third]),
        transcript([first, second + ' # TODO later', third]),
        transcript([first, 'native artifact dispatch checks an unrelated operation', third]),
        transcript([second, first, third]),
        transcript([first, first, third]),
        passing.replace('tests 3', 'tests 0'), passing.replace('skipped 0', 'skipped 1'),
        passing.replace('todo 0', 'todo 1'), passing + '# pass 3\n', passing + '# pass invalid\n',
        passing.replace('# cancelled 0\n', '')]) {
        assert.equal(adapter.transportPassed(0, invalid), false);
    }
});

test('dispatcher inventory uses a separate fixed Git source', () => {
    const args = { role: 'submodule-dispatcher', checkout: 'super', 'source-revision': 'a'.repeat(40),
        'submodule-checkout': 'spipe' };
    const stage = '/stage';
    const root = ['src/lib/owner.spl', adapter.COMPILER];
    const module = [...adapter.SUBMODULE_FILES];
    const calls = [];
    adapter.verifySelectedInputs(args, stage, [...root, ...module], 'git', 'hash', options => calls.push(options));
    assert.deepEqual(calls, [
        { checkout: 'spipe', revision: adapter.SUBMODULE_COMMIT, stage, inventory: module,
            git: 'git', gitSha256: 'hash', prefix: adapter.SUBMODULE_ROOT },
        { checkout: 'super', revision: args['source-revision'], stage, inventory: [root[0]],
            git: 'git', gitSha256: 'hash' },
    ]);
    for (const invalid of [[...root, ...module.slice(0, -1)], [...root, ...module, adapter.DISPATCH_GATE]]) {
        assert.throws(() => adapter.verifySelectedInputs(args, stage, invalid, 'git', 'hash'),
            /exact reviewed submodule/);
    }
});

test('dispatcher Git mount verifies original paths and bytes despite replace refs', t => {
    const stage = sandbox(t);
    const name = adapter.DISPATCH_GATE;
    const staged = path.join(stage, name);
    const content = 'test fixture bytes\n';
    const changed = 'changed fixture bytes\n';
    const source = gitSource(t, name.slice(adapter.SUBMODULE_ROOT.length), content);
    fs.mkdirSync(path.dirname(staged), { recursive: true });
    fs.writeFileSync(staged, content);
    fs.writeFileSync(source.input, changed);
    source.run('add', '.');
    source.commit('Replacement input');
    source.run('replace', source.revision, source.run('rev-parse', 'HEAD'));
    const options = { ...source, stage, inventory: [name], prefix: adapter.SUBMODULE_ROOT };
    verifyGitInputs(options);
    fs.writeFileSync(staged, changed);
    assert.throws(() => verifyGitInputs(options), /staged source differs/);
});

test('unlisted staged import is refused', t => {
    const stage = sandbox(t);
    fs.writeFileSync(path.join(stage, 'declared.spl'), '');
    adapter.verifyStageLayout(stage, ['declared.spl']);
    fs.writeFileSync(path.join(stage, 'unlisted.spl'), '');
    assert.throws(() => adapter.verifyStageLayout(stage, ['declared.spl']), /unlisted file/);
});

test('worker environment preserves the managed route', t => {
    const runtime = sandbox(t);
    const authority = path.join(runtime, 'authority');
    fs.writeFileSync(authority, 'authority fixture');
    const digest = adapter.sha(authority);
    const args = { role: 'host-ledger', tools: authority, runtime, snapshot: authority, readelf: authority,
        'tools-sha': digest, 'snapshot-sha': digest, 'readelf-sha': digest };
    assert.throws(() => adapter.admittedEnv(args, { LD_PRELOAD: '/fictional/provider.so' }),
        /loader and compiler search overrides/);
    const overrides = { SIMPLE_FILE_WORKERS: '0', SIMPLE_PARSE_SHARDING: '1', SIMPLE_HIR_SHARDING: '1',
        SIMPLE_MIR_SHARDING: '0', SIMPLE_LINK_OBJECTS: 'external-provider', SIMPLE_NO_STUB_FALLBACK: '0',
        SIMPLE_ALLOW_PHASED_DEBUG_BUILD: '1', NODE_OPTIONS: '--inspect', NODE_PATH: '/fictional/modules',
        NODE_V8_COVERAGE: '/fictional/coverage' };
    const actual = adapter.admittedEnv(args, overrides);
    assert.equal(actual.SIMPLE_FILE_WORKERS, '1');
    assert.equal(actual.SIMPLE_NO_STUB_FALLBACK, '1');
    assert.equal(actual.SIMPLE_NO_BOOTSTRAP_DELEGATE, '1');
    for (const key of Object.keys(overrides).filter(name => !['SIMPLE_FILE_WORKERS', 'SIMPLE_NO_STUB_FALLBACK'].includes(name))) {
        assert.equal(Object.hasOwn(actual, key), false);
    }
});

test('qualification and worker preserve the managed argument contracts', () => {
    const common = ['--tools', '/host/authority', '--runtime', '/host/runtime', '--snapshot', '/host/snapshot',
        '--compiler-sha', 'a'.repeat(64), '--tools-sha', 'b'.repeat(64), '--snapshot-sha', 'c'.repeat(64)];
    const mode = adapter.parseCli(['worker', ...common, '--readelf=/host/readelf', '--readelf-sha', 'd'.repeat(64)]);
    assert.equal(mode.mode, 'worker');
    assert.equal(mode.args.role, 'host-ledger');
    assert.equal(mode.args.threads, '2');
    assert.equal(mode.args.readelf, '/host/readelf');

    const qualify = ['qualify', ...common, '--stage', '/stage', '--work', '/work', '--runner', '/host/runner',
        '--writer', '/host/writer', '--template', '/host/template', '--checkout', '/source',
        '--memory-bytes', '9007199254740993', '--source-revision', 'a'.repeat(40), '--runner-sha', 'a'.repeat(64),
        '--writer-sha', 'b'.repeat(64), '--template-sha', 'c'.repeat(64)];
    const leaf = adapter.parseCli([...qualify, '--role', 'submodule-dispatcher', '--submodule-checkout', '/spipe',
        '--resolution-receipt', '/host/resolution-receipt.sdn', '--threads', '03']);
    assert.equal(leaf.mode, 'qualify');
    assert.equal(leaf.args.role, 'submodule-dispatcher');
    assert.equal(leaf.args['submodule-checkout'], '/spipe');
    assert.equal(leaf.args['resolution-receipt'], '/host/resolution-receipt.sdn');
    assert.equal(leaf.args['memory-bytes'], '9007199254740993');
    assert.equal(leaf.args.threads, '3');
    assert.throws(() => adapter.parseCli(['worker', ...common, '--stage', '/stage']), /Unknown option/);
    assert.throws(() => adapter.parseCli([...qualify, '--threads', '1.5']), /must be an integer/);

    const script = require.resolve('../../../scripts/check/check-spipe-managed-host.cjs');
    const output = execFileSync(process.execPath, [script, 'qualify', '--help'], { encoding: 'utf8' });
    assert.match(output, /^Usage: node .* qualify .*--source-revision/);
    assert.match(output, /--submodule-checkout/);
});
