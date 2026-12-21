'use strict';

const assert = require('node:assert/strict');
const { spawnSync, execFileSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');

const root = path.resolve(__dirname, '../../..');
const gate = 'scripts/fpga/run-rv32-nvme-wave-spec.shs';
const fixture = 'caret_rv32_wave_spec.spl';
const scenario = 'projects source-bound reduced RV32 waveform coverage (J08)';
const passing = 'Files:   1 discovered, 1 executed\nResults: 1 total, 1 passed, 0 failed\n';

function sha256(file) {
    return createHash('sha256').update(fs.readFileSync(file)).digest('hex');
}

function fixtureRepo(t, summary, afterRun = '') {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'wave-execution-'));
    t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
    const checkout = path.join(dir, 'candidate');
    const wave = path.join(dir, 'wave');
    fs.mkdirSync(checkout);
    fs.mkdirSync(wave);
    for (const relative of [
        gate,
        'scripts/fpga/verify-rv32-nvme-wave-spec.cjs',
        'scripts/check/run-whole-test-lanes.shs',
        'scripts/lib/host.shs',
    ]) {
        const destination = path.join(checkout, relative);
        fs.mkdirSync(path.dirname(destination), { recursive: true });
        fs.copyFileSync(path.join(root, relative), destination);
    }
    const git = (...args) => execFileSync('git', args, { cwd: checkout, encoding: 'utf8' }).trim();
    git('init', '-q');
    git('add', '.');
    git('-c', 'user.name=Wave Fixture', '-c', 'user.email=wave@example.invalid',
        '-c', 'commit.gpgsign=false', 'commit', '-qm', 'fixture');
    const revision = git('rev-parse', 'HEAD');
    const spec = path.join(wave, fixture);
    fs.writeFileSync(spec, `describe "Wave":\n    it "${scenario}":\n        step("fixture")\n`);
    const waveformReceipt = path.join(wave, 'receipt.sdn');
    fs.writeFileSync(waveformReceipt, [
        'schema: "simple.language-reference-j08-wave-evidence/v2"',
        `checkout_head: "${revision}"`,
        'files: [',
        `  { name: "${fixture}", sha256: "${sha256(spec)}" },`,
        ']',
    ].join('\n'));

    const cli = path.join(dir, 'mock-cli');
    fs.writeFileSync(cli, [
        '#!/bin/sh', 'set -eu',
        '[ "$#" -eq 4 ] && [ "$1" = test ] && [ "$3" = --mode=interpreter ] && [ "$4" = --no-db ]',
        '[ -d "$2" ] && cmp -s "$2/caret_rv32_wave_spec.spl" "$WAVE_MOCK_ORIGINAL"',
        'cmp -s "$SIMPLE_BINARY" "$0" && cmp -s "$SIMPLE_TEST_BINARY" "$0"',
        'printf "invoked\\n"',
        "cat <<'SUMMARY'", summary.trimEnd(), 'SUMMARY',
        afterRun, '',
    ].join('\n'), { mode: 0o700 });
    const cliDigest = sha256(cli);
    const waveDigest = sha256(waveformReceipt);
    const execution = path.join(wave, 'caret-run');
    const run = (digest = cliDigest, env = {}) => spawnSync('sh', [
        gate, wave, waveDigest, cli.replaceAll('\\', '/'), digest,
    ], {
        cwd: checkout,
        encoding: 'utf8',
        env: { ...process.env, WAVE_MOCK_ORIGINAL: spec.replaceAll('\\', '/'), ...env },
    });
    return { run, revision, execution, cliDigest, waveDigest, spec };
}

test('one interpreter pass publishes the exact receipt', t => {
    const f = fixtureRepo(t, passing);
    const run = f.run();
    assert.equal(run.status, 0, run.stderr);
    const log = path.join(f.execution, 'sspec.log');
    const receipt = fs.readFileSync(path.join(f.execution, 'receipt.sdn'), 'utf8');
    for (const line of [
        `source_revision: "${f.revision}"`,
        `cli_sha256: "${f.cliDigest}"`,
        `waveform_receipt_sha256: "${f.waveDigest}"`,
        `fixture_sha256: "${sha256(f.spec)}"`,
        `log_sha256: "${sha256(log)}"`,
        'mode: "interpreter"',
        `scenario: "${scenario}"`,
        'executed_count: 1',
        'passed_count: 1',
    ]) assert.ok(receipt.split('\n').includes(line), line);
    assert.notEqual(f.run().status, 0);
    assert.equal(fs.readFileSync(path.join(f.execution, 'receipt.sdn'), 'utf8'), receipt);
});

for (const [name, summary, afterRun, invalidDigest, reason, env] of [
    ['empty summary', '', '', undefined, /exactly one executed/],
    ['zero execution', 'Files:   1 discovered, 0 executed\nResults: 0 total, 0 passed, 0 failed', '', undefined, /exactly one executed/],
    ['extra files', passing.replace('1 discovered, 1 executed', '2 discovered, 2 executed'), '', undefined, /exactly one executed/],
    ['wrong CLI digest', passing, '', 'f'.repeat(64), /SHA-256 mismatch before/],
    ['inherited dry-run digest', passing, '', '0'.repeat(64), /SHA-256 mismatch before/, { _host_dry: '1' }],
    ['changed generated fixture', passing, 'printf changed >>"$WAVE_MOCK_ORIGINAL"', undefined, /verification failed after/],
    ['changed staged fixture', passing, 'printf changed >>"$2/caret_rv32_wave_spec.spl"', undefined, /staged fixture SHA-256 mismatch after/],
    ['changed CLI', passing, 'printf changed >>"$0"', undefined, /SHA-256 mismatch after/],
]) {
    test(`rejects ${name} and retains the refusal log`, t => {
        const f = fixtureRepo(t, summary, afterRun);
        const run = f.run(invalidDigest, env);
        assert.equal(run.status, 1, run.error?.message ?? run.stderr);
        assert.match(run.stderr, reason);
        assert.match(fs.readFileSync(path.join(f.execution, 'gate.log'), 'utf8'), reason);
        const log = fs.readFileSync(path.join(f.execution, 'sspec.log'), 'utf8');
        assert.equal(log.includes('invoked'), !invalidDigest);
        assert.equal(fs.existsSync(path.join(f.execution, 'receipt.sdn')), false);
    });
}
