'use strict';

// Offline fixture data. No compiler, artifact download, or hosted trust.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const { before, after, test } = require('node:test');
const { verify } = require('../verify-queue-pilot-intake.cjs');

const root = fs.mkdtempSync(path.join(os.tmpdir(), 'queue-pilot-verify-test-'));
const repo = path.join(root, 'repo');
const workspace = path.resolve(__dirname, '../../..');
const digest = value => createHash('sha256').update(value).digest('hex');
const cli = 'a'.repeat(64), producer = 'b'.repeat(64), producerSource = 'c'.repeat(40);
let candidate, priorCandidate;

function git(cwd, ...args) {
    return execFileSync('git', ['-C', cwd, '-c', 'user.email=fixture@example.com', '-c', 'user.name=fixture',
        '-c', 'commit.gpgsign=false', ...args], { encoding: 'utf8' }).trimEnd();
}

before(() => {
    fs.mkdirSync(repo);
    git(repo, 'init', '-q');
    for (const name of [
        'doc/08_tracking/trace/features/queue_ctrl_pilot.sdn',
        'doc/06_spec/03_system/app/traceability/feature/queue_ctrl_reset_spec.md',
        'test/03_system/app/traceability/feature/queue_ctrl_reset_spec.spl',
        'src/app/queue_ctrl_pilot/controller_v1.spl',
    ]) {
        fs.mkdirSync(path.dirname(path.join(repo, name)), { recursive: true });
        fs.writeFileSync(path.join(repo, name), git(workspace, 'show', `HEAD:${name}`) + '\n');
    }
    git(repo, 'add', '.');
    git(repo, 'commit', '-qm', 'prior synthetic candidate inputs');
    priorCandidate = git(repo, 'rev-parse', 'HEAD');
    git(repo, 'commit', '--allow-empty', '-qm', 'new synthetic candidate with the same inputs');
    candidate = git(repo, 'rev-parse', 'HEAD');
    assert.equal(git(repo, 'rev-parse', `${candidate}^`), priorCandidate);
    assert.equal(git(repo, 'rev-parse', `${candidate}^{tree}`), git(repo, 'rev-parse', `${priorCandidate}^{tree}`));
});

after(() => fs.rmSync(root, { recursive: true, force: true }));

function fixture(variant = () => {}) {
    const dir = fs.mkdtempSync(path.join(root, 'control-'));
    const attempt = `queue_ctrl_pilot:${candidate}:trace-queue.fixture`;
    const authority = `  source_commit: "${candidate}"\n  compiler_source_commit: "${candidate}"\n`
        + `  producer_source_commit: "${producerSource}"\n  producer_phase: 3\n  producer_digest: "${producer}"\n`
        + `  cli_digest: "${cli}"\n`;
    const files = {
        'resolution-receipt.sdn': 'whole_test_cli_resolution:\n  schema: simple-whole-test-cli-resolution-v1\n'
            + authority + `  runtime_digest: "${'d'.repeat(64)}"\n  host_triple: "x86_64-unknown-linux-gnu"\n  status: resolved\n`,
        'sspec.sdn': 'whole_test_lane:\n  schema: simple-whole-test-lane-v1\n'
            + authority + '  lane: sspec\n  mode: interpreter\n  selected_provider: interpreter\n'
            + '  status: pass\n  exit_code: 0\n  dry_run: false\n  expected: 3\n  executed: 2\n'
            + '  passed: 2\n  failed: 0\n  skipped: 1\n  pending: 0\n',
        'gate.log': `TRACE_QUEUE source_sha=${candidate} executed_count=2 scenarios=S1,S2 result=pass`
            + ` worker_sha256=${cli} attempt_id=${attempt} evidence_ref=/fixture/build/whole-test-lanes/sspec/queue/trace-queue.fixture/result.trace-events.sdnstream\n`,
        result: 'simple-bdd-v1\n2\n0\n',
        'result.expectations': 'simple-bdd-expectations-v1\n10\n',
        'result.trace-events.sdnstream': ['S1 reset idle', 'S2 reset pending'].flatMap(name =>
            ['not_finished, phase: started', 'passed, phase: finished'].map(state =>
                `{at_micros: 1, attempt_id: "${attempt}", backend: interpreter, binary_digest: ${cli}, `
                + `case_name: "queue_ctrl_pilot > ${name}", host: x86_64-linux, outcome: ${state}, schema: simple.trace.case-event/v1}\n`)).join(''),
    };
    variant(files);
    for (const [name, bytes] of Object.entries(files)) fs.writeFileSync(path.join(dir, name), bytes);
    const intake = path.join(dir, 'trusted.sdn');
    fs.writeFileSync(intake, 'trusted_queue_pilot_intake:\n  schema: simple-queue-pilot-trusted-intake-v1\n'
        + '  scope: pilot-sspec\n  job_conclusion: success\n  repository: "ormastes/simple"\n'
        + '  run_id: 123\n  run_attempt: 1\n  artifact_id: 456\n  artifact_name: "whole-test-lane-sspec-123"\n'
        + `  source_commit: "${candidate}"\n  workflow_sha: "${'e'.repeat(40)}"\n  archive_sha256: "${'f'.repeat(64)}"\n`
        + `  resolution_sha256: "${digest(files['resolution-receipt.sdn'])}"\n  sspec_sha256: "${digest(files['sspec.sdn'])}"\n`
        + `  gate_sha256: "${digest(files['gate.log'])}"\n  result_sha256: "${digest(files.result)}"\n`
        + `  expectations_sha256: "${digest(files['result.expectations'])}"\n  events_sha256: "${digest(files['result.trace-events.sdnstream'])}"\n`);
    return { repo, 'candidate-sha': candidate, intake, 'evidence-dir': dir };
}

test('verified fixture matches the protected diagnostic reader', () => {
    // Deliberate draft-only control: the positive fixture now supplies an old receipt.
    assert.match(verify(fixture(files => {
        files['sspec.sdn'] = files['sspec.sdn'].replace(candidate, priorCandidate);
    })), /^QUEUE_PILOT_INTAKE .* transport=caller-verified$/);
});

test('wrong candidate is refused', () => {
    assert.throws(() => verify({ ...fixture(), 'candidate-sha': '9'.repeat(40) }), /source_commit mismatch/);
});

test('a tree identifier does not stand in for an exact candidate commit', () => {
    const prior = candidate;
    candidate = git(repo, 'rev-parse', `${candidate}^{tree}`);
    try {
        assert.throws(() => verify(fixture()), /candidate Git object must be a commit/);
    } finally {
        candidate = prior;
    }
});

test('stale candidate-bound SSpec receipt is refused even with matching file hash', () => {
    assert.throws(() => verify(fixture(files => {
        files['sspec.sdn'] = files['sspec.sdn'].replace(candidate, priorCandidate);
    })), /SSpec field source_commit mismatch/);
});

test('zero broad or pilot tally is refused', () => {
    assert.throws(() => verify(fixture(files => {
        // Keep every count consistent so only the nonzero requirement can
        // refuse a broad run that discovered one skipped case and ran none.
        files['sspec.sdn'] = files['sspec.sdn'].replace('expected: 3\n  executed: 2\n  passed: 2',
            'expected: 1\n  executed: 0\n  passed: 0');
    })), /invalid executed/);
    assert.throws(() => verify(fixture(files => { files.result = 'simple-bdd-v1\n0\n0\n'; })),
        error => /rule=R-QUEUE-TALLY/.test(error.stderr));
});

test('non-interpreter or non-passing qualification route is refused', () => {
    assert.throws(() => verify(fixture(files => {
        files['sspec.sdn'] = files['sspec.sdn'].replace('mode: interpreter', 'mode: native');
    })), /SSpec field mode mismatch/);
    assert.throws(() => verify(fixture(files => {
        files['sspec.sdn'] = files['sspec.sdn'].replace('status: pass', 'status: blocked');
    })), /SSpec field status mismatch/);
});

test('reusing a same-candidate Phase 4 producer requires exact CLI digest equality', () => {
    function copiedPhase4(files, producerDigest) {
        for (const name of ['resolution-receipt.sdn', 'sspec.sdn']) {
            files[name] = files[name].replace('producer_phase: 3', 'producer_phase: 4')
                .replace(`producer_source_commit: "${producerSource}"`, `producer_source_commit: "${candidate}"`)
                .replace(`producer_digest: "${producer}"`, `producer_digest: "${producerDigest}"`);
        }
    }
    assert.throws(() => verify(fixture(files => copiedPhase4(files, producer))), /producer and CLI digests must match/);
    assert.match(verify(fixture(files => copiedPhase4(files, cli))), /transport=caller-verified$/);
});

test('duplicate or mismatched managed attempt is refused', () => {
    assert.throws(() => verify(fixture(files => { files['gate.log'] += files['gate.log']; })), /one managed queue attempt/);
    assert.throws(() => verify(fixture(files => {
        files['result.trace-events.sdnstream'] = files['result.trace-events.sdnstream'].replaceAll('trace-queue.fixture', 'trace-queue.stale');
    })), /do not bind the managed attempt/);
    assert.throws(() => verify(fixture(files => {
        files['gate.log'] = files['gate.log'].replace('evidence_ref=/fixture/', 'evidence_ref=../');
    })), /invalid managed queue evidence reference/);
});

test('an original-looking attempt in the diagnostic replay subtree is refused', () => {
    assert.throws(() => verify(fixture(files => {
        files['gate.log'] = files['gate.log'].replace('/queue/trace-queue.', '/queue/replays/copied/trace-queue.');
    })), /invalid managed queue evidence reference/);
});

test('incorrect file digest or missing receipt is refused', () => {
    const args = fixture();
    fs.appendFileSync(path.join(args['evidence-dir'], 'result'), 'trailing\n');
    assert.throws(() => verify(args), /result digest mismatch/);
    fs.unlinkSync(path.join(args['evidence-dir'], 'result'));
    assert.throws(() => verify(args), /ENOENT/);
});

test('replacement refs cannot hide missing source-side mappings', () => {
    const firstTree = git(repo, 'rev-parse', `${candidate}^{tree}`);
    git(repo, 'rm', '-q', 'doc/08_tracking/trace/features/queue_ctrl_pilot.sdn');
    git(repo, 'commit', '-qm', 'remove candidate requirement');
    const broken = git(repo, 'rev-parse', 'HEAD');
    const alternate = git(repo, 'commit-tree', firstTree, '-m', 'alternate valid tree');
    git(repo, 'replace', broken, alternate);
    const prior = candidate;
    candidate = broken;
    try {
        assert.throws(() => verify(fixture()), error => /rule=R-QUEUE-MAPPING-S1/.test(error.stderr));
    } finally {
        candidate = prior;
        git(repo, 'replace', '-d', broken);
    }
});
