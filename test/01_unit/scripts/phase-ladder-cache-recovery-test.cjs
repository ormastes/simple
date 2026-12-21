'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const { spawnSync } = require('node:child_process');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { recoveryContext, discover, receiptArtifact, sourceReceipt, currentHandoff } =
    require('../../../scripts/check/verify-phase-ladder-cache-recovery.cjs');

const repository = 'ormastes/simple';
const branch = 'release/1.0.0';
const ref = 'refs/heads/' + branch;
const source = 'a'.repeat(40);
const workflowSha = 'b'.repeat(40);
const inputHash = 'c'.repeat(64);
const key = 'phase-ladder-cache-v1-linux-x86_64-' + inputHash + '-100-r2-1';
const env = {
    GITHUB_REPOSITORY: repository, GITHUB_REF: ref, GITHUB_REF_PROTECTED: 'true', GITHUB_EVENT_NAME: 'workflow_dispatch',
    GITHUB_SHA: '1'.repeat(40), GITHUB_RUN_ID: '200', GITHUB_RUN_ATTEMPT: '1', PRIOR_RUN: '100', RECOVERY_PERMITTED: 'true',
    SOURCE: source, COMPILER_INPUT_HASH: inputHash,
};
const prefix = 'repos/' + repository;
const runPath = prefix + '/actions/runs/100';
const jobsPath = runPath + '/attempts/1/jobs?per_page=100';
const artifactsPath = runPath + '/artifacts?per_page=100';
const cachePath = prefix + '/actions/caches?' + new URLSearchParams({ key, per_page: '100' });
const artifactPath = prefix + '/actions/artifacts/300';
const receiptName = 'bootstrap-ladder-receipts-linux-x86_64-r1';
const step = (name, conclusion = 'success') => ({ name, status: 'completed', conclusion });

function fixture() {
    const repo = { id: 10, full_name: repository };
    const run = {
        id: 100, run_attempt: 1, workflow_id: 20, status: 'completed', conclusion: 'failure',
        event: 'workflow_dispatch', path: '.github/workflows/phase-ladder.yml', head_branch: branch,
        repository: repo, head_repository: repo, head_sha: workflowSha,
    };
    const native = (rung, conclusion, steps) => ({
        name: 'rung' + rung + ' / rung ' + rung + ' linux-x86_64', conclusion, status: 'completed',
        run_id: 100, run_attempt: 1, head_sha: workflowSha,
        steps: [...steps, step('Proven handoffs (any run)', 'skipped'), step('Restore incremental build cache', 'skipped')],
    });
    const r1 = native(1, 'success', [step('Climb one phase'),
        step('Retain tiny attempt receipts (no compiler or cache)'), step('Detect retained proven handoffs')]);
    const r2 = native(2, 'failure', [step('Previous rungs\' handoffs'), { ...step('Save incremental build cache'), started_at: '2026-12-21T04:43:40Z', completed_at: '2026-12-21T04:43:52Z' }]);
    const trusted = { protected: true, commit: { sha: 'd'.repeat(40) } };
    const comparison = { status: 'ahead' };
    const receipt = {
        id: 300, name: receiptName, expired: false, size_in_bytes: 335, digest: 'sha256:' + 'e'.repeat(64),
        workflow_run: { id: 100, repository_id: 10, head_repository_id: 10, head_sha: workflowSha },
    };
    const cache = { id: 400, key, ref, version: 'f'.repeat(64), size_in_bytes: 1000, created_at: '2026-12-21T04:43:52.205Z' };
    const cacheItems = [{ ...cache, key: key + '-prefix-only' }, cache];
    const currentRun = { id: 100, run_attempt: 1 };
    const responses = {
        [prefix]: repo,
        [prefix + '/actions/workflows/phase-ladder.yml']: { id: 20, path: run.path },
        [runPath]: currentRun,
        [runPath + '/attempts/1']: run,
        [prefix + '/branches/release%2F1.0.0']: trusted,
        [prefix + '/compare/' + workflowSha + '...' + trusted.commit.sha]: comparison,
        [jobsPath]: [{ jobs: [r1] }, { jobs: [r2] }],
        [artifactsPath]: [{ artifacts: [] }, { artifacts: [{ id: receipt.id, name: receipt.name }] }],
        [artifactPath]: receipt,
        [cachePath]: [{ actions_caches: cacheItems }],
    };
    const api = (endpoint, paginated = false, hostname, projection) => {
        assert.equal(paginated, [jobsPath, artifactsPath, cachePath].includes(endpoint));
        if (endpoint.includes('/compare/')) assert.equal(projection, '{status}');
        assert.ok(Object.hasOwn(responses, endpoint), endpoint);
        return responses[endpoint];
    };
    return { call: () => discover(api, recoveryContext(env, source)), run, currentRun, r1, r2, trusted, comparison,
        receipt, cache, cacheItems };
}

test('recovers the exact first-attempt cache from a failed rung with a successful save', () => {
    const data = fixture();
    assert.deepEqual(data.call(), { artifactPath, key, digest: 'e'.repeat(64), archiveSize: 335, repoId: 10, cache: data.cache });
});

test('requires canonical IDs, the exact source and inputs, and protected private first attempt', () => {
    assert.equal(recoveryContext(env, source).runId, 100);
    for (const [field, invalid] of [
        ['GITHUB_REF_PROTECTED', 'false'], ['GITHUB_REF', 'refs/heads/snapshot'],
        ['GITHUB_EVENT_NAME', 'push'], ['GITHUB_RUN_ATTEMPT', '2'], ['RECOVERY_PERMITTED', 'false'],
        ['PRIOR_RUN', '200'], ['PRIOR_RUN', '0100'], ['PRIOR_RUN', '9007199254740992'],
        ['SOURCE', '0'.repeat(40)], ['COMPILER_INPUT_HASH', ''],
    ]) assert.throws(() => recoveryContext({ ...env, [field]: invalid }, source));
});

test('rejects prior run identity, reruns, and revisions outside the protected branch', () => {
    for (const [part, field, invalid] of [
        ['run', 'head_branch', 'main'], ['run', 'status', 'in_progress'], ['run', 'event', 'push'],
        ['run', 'head_repository', { id: 99 }], ['run', 'workflow_id', 99], ['currentRun', 'run_attempt', 2],
        ['comparison', 'status', 'diverged'], ['trusted', 'protected', false],
    ]) {
        const data = fixture();
        data[part][field] = invalid;
        assert.throws(data.call, /wrong prior run|outside the protected branch/, field);
    }
});

test('rejects unsuccessful R1, cross-run custody, missed save, and expired or foreign receipt', () => {
    for (const [part, field, invalid] of [
        ['r1', 'conclusion', 'failure'], ['r2', 'run_attempt', 2],
        ['receipt', 'expired', true], ['receipt', 'digest', null], ['receipt', 'size_in_bytes', 65537],
        ['receipt', 'workflow_run', { id: 222 }],
    ]) {
        const data = fixture();
        data[part][field] = invalid;
        assert.throws(data.call, /wrong prior rung|prior rung or cache save|wrong, expired or unverified/, field);
    }
    for (const [name, invalid] of [
        ['Proven handoffs (any run)', 'success'], ['Restore incremental build cache', 'success'],
        ['Save incremental build cache', 'failure'], ['Previous rungs\' handoffs', 'skipped'],
    ]) {
        const data = fixture();
        data.r2.steps.find(item => item.name === name).conclusion = invalid;
        assert.throws(data.call, /not both fresh|prior rung or cache save/, name);
    }
});

test('rejects absent, prefix-only, wrong-ref, and ambiguous caches', () => {
    for (const tweak of [
        data => { data.cacheItems.pop(); },
        data => { data.cache.ref = 'refs/heads/main'; },
        data => { data.cacheItems.push({ ...data.cache, version: '0'.repeat(64) }); },
        data => { data.cache.version = null; },
        data => { data.cache.created_at = '2026-12-21T04:43:53Z'; },
        data => { data.cacheItems.push({ ...data.cache, ref: 'refs/heads/main' }); },
        data => { data.cacheItems.push({ ...data.cache, key: key.toUpperCase() }); },
        data => { data.cache.key = key.toUpperCase(); },
    ]) {
        const data = fixture();
        tweak(data);
        assert.throws(data.call, /missing or ambiguous exact prior rung 2 cache|invalid prior cache/);
    }
});

test('a current-run receipt binds the current scheduler, owner, and exact run', () => {
    const workflowRun = { id: 200, repository_id: 10, head_repository_id: 10, head_sha: env.GITHUB_SHA };
    const candidate = { id: 301, name: receiptName, expired: false, size_in_bytes: 333,
        digest: 'sha256:' + 'a'.repeat(64), workflow_run: workflowRun };
    const api = (endpoint, paginated) => {
        if (endpoint.endsWith('/actions/runs/200/artifacts?per_page=100')) {
            assert.equal(paginated, true);
            return [{ artifacts: [candidate] }];
        }
        assert.equal(endpoint, prefix + '/actions/artifacts/301');
        return candidate;
    };
    assert.equal(receiptArtifact(api, prefix, 200, 10, env.GITHUB_SHA).archiveSize, 333);
    workflowRun.id = 100;
    assert.throws(() => receiptArtifact(api, prefix, 200, 10, env.GITHUB_SHA), /unverified rung 1 receipt/);
});
function receiptFor(revision, role = 'seed-native') {
    return 'schema: phase-ladder-attempt-v1\nsource_revision: ' + revision
        + '\nplatform: linux-x86_64\nrole: ' + role + '\nexit_status: 0\nadmission: none\n';
}

test('both receipt paths require a successful fresh bootstrap from the exact source', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'ladder-cache-source-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const handoff = path.join(root, 'in', 'linux-x86_64-p1');
    fs.mkdirSync(handoff, { recursive: true });
    fs.writeFileSync(path.join(handoff, 'PHASE'), '1\n');
    fs.writeFileSync(path.join(handoff, 'simple'), 'compiler');
    const current = path.join(root, 'cache-recovery-receipt');
    fs.mkdirSync(current);
    const receipt = path.join(current, 'attempt.sdn');
    fs.writeFileSync(receipt, receiptFor(source));
    assert.doesNotThrow(() => currentHandoff(root, source));
    for (const invalid of [receiptFor('e'.repeat(40)), receiptFor(source, 'selfhost'), receiptFor(source) + 'exit_status: 0\n']) {
        fs.writeFileSync(receipt, invalid);
        assert.throws(() => sourceReceipt(receipt, source), /exact source|malformed rung/);
    }
    fs.writeFileSync(receipt, receiptFor(source));
    fs.mkdirSync(path.join(root, 'in', 'linux-x86_64-p2'));
    assert.throws(() => currentHandoff(root, source), /only the current same-run Phase 1/);
});

test('workflow only credits the exact restored key and phase-2 cache', t => {
    const file = path.join(__dirname, '../../../.github/workflows/phase-ladder-rung.yml');
    const step = fs.readFileSync(file, 'utf8').split('      - name: Check exact prior rung 2 cache hit\n')[1]
        .split('\n      - ', 1)[0];
    const shell = step.split('        run: |\n')[1].split('\n').map(line => line.slice(10)).join('\n');
    const cwd = fs.mkdtempSync(path.join(os.tmpdir(), 'ladder-cache-restore-'));
    t.after(() => fs.rmSync(cwd, { recursive: true, force: true }));
    const phase2 = path.join(cwd, 'build/ladder/cache/phase2');
    fs.mkdirSync(phase2, { recursive: true });
    const output = path.join(cwd, 'output');
    const invoke = (hit, matched, requested = key) => spawnSync('sh', ['-c', shell], {
        cwd, encoding: 'utf8', env: { ...process.env, EXACT_HIT: hit, MATCHED_KEY: matched,
            REQUESTED_KEY: requested, GITHUB_OUTPUT: output },
    });
    fs.writeFileSync(path.join(phase2, 'build_cache.sdn'), 'cache');
    for (const [hit, matched, requested] of [['false', key], ['true', key + '-other'], ['true', '', '']]) {
        const result = invoke(hit, matched, requested);
        assert.equal(result.status, 2, result.error?.message);
        assert.match(result.stderr, /No exact authorized rung 2 cache hit/);
        assert.equal(fs.existsSync(output), false);
    }
    const result = invoke('true', key);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(fs.readFileSync(output, 'utf8'), 'verified=true\n');
});
