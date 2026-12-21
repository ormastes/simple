'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const { gh, ghApi, unpack, WORKFLOW_PATH } = require('./fetch-whole-test-actions-handoff.cjs');

const lane = 'linux-x86_64';
const r1Receipt = 'bootstrap-ladder-receipts-' + lane + '-r1';
const hex = size => value => typeof value === 'string' && value.length === size && /^[a-f0-9]+$/.test(value);
const sha40 = hex(40);
const sha256 = hex(64);
const id = value => Number.isSafeInteger(value) && value > 0;
const refs = new Set(['refs/heads/main', 'refs/heads/release/1.0.0']);

function requireThat(condition, message) {
    if (!condition) throw new Error(message);
}

function positiveId(value) {
    return typeof value === 'string' && /^[1-9][0-9]*$/.test(value) && String(Number(value)) === value
        && id(Number(value));
}

function one(items, test, what) {
    const matches = items.filter(test);
    requireThat(matches.length === 1, 'missing or ambiguous ' + what);
    return matches[0];
}

function stepOutcome(job, name, expected = 'success') {
    const step = one(job.steps, item => item.name === name, name);
    return step.status === 'completed' && step.conclusion === expected;
}

function recoveryContext(env, source) {
    requireThat(refs.has(env.GITHUB_REF) && env.GITHUB_REF_PROTECTED === 'true'
        && env.GITHUB_EVENT_NAME === 'workflow_dispatch' && env.GITHUB_RUN_ATTEMPT === '1'
        && env.RECOVERY_PERMITTED === 'true', 'recovery requires a protected private first attempt');
    requireThat(typeof env.GITHUB_REPOSITORY === 'string' && /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/.test(env.GITHUB_REPOSITORY)
        && positiveId(env.GITHUB_RUN_ID) && positiveId(env.PRIOR_RUN)
        && env.GITHUB_RUN_ID !== env.PRIOR_RUN && sha40(env.GITHUB_SHA) && sha40(source) && source === env.SOURCE
        && sha256(env.COMPILER_INPUT_HASH), 'invalid run, checkout or compiler input hash');
    return { repository: env.GITHUB_REPOSITORY, ref: env.GITHUB_REF, runId: Number(env.PRIOR_RUN),
        source, inputHash: env.COMPILER_INPUT_HASH };
}

function discover(api, context) {
    const { repository, ref, runId, inputHash } = context;
    const prefix = 'repos/' + repository;
    const branch = ref.slice('refs/heads/'.length);
    const repo = api(prefix);
    requireThat(id(repo.id) && repo.full_name.toLowerCase() === repository.toLowerCase(), 'wrong repository');
    const workflow = api(prefix + '/actions/workflows/phase-ladder.yml');
    requireThat(id(workflow.id) && workflow.path === WORKFLOW_PATH, 'wrong workflow');
    const root = prefix + '/actions/runs/' + runId;
    const attempt = root + '/attempts/1';
    const run = api(attempt);
    const currentRun = api(root);
    requireThat(run.id === runId && run.run_attempt === 1 && currentRun.id === runId && currentRun.run_attempt === 1
        && run.status === 'completed' && ['failure', 'success'].includes(run.conclusion)
        && run.event === 'workflow_dispatch' && run.workflow_id === workflow.id && run.path === WORKFLOW_PATH
        && run.head_branch === branch && run.repository.id === repo.id && run.head_repository.id === repo.id
        && sha40(run.head_sha), 'wrong prior run or attempt');
    const trusted = api(prefix + '/branches/' + encodeURIComponent(branch));
    requireThat(trusted.protected === true && sha40(trusted.commit.sha)
        && ['identical', 'ahead'].includes(api(prefix + '/compare/' + run.head_sha + '...' + trusted.commit.sha, false, undefined, '{status}').status),
    'prior workflow revision is outside the protected branch');
    const jobs = api(attempt + '/jobs?per_page=100', true).flatMap(page => page.jobs);
    const native = rung => one(jobs, job => job.name === 'rung' + rung + ' / rung ' + rung + ' ' + lane, 'prior rung ' + rung);
    const [r1, r2] = [native(1), native(2)];
    requireThat([r1, r2].every(job => job.run_id === runId && job.run_attempt === 1
        && job.head_sha === run.head_sha && job.status === 'completed'), 'wrong prior rung identity');
    requireThat([r1, r2].every(job => stepOutcome(job, 'Proven handoffs (any run)', 'skipped')
        && stepOutcome(job, 'Restore incremental build cache', 'skipped')), 'prior rungs were not both fresh');
    requireThat(r1.conclusion === 'success' && stepOutcome(r1, 'Climb one phase')
        && stepOutcome(r1, 'Retain tiny attempt receipts (no compiler or cache)')
        && stepOutcome(r1, 'Detect retained proven handoffs')
        && stepOutcome(r2, 'Previous rungs\' handoffs')
        && stepOutcome(r2, 'Save incremental build cache'), 'prior rung or cache save did not succeed');
    const key = 'phase-ladder-cache-v1-' + lane + '-' + inputHash + '-' + runId + '-r2-1';
    const query = new URLSearchParams({ key, per_page: '100' });
    const caches = api(prefix + '/actions/caches?' + query, true).flatMap(page => page.actions_caches);
    const cache = one(caches, item => typeof item.key === 'string' && item.key.toLowerCase() === key.toLowerCase(), 'exact prior rung 2 cache');
    const save = one(r2.steps, step => step.name === 'Save incremental build cache', 'prior cache save');
    const start = Date.parse(save.started_at);
    const end = Date.parse(save.completed_at);
    const created = Date.parse(cache.created_at);
    // Job step timestamps have second granularity, unlike cache creation.
    requireThat(cache.key === key && cache.ref === ref && id(cache.id) && sha256(cache.version) && id(cache.size_in_bytes)
        && created >= start && created < end + 1000, 'invalid prior cache metadata or save time');
    return { ...receiptArtifact(api, prefix, runId, repo.id, run.head_sha), repoId: repo.id, key, cache };
}

function receiptArtifact(api, prefix, runId, repoId, workflowSha) {
    const root = prefix + '/actions/runs/' + runId;
    const artifacts = api(root + '/artifacts?per_page=100', true).flatMap(page => page.artifacts);
    const receipt = one(artifacts, artifact => artifact.name === r1Receipt, 'prior rung 1 receipt');
    requireThat(id(receipt.id), 'invalid receipt artifact ID');
    const artifactPath = prefix + '/actions/artifacts/' + receipt.id;
    const artifact = api(artifactPath);
    const owner = artifact.workflow_run;
    requireThat(artifact.id === receipt.id && artifact.name === r1Receipt && artifact.expired === false
        && id(artifact.size_in_bytes) && artifact.size_in_bytes <= 65536
        && typeof artifact.digest === 'string' && artifact.digest.startsWith('sha256:') && sha256(artifact.digest.slice(7))
        && owner.id === runId && owner.repository_id === repoId && owner.head_repository_id === repoId
        && owner.head_sha === workflowSha, 'wrong, expired or unverified rung 1 receipt');
    return { artifactPath, digest: artifact.digest.slice(7), archiveSize: artifact.size_in_bytes };
}

function sourceReceipt(file, source) {
    const metadata = fs.lstatSync(file);
    requireThat(metadata.isFile() && metadata.size > 0 && metadata.size <= 4096, 'invalid rung 1 receipt file');
    const fields = new Map();
    for (const line of fs.readFileSync(file, 'utf8').trimEnd().split(/\r?\n/)) {
        const match = /^([a-z_]+): ([a-zA-Z0-9_.-]+)$/.exec(line);
        requireThat(match && !fields.has(match[1]), 'malformed rung 1 receipt');
        fields.set(match[1], match[2]);
    }
    requireThat(fields.get('schema') === 'phase-ladder-attempt-v1'
        && fields.get('source_revision') === source && fields.get('platform') === lane
        && fields.get('role') === 'seed-native' && fields.get('exit_status') === '0',
    'rung 1 receipt is not a successful fresh bootstrap on the exact source');
}

function currentHandoff(directory, source) {
    const incoming = path.join(directory, 'in');
    const phases = fs.readdirSync(incoming).filter(name => name.startsWith(lane + '-p'));
    requireThat(fs.lstatSync(incoming).isDirectory() && phases.length === 1 && phases[0] === lane + '-p1',
        'recovery requires only the current same-run Phase 1 handoff');
    const handoff = path.join(incoming, phases[0]);
    const mark = path.join(handoff, 'PHASE');
    const binary = fs.lstatSync(path.join(handoff, 'simple'));
    requireThat(fs.lstatSync(handoff).isDirectory() && fs.lstatSync(mark).isFile()
        && fs.readFileSync(mark, 'utf8') === '1\n' && binary.isFile() && binary.size > 0,
    'missing current same-run Phase 1 handoff');
}

async function verifyReceipt(tempRoot, candidate, source) {
    const temp = fs.mkdtempSync(path.join(tempRoot, 'ladder-cache-authority-'));
    try {
        const archive = path.join(temp, 'receipt.zip');
        const fd = fs.openSync(archive, 'wx', 0o600);
        try {
            gh([candidate.artifactPath + '/zip'], { stdio: ['ignore', fd, 'inherit'] });
        } finally {
            fs.closeSync(fd);
        }
        requireThat(fs.statSync(archive).size === candidate.archiveSize, 'prior receipt archive size does not match metadata');
        await unpack(archive, candidate.digest, new Set(['attempt.sdn']), temp, new Map([['attempt.sdn', 4096]]));
        sourceReceipt(path.join(temp, 'attempt.sdn'), source);
    } finally {
        fs.rmSync(temp, { recursive: true, force: true });
    }
}

async function main(env) {
    const source = execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();
    const context = recoveryContext(env, source);
    currentHandoff(path.join('build', 'ladder'), source);
    const candidate = discover(ghApi, context);
    const current = receiptArtifact(ghApi, 'repos/' + context.repository, Number(env.GITHUB_RUN_ID),
        candidate.repoId, env.GITHUB_SHA);
    await verifyReceipt(env.RUNNER_TEMP, current, source);
    await verifyReceipt(env.RUNNER_TEMP, candidate, source);
    fs.appendFileSync(env.GITHUB_OUTPUT, 'key=' + candidate.key + '\n');
    console.log('Prior rung 2 cache authorized: ' + candidate.cache.id + ' (' + candidate.key + ', version ' + candidate.cache.version + ')');
}

if (require.main === module) {
    main(process.env).catch(error => {
        console.error('Phase Ladder cache recovery refused: ' + error.message);
        process.exitCode = 2;
    });
}

module.exports = { recoveryContext, discover, receiptArtifact, sourceReceipt, currentHandoff };
