#!/usr/bin/env node
'use strict';

// Use a trusted release control checkout and a read-only GitHub.com token.
// Only the three authenticated data files and the local intake receipt reach ready/.
const { spawn } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const { Transform } = require('node:stream');
const { pipeline } = require('node:stream/promises');
const { parseArgs } = require('node:util');
const { ghApi, Refused, sha256, unpack } = require('./fetch-whole-test-actions-handoff.cjs');
const { snapshotIdentity, snapshotRecord } = require('./snapshot-release-pr-candidate.cjs');

const REPOSITORY = 'ormastes/simple';
const REPOSITORY_ID = 1175797696;
const BRANCH = 'release/1.0.0';
const WORKFLOW = '.github/workflows/whole-test-lanes.yml';
const WORKFLOW_ID = 429856998;
const JOB = 'Collect release PR source data';
const SHA = /^[a-f0-9]{40}$(?![\s\S])/;
const DIGEST = /^sha256:[a-f0-9]{64}$(?![\s\S])/;
const FILES = new Map([
    ['source.pack', 2 * 1024 * 1024 * 1024],
    ['snapshot.sdn', 64 * 1024],
    ['source.sdn', 64 * 1024],
]);
const MAX_ARCHIVE = FILES.get('source.pack') + 1024 * 1024;
const DOWNLOAD_TIMEOUT_MS = 20 * 60 * 1000;

function requireThat(condition, message) {
    if (!condition) throw new Refused(message);
}

function positive(value) {
    return Number.isSafeInteger(value) && value > 0;
}

function validateRun(run, request) {
    requireThat(run.id === request.run && run.run_attempt === 1 && run.workflow_id === WORKFLOW_ID
        && run.path === WORKFLOW && run.event === 'workflow_dispatch' && run.status === 'completed'
        && run.conclusion === 'success' && run.repository?.id === REPOSITORY_ID
        && run.head_repository?.id === REPOSITORY_ID && run.head_branch === BRANCH
        && run.head_sha === request.controlSha, 'source run does not match the trusted workflow, branch or attempt');
}

function discover(api, request) {
    const prefix = 'repos/' + REPOSITORY;
    const repo = api(prefix);
    requireThat(repo.id === REPOSITORY_ID && repo.full_name?.toLowerCase() === REPOSITORY,
        'source repository identity mismatch');
    const branch = api(prefix + '/branches/' + encodeURIComponent(BRANCH));
    requireThat(branch.name === BRANCH && branch.protected === true && SHA.test(branch.commit?.sha || ''),
        'expected the protected release control branch');
    // Filter large compare responses before they reach Node's stdout buffer.
    const comparison = api(prefix + '/compare/' + request.controlSha + '...' + branch.commit.sha,
        false, undefined,
        '{status, base_commit: {sha: (.base_commit.sha? // null)}, merge_base_commit: {sha: (.merge_base_commit.sha? // null)}}');
    requireThat(['identical', 'ahead'].includes(comparison.status)
        && comparison.base_commit?.sha === request.controlSha
        && comparison.merge_base_commit?.sha === request.controlSha,
    'source workflow is not an ancestor of the protected release branch');
    const workflow = api(prefix + '/actions/workflows/whole-test-lanes.yml');
    requireThat(workflow.id === WORKFLOW_ID && workflow.path === WORKFLOW, 'unexpected source workflow identity');
    const runPath = prefix + '/actions/runs/' + request.run;
    const attemptPath = runPath + '/attempts/1';
    validateRun(api(runPath), request);
    validateRun(api(attemptPath), request);
    const jobs = api(attemptPath + '/jobs?per_page=100', true)
        .flatMap(page => page.jobs).filter(job => job.name === JOB);
    const job = jobs[0];
    requireThat(jobs.length === 1 && positive(job.id) && job.status === 'completed' && job.conclusion === 'success'
        && job.run_id === request.run && job.run_attempt === 1 && job.head_sha === request.controlSha
        && job.head_branch === BRANCH, 'source collection job did not succeed on the exact attempt');
    const name = `release-pr-source-${request.run}-1`;
    const matches = api(runPath + '/artifacts?per_page=100', true)
        .flatMap(page => page.artifacts).filter(artifact => artifact.name === name);
    requireThat(matches.length === 1 && positive(matches[0].id), 'expected one owned source artifact');
    const artifactPath = prefix + '/actions/artifacts/' + matches[0].id;
    const artifact = api(artifactPath);
    const owner = artifact.workflow_run;
    requireThat(artifact.id === matches[0].id && artifact.name === name && artifact.expired === false
        && typeof artifact.expires_at === 'string' && Date.parse(artifact.expires_at) > Date.now()
        && DIGEST.test(artifact.digest || '')
        && positive(artifact.size_in_bytes) && artifact.size_in_bytes <= MAX_ARCHIVE
        && owner?.id === request.run && owner.repository_id === REPOSITORY_ID
        && owner.head_repository_id === REPOSITORY_ID && owner.head_sha === request.controlSha
        && owner.head_branch === BRANCH, 'source artifact is expired, oversized or has an unexpected owner');
    return { runPath, artifactPath, name, id: artifact.id, job: job.id, bytes: artifact.size_in_bytes,
        digest: artifact.digest.slice(7) };
}

async function downloadArchive(endpoint, archive, limit) {
    const child = spawn('gh', ['api', endpoint, '--hostname', 'github.com', '--allow-escape-sequences'],
        { stdio: ['ignore', 'pipe', 'ignore'], windowsHide: true,
            timeout: DOWNLOAD_TIMEOUT_MS, killSignal: 'SIGKILL' });
    const status = new Promise((resolve, reject) => {
        child.once('error', reject);
        child.once('close', (code) => {
            if (code === 0) resolve();
            else reject(new Refused('GitHub source artifact download failed or timed out'));
        });
    });
    let bytes = 0;
    const capped = new Transform({
        transform(chunk, encoding, callback) {
            bytes += chunk.length;
            if (bytes > limit) callback(new Refused('source artifact download exceeds its bound'));
            else callback(null, chunk);
        },
    });
    const transfer = pipeline(child.stdout, capped,
        fs.createWriteStream(archive, { flags: 'wx', mode: 0o600 })).catch(error => {
        child.kill('SIGKILL');
        throw error;
    });
    const results = await Promise.allSettled([transfer, status]);
    for (const result of results) {
        if (result.status === 'rejected') throw result.reason;
    }
    requireThat(bytes === limit, 'source artifact download size mismatch');
}

async function acquire(api, download, request) {
    requireThat(positive(request.run) && request.attempt === 1 && positive(request.pr)
        && SHA.test(request.controlSha || '') && SHA.test(request.candidateSha || '')
        && request.controlSha !== request.candidateSha, 'expected exact PR, candidate, control workflow and first run attempt');
    requireThat(typeof request.output === 'string' && path.isAbsolute(request.output)
        && !fs.lstatSync(request.output, { throwIfNoEntry: false }), 'expected a fresh absolute source intake output');
    const options = { ...request, repository: REPOSITORY, repositoryId: REPOSITORY_ID };
    const identity = snapshotIdentity(api, options);
    const before = snapshotRecord(options, identity);
    const selected = discover(api, request);
    const scratch = fs.mkdtempSync(path.join(path.dirname(request.output), '.release-pr-source-intake-'));
    try {
        const archive = path.join(scratch, 'archive.zip');
        const payload = path.join(scratch, 'payload');
        fs.mkdirSync(payload, { mode: 0o700 });
        await download(selected.artifactPath + '/zip', archive, selected.bytes);
        const file = fs.lstatSync(archive);
        requireThat(file.isFile() && file.size === selected.bytes, 'source artifact archive size mismatch');
        await unpack(archive, selected.digest, new Set(FILES.keys()), payload, FILES);
        requireThat(fs.readFileSync(path.join(payload, 'snapshot.sdn')).equals(Buffer.from(before)),
            'source snapshot differs from the initial API candidate identity');
        const snapshotSha = await sha256(path.join(payload, 'snapshot.sdn'));
        const packSha = await sha256(path.join(payload, 'source.pack'));
        const receipt = fs.readFileSync(path.join(payload, 'source.sdn'), 'utf8');
        const gitLine = receipt.split('\n').at(-2);
        requireThat(/^  git_sha256: "[a-f0-9]{64}"$(?![\s\S])/.test(gitLine || ''), 'invalid source Git digest');
        requireThat(receipt === [
            'release_pr_source:', '  schema: simple-release-pr-source-v1', '  scope: git-data-only',
            '  execution: none', `  candidate_sha: "${identity.candidate}"`, `  tree_sha: "${identity.tree}"`,
            `  base_sha: "${identity.base}"`, `  head_sha: "${identity.head}"`,
            `  snapshot_sha256: "${snapshotSha}"`, `  pack_sha256: "${packSha}"`, gitLine, '',
        ].join('\n'), 'source receipt does not bind the exact candidate, snapshot and source pack');
        const receiptSha = await sha256(path.join(payload, 'source.sdn'));
        fs.writeFileSync(path.join(payload, 'intake.sdn'), [
            'trusted_release_pr_source_intake:', '  schema: simple-release-pr-source-intake-v1',
            '  scope: git-data-only', '  execution: none', `  repository: "${REPOSITORY}"`,
            `  repository_id: ${REPOSITORY_ID}`, `  workflow_id: ${WORKFLOW_ID}`,
            `  control_workflow_sha: "${request.controlSha}"`, `  candidate_sha: "${request.candidateSha}"`,
            `  pull_request: ${request.pr}`, `  run_id: ${request.run}`, '  run_attempt: 1',
            `  job_id: ${selected.job}`, `  artifact_id: ${selected.id}`, `  artifact_name: "${selected.name}"`,
            `  archive_sha256: "${selected.digest}"`, `  snapshot_sha256: "${snapshotSha}"`,
            `  pack_sha256: "${packSha}"`, `  source_receipt_sha256: "${receiptSha}"`, '',
        ].join('\n'), { flag: 'wx', mode: 0o600 });
        const current = discover(api, request);
        requireThat(Object.keys(selected).every(key => current[key] === selected[key]),
            'source run or artifact changed during acquisition');
        requireThat(snapshotRecord(options, snapshotIdentity(api, options)) === before,
            'fresh API candidate identity changed during source acquisition');
        validateRun(api(current.runPath), request);
        fs.mkdirSync(request.output, { mode: 0o700 });
        fs.renameSync(payload, path.join(request.output, 'ready'));
    } finally {
        fs.rmSync(scratch, { recursive: true, force: true });
    }
}

if (require.main === module) {
    Promise.resolve().then(async () => {
        const { values } = parseArgs({ options: Object.fromEntries(['pr', 'run', 'attempt',
            'control-workflow-sha', 'candidate-sha', 'output'].map(name => [name, { type: 'string' }])) });
        requireThat([values.pr, values.run].every(value => /^[1-9][0-9]*$(?![\s\S])/.test(value || ''))
            && values.attempt === '1', 'expected decimal PR and run IDs and the first attempt');
        const api = (endpoint, paginated, _hostname, projection) => ghApi(endpoint, paginated, 'github.com', projection);
        await acquire(api, downloadArchive, {
            pr: Number(values.pr), run: Number(values.run), attempt: 1, controlSha: values['control-workflow-sha'],
            candidateSha: values['candidate-sha'], output: values.output,
        });
    }).catch(error => {
        console.error(`release-pr-source-intake: ${error.message}`);
        process.exitCode = 2;
    });
}

module.exports = { acquire, discover };
