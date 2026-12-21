#!/usr/bin/env node
'use strict';

// Run only from a trusted control checkout with read-only Actions access and
// an operator-selected repository and protected workflow revision.
// This adapter admits a protected dispatch whose workflow revision is the
// exact requested candidate, on attempt 1. A different candidate would need
// an independently authenticated binding from a future split workflow with
// protected orchestration and tokenless candidate execution. Do not relax
// the same-SHA check to accept a candidate claim from an artifact.
//
// Supply a fresh output path under an operator-owned parent. OUTPUT/ready
// is published only after checks and a live run and artifact recheck. It
// contains six flat files and intake.sdn.
// Pass that directory to verify-queue-pilot-intake.cjs without this token.
const fs = require('node:fs');
const path = require('node:path');
const { parseArgs } = require('node:util');
const { gh, ghApi, protectedWorkflowRevision, Refused, sha256, unpackSelected } =
    require('./fetch-whole-test-actions-handoff.cjs');

const REPOSITORY = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$(?![\s\S])/;
const SHA = /^[a-f0-9]{40}$(?![\s\S])/;
const DIGEST = /^sha256:[a-f0-9]{64}$(?![\s\S])/;
const WORKFLOW = '.github/workflows/whole-test-lanes.yml';
const MAX_ARCHIVE = 64 * 1024 * 1024;
const MAX_FILE = 1024 * 1024;
const JOBS = ['Resolve Attested Phase 4 CLI', 'Whole Test Lane (sspec)'];
const FILE_DIGESTS = {
    'resolution-receipt.sdn': 'resolution_sha256',
    'sspec.sdn': 'sspec_sha256',
    'gate.log': 'gate_sha256',
    result: 'result_sha256',
    'result.expectations': 'expectations_sha256',
    'result.trace-events.sdnstream': 'events_sha256',
};

function requireThat(condition, message) {
    if (!condition) throw new Refused(message);
}

function positive(value) {
    return Number.isSafeInteger(value) && value > 0;
}

function validateRun(run, requested, workflow, repositoryId) {
    requireThat(run.id === requested.run && run.run_attempt === 1 && run.workflow_id === workflow.id
        && run.path === WORKFLOW && run.event === 'workflow_dispatch' && run.status === 'completed'
        && run.conclusion === 'success' && run.repository?.id === repositoryId
        && run.head_repository?.id === repositoryId && run.head_sha === requested.workflowSha,
    'unexpected pilot workflow run, revision, attempt or result');
}

function validateArtifact(artifact, expectedId, expectedName, requested, repositoryId) {
    const owner = artifact?.workflow_run;
    const expiresAt = typeof artifact?.expires_at === 'string' ? Date.parse(artifact.expires_at) : NaN;
    requireThat(artifact?.id === expectedId && artifact.name === expectedName && artifact.expired === false
        && expiresAt > Date.now()
        && DIGEST.test(artifact.digest) && positive(artifact.size_in_bytes) && artifact.size_in_bytes <= MAX_ARCHIVE
        && owner?.id === requested.run && owner.repository_id === repositoryId
        && owner.head_repository_id === repositoryId && owner.head_sha === requested.workflowSha,
    'pilot archive metadata does not bind the selected run or is expired or oversized');
    return expiresAt;
}

function discover(api, requested) {
    requireThat(REPOSITORY.test(requested.repository || '') && positive(requested.run) && requested.attempt === 1,
        'expected a repository, positive run and first attempt');
    requireThat(SHA.test(requested.workflowSha || '') && requested.candidateSha === requested.workflowSha,
        'pilot acquisition requires the exact protected workflow SHA as the candidate');
    const base = 'repos/' + requested.repository;
    const repository = api(base);
    requireThat(positive(repository.id) && typeof repository.full_name === 'string'
        && repository.full_name.toLowerCase() === requested.repository.toLowerCase(), 'pilot repository identity mismatch');
    const workflow = api(base + '/actions/workflows/whole-test-lanes.yml');
    requireThat(workflow.path === WORKFLOW && positive(workflow.id), 'unexpected pilot workflow identity');
    const runPath = `${base}/actions/runs/${requested.run}`;
    const attemptPath = `${runPath}/attempts/1`;
    validateRun(api(runPath), requested, workflow, repository.id);
    validateRun(api(attemptPath), requested, workflow, repository.id);
    protectedWorkflowRevision(api, base, requested.workflowSha);

    const jobs = api(`${attemptPath}/jobs?per_page=100`, true).flatMap(page => page.jobs);
    for (const name of JOBS) {
        const matches = jobs.filter(job => job.name === name);
        const job = matches[0];
        requireThat(matches.length === 1 && job.status === 'completed' && job.conclusion === 'success'
            && job.run_id === requested.run && job.run_attempt === 1 && job.head_sha === requested.workflowSha,
        `pilot qualification job did not succeed on the exact attempt: ${name}`);
    }
    const name = `whole-test-lane-sspec-${requested.run}`;
    const artifacts = api(`${runPath}/artifacts?per_page=100`, true)
        .flatMap(page => page.artifacts).filter(artifact => artifact.name === name);
    requireThat(artifacts.length === 1 && positive(artifacts[0].id), 'missing or duplicate pilot qualification artifact');
    const artifactPath = `${base}/actions/artifacts/${artifacts[0].id}`;
    const artifact = api(artifactPath);
    validateArtifact(artifact, artifacts[0].id, name, requested, repository.id);
    return { artifact, artifactPath, runPath, workflow, repositoryId: repository.id };
}

function selectFiles(names) {
    const workers = new Set();
    for (const name of names.filter(name => name.startsWith('queue/trace-queue.'))) {
        const match = /^queue\/(trace-queue\.[A-Za-z0-9]+)\//.exec(name);
        requireThat(match, 'invalid pilot attempt directory');
        workers.add(match[1]);
    }
    requireThat(workers.size === 1, 'expected one original managed pilot attempt');
    const [worker] = workers;
    return [
        ['resolution-receipt.sdn', 'resolution-receipt.sdn'], ['sspec.sdn', 'sspec.sdn'], ['queue/gate.log', 'gate.log'],
        ...['result', 'result.expectations', 'result.trace-events.sdnstream'].map(name => [`queue/${worker}/${name}`, name]),
    ];
}

function bindOriginalGate(log, candidate, original) {
    const rows = fs.readFileSync(log, 'utf8').split(/\r?\n/)
        .filter(row => /^TRACE_QUEUE(?: |$)/.test(row));
    requireThat(rows.length === 1, 'expected one managed pilot gate verdict');
    const fields = /^TRACE_QUEUE source_sha=([a-f0-9]{40}) executed_count=2 scenarios=S1,S2 result=pass worker_sha256=[a-f0-9]{64} attempt_id=queue_ctrl_pilot:([a-f0-9]{40}):(trace-queue\.[A-Za-z0-9]+) evidence_ref=(\/[^\r\n]+)$/.exec(rows[0]);
    const worker = original.split('/')[1];
    requireThat(fields && fields[1] === candidate && fields[2] === candidate && fields[3] === worker
        && fields[4].endsWith(`/build/whole-test-lanes/sspec/${original}.trace-events.sdnstream`)
        && !/\/queue\/replays(?:\/|$)/.test(fields[4])
        && !fields[4].slice(1).split('/').some(part => part === '' || part === '.' || part === '..'),
        'pilot gate verdict does not bind the selected original attempt directory');
}

async function acquire(api, download, requested) {
    requireThat(requested.output && !fs.lstatSync(requested.output, { throwIfNoEntry: false }), 'pilot output path already exists');
    const selected = discover(api, requested);
    const { artifact, artifactPath, runPath, workflow, repositoryId } = selected;
    const { id, name, digest: archiveDigest, size_in_bytes: archiveSize } = artifact;
    const digest = archiveDigest.slice(7);
    const temporary = fs.mkdtempSync(path.join(path.dirname(requested.output), '.queue-pilot-acquisition-'));
    try {
        const bytes = await download(`${artifactPath}/zip`);
        requireThat(Buffer.isBuffer(bytes) && bytes.length === archiveSize && bytes.length <= MAX_ARCHIVE,
            'pilot archive byte size mismatch');
        const archive = path.join(temporary, 'archive.zip');
        const output = path.join(temporary, 'intake');
        fs.writeFileSync(archive, bytes, { flag: 'wx', mode: 0o600 });
        fs.mkdirSync(output, { mode: 0o700 });
        const files = await unpackSelected(archive, digest, selectFiles, MAX_FILE, output);
        const [original] = files.find(([, name]) => name === 'result');
        bindOriginalGate(path.join(output, 'gate.log'), requested.candidateSha, original);
        const intake = [
            'trusted_queue_pilot_intake:', '  schema: simple-queue-pilot-trusted-intake-v1',
            '  scope: pilot-sspec', '  job_conclusion: success', `  repository: "${requested.repository}"`,
            `  run_id: ${requested.run}`, '  run_attempt: 1', `  artifact_id: ${id}`,
            `  artifact_name: "${name}"`, `  source_commit: "${requested.candidateSha}"`,
            `  workflow_sha: "${requested.workflowSha}"`, `  archive_sha256: "${digest}"`,
        ];
        for (const [file, field] of Object.entries(FILE_DIGESTS)) {
            intake.push(`  ${field}: "${await sha256(path.join(output, file))}"`);
        }
        fs.writeFileSync(path.join(output, 'intake.sdn'), intake.join('\n') + '\n', { flag: 'wx', mode: 0o600 });
        const currentArtifact = api(artifactPath);
        const expiresAt = validateArtifact(currentArtifact, id, name, requested, repositoryId);
        requireThat(currentArtifact.digest === archiveDigest && currentArtifact.size_in_bytes === archiveSize,
            'selected pilot artifact changed during acquisition');
        validateRun(api(runPath), requested, workflow, repositoryId);
        requireThat(expiresAt > Date.now(), 'selected pilot artifact expired before publication');
        // mkdir is the exclusive reservation. A competing empty directory
        // cannot be replaced by the subsequent same-filesystem rename.
        fs.mkdirSync(requested.output, { mode: 0o700 });
        fs.renameSync(output, path.join(requested.output, 'ready'));
    } finally {
        fs.rmSync(temporary, { recursive: true, force: true });
    }
}

if (require.main === module) {
    Promise.resolve().then(async () => {
        const { values } = parseArgs({ options: Object.fromEntries(['repository', 'run', 'attempt',
            'workflow-sha', 'candidate-sha', 'output'].map(name => [name, { type: 'string' }])) });
        requireThat(/^[1-9][0-9]*$(?![\s\S])/.test(values.run || '') && values.attempt === '1', 'expected a positive run and first attempt');
        await acquire(ghApi, endpoint => gh([endpoint], { maxBuffer: MAX_ARCHIVE }), {
            repository: values.repository, run: Number(values.run), attempt: 1,
            workflowSha: values['workflow-sha'], candidateSha: values['candidate-sha'], output: values.output,
        });
        console.log('Pilot artifact acquired under OUTPUT/ready. Run the separate offline verifier before using its receipts.');
    }).catch(error => {
        console.error(`queue-pilot-acquisition: ${error.message}`);
        process.exitCode = 2;
    });
}

module.exports = { acquire, discover };
