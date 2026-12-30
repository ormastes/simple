#!/usr/bin/env node
'use strict';

// Run from a trusted control checkout with a read-only GitHub.com token. Select the
// repository ID, PR number, control revision, and requested candidate out of
// band. This verifies the currently published direct release PR merge ref as
// observed across two consistent API samples. It does not lock that ref,
// authenticate a job result, infer a merge group, or admit premerge evidence.
const { parseArgs } = require('node:util');
const { setTimeout: sleep } = require('node:timers/promises');
const { ghApi, protectedWorkflowRevision, Refused } = require('./fetch-whole-test-actions-handoff.cjs');

const TARGET = 'release/1.0.0';
const REPOSITORY = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$(?![\s\S])/;
const SHA = /^[a-f0-9]{40}$(?![\s\S])/;

function requireThat(condition, message) {
    if (!condition) throw new Refused(message);
}

function positive(value) {
    return Number.isSafeInteger(value) && value > 0;
}

function verifyRepository(api, prefix, options) {
    const repository = api(prefix);
    requireThat(repository.id === options.repositoryId && typeof repository.full_name === 'string'
        && repository.full_name.toLowerCase() === options.repository.toLowerCase(), 'repository identity mismatch');
}

function sameDirectReleasePr(pull, options) {
    return pull.base?.ref === TARGET && pull.base.repo?.id === options.repositoryId
        && pull.head?.repo?.id === options.repositoryId;
}

function protectedReleaseTip(api, prefix) {
    const branch = api(`${prefix}/branches/${encodeURIComponent(TARGET)}`);
    requireThat(branch.name === TARGET && branch.protected === true && SHA.test(branch.commit?.sha || ''),
        'expected an exact protected release tip');
    return branch.commit.sha;
}

function candidateSample(api, prefix, options, stage) {
    const pull = api(`${prefix}/pulls/${options.pr}`);
    requireThat(positive(pull.id) && pull.number === options.pr && pull.state === 'open'
        && pull.merged === false, `${stage}: expected an open pull request with the requested identity`);
    requireThat(sameDirectReleasePr(pull, options),
        `${stage}: pull request must target the direct release branch from the same repository`);
    if (options.expectedHeadSha !== undefined) {
        requireThat(pull.head.sha === options.expectedHeadSha && pull.id === options.expectedPullId,
            `${stage}: head-pinned pull request identity changed after selection`);
    }
    requireThat(pull.mergeable !== null, `${stage}: GitHub pull request mergeability is pending for the exact candidate`);
    requireThat(pull.mergeable !== false, `${stage}: GitHub reports the pull request is unmergeable`);
    requireThat(pull.mergeable === true, `${stage}: invalid GitHub pull request mergeability value`);
    const base = protectedReleaseTip(api, prefix);
    const head = pull.head.sha;
    requireThat(pull.base.sha === base && SHA.test(head || '') && head !== base,
        'pull request base is stale or head is invalid');
    const ref = api(`${prefix}/git/ref/pull/${options.pr}/merge`);
    requireThat(ref.ref === `refs/pull/${options.pr}/merge` && ref.object?.type === 'commit'
        && ref.object.sha === options.candidateSha && pull.merge_commit_sha === options.candidateSha
        && options.candidateSha !== base && options.candidateSha !== head,
    'official pull request merge ref does not match the exact requested candidate');
    return { pullId: pull.id, base, head, candidate: ref.object.sha };
}

// GitHub can report a cached base even after reporting mergeability. All waits
// finish before pinning a merge SHA; exact snapshot mismatches cannot reselect.
async function selectFreshCandidate(api, options, wait = sleep) {
    requireThat(REPOSITORY.test(options.repository || '') && positive(options.repositoryId) && positive(options.pr)
        && SHA.test(options.controlSha || '') && SHA.test(options.expectedHeadSha || ''),
    'expected repository, protected control and exact pull request head');
    const prefix = 'repos/' + options.repository;
    verifyRepository(api, prefix, options);
    protectedWorkflowRevision(api, prefix, options.controlSha);
    let pullId;
    let pending;
    for (const delay of [0, 1000, 2000, 4000, 8000]) {
        if (delay) await wait(delay);
        const pull = api(`${prefix}/pulls/${options.pr}`);
        requireThat(positive(pull.id) && pull.number === options.pr && pull.state === 'open' && pull.merged === false
            && sameDirectReleasePr(pull, options) && pull.head.sha === options.expectedHeadSha
            && (pullId === undefined || pull.id === pullId), 'head-pinned pull request identity changed or is invalid');
        pullId = pull.id;
        requireThat(SHA.test(pull.base.sha || '') && pull.base.sha !== options.expectedHeadSha,
            'invalid pull request base for the pinned head');
        if (pull.mergeable === null) {
            pending = 'GitHub pull request mergeability is still pending';
            continue;
        }
        requireThat(pull.mergeable === true && SHA.test(pull.merge_commit_sha || ''),
            'expected a mergeable pull request with an exact official merge SHA');
        const base = protectedReleaseTip(api, prefix);
        requireThat(base !== options.expectedHeadSha, 'protected release tip equals the pinned pull request head');
        if (pull.base.sha !== base) {
            pending = 'GitHub pull request base is still stale';
            continue;
        }
        return { candidateSha: pull.merge_commit_sha, expectedPullId: pullId };
    }
    throw new Refused(`${pending} after bounded retries`);
}

function snapshotIdentity(api, options, stage = 'verify exact pull request snapshot') {
    requireThat(REPOSITORY.test(options.repository || '') && positive(options.repositoryId) && positive(options.pr),
        'expected a repository, repository ID and pull request number');
    requireThat(SHA.test(options.candidateSha || '') && SHA.test(options.controlSha || '')
        && options.candidateSha !== options.controlSha, 'expected distinct exact candidate and control workflow SHAs');
    const prefix = 'repos/' + options.repository;
    verifyRepository(api, prefix, options);
    const first = candidateSample(api, prefix, options, stage);
    protectedWorkflowRevision(api, prefix, options.controlSha);
    const commit = api(`${prefix}/git/commits/${first.candidate}`);
    requireThat(commit.sha === first.candidate && SHA.test(commit.tree?.sha || '')
        && Array.isArray(commit.parents) && commit.parents.length === 2
        && commit.parents[0]?.sha === first.base && commit.parents[1]?.sha === first.head,
    'candidate must be the exact commit with ordered release base and pull request head parents');
    const last = candidateSample(api, prefix, options, stage);
    requireThat(last.pullId === first.pullId && last.base === first.base && last.head === first.head
        && last.candidate === first.candidate, 'pull request candidate changed during verification');
    return { ...first, tree: commit.tree.sha };
}

function snapshotRecord(options, identity) {
    return [
        'release_pr_candidate:', '  schema: simple-release-pr-candidate-v1', '  scope: identity-only',
        `  repository: "${options.repository}"`, `  repository_id: ${options.repositoryId}`,
        `  pull_request: ${options.pr}`, `  pull_request_id: ${identity.pullId}`, `  target_ref: "refs/heads/${TARGET}"`,
        `  control_workflow_sha: "${options.controlSha}"`, `  base_sha: "${identity.base}"`,
        `  head_sha: "${identity.head}"`, `  candidate_sha: "${identity.candidate}"`, `  candidate_tree_sha: "${identity.tree}"`,
    ].join('\n') + '\n';
}

function snapshot(api, options) {
    return snapshotRecord(options, snapshotIdentity(api, options));
}

if (require.main === module) {
    try {
        const { values } = parseArgs({ options: Object.fromEntries(['repository', 'repository-id', 'pr',
            'control-workflow-sha', 'candidate-sha'].map(name => [name, { type: 'string' }])) });
        requireThat([values['repository-id'], values.pr].every(value => /^[1-9][0-9]*$(?![\s\S])/.test(value || '')),
            'expected decimal repository ID and PR number');
        const api = (endpoint, paginated, _hostname, projection) => ghApi(endpoint, paginated, 'github.com', projection);
        process.stdout.write(snapshot(api, {
            repository: values.repository, repositoryId: Number(values['repository-id']), pr: Number(values.pr),
            controlSha: values['control-workflow-sha'], candidateSha: values['candidate-sha'],
        }));
    } catch (error) {
        console.error(`release-pr-candidate: ${error.message}`);
        process.exitCode = 2;
    }
}

module.exports = { snapshot, snapshotIdentity, snapshotRecord, selectFreshCandidate };
