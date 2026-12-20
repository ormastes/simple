'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { deflateRawSync } = require('node:zlib');
const { createHash } = require('node:crypto');
const { WORKFLOW_PATH, JOB_NAME, MANIFEST, Refused, discover, sha256, unpack } =
    require('../fetch-whole-test-actions-handoff.cjs');
const { snapshot } = require('../snapshot-release-pr-candidate.cjs');
const pilot = require('../fetch-queue-pilot-intake.cjs');

const repo = 'ormastes/simple';
const prefix = 'repos/' + repo;
const sha = 'a'.repeat(40);
const run = prefix + '/actions/runs/200';
const attempt = run + '/attempts/1';
const jobs = attempt + '/jobs?per_page=100';
const artifacts = run + '/artifacts?per_page=100';
const artifactPath = prefix + '/actions/artifacts/300';
const packageName = 'simple-bootstrap-0.0.0-actions.200.1-linux-x86_64.spk';
const expected = new Set([MANIFEST, packageName, packageName + '.sha256']);

function releaseSnapshotFixture() {
    const base = 'b'.repeat(40), head = 'c'.repeat(40), controlSha = 'd'.repeat(40), tree = 'e'.repeat(40);
    const repository = { id: 10, full_name: repo };
    const options = { repository: repo, repositoryId: 10, pr: 42, candidateSha: sha, controlSha };
    const pull = { id: 500, number: options.pr, state: 'open', merged: false, mergeable: true,
        merge_commit_sha: sha, base: { ref: 'release/1.0.0', sha: base, repo: repository },
        head: { sha: head, repo: repository } };
    const branch = { name: 'release/1.0.0', protected: true, commit: { sha: base } };
    const mergeRef = { ref: 'refs/pull/42/merge', object: { type: 'commit', sha } };
    const commit = { sha, tree: { sha: tree }, parents: [{ sha: base }, { sha: head }] };
    const comparison = { status: 'ahead' };
    const responses = {
        [prefix]: repository,
        [`${prefix}/pulls/42`]: pull,
        [`${prefix}/branches/release%2F1.0.0`]: branch,
        [`${prefix}/git/ref/pull/42/merge`]: mergeRef,
        [`${prefix}/git/commits/${sha}`]: commit,
        [`${prefix}/branches/main`]: { protected: true, commit: { sha: 'f'.repeat(40) } },
        [`${prefix}/compare/${controlSha}...${'f'.repeat(40)}`]: comparison,
        [`${prefix}/compare/${controlSha}...${base}`]: comparison,
    };
    const api = endpoint => {
        assert.ok(Object.hasOwn(responses, endpoint), endpoint);
        return responses[endpoint];
    };
    return { options, repository, pull, branch, mergeRef, commit, comparison, api, base, head, tree };
}

test('release snapshot binds the unchanged exact PR candidate and separate protected control', () => {
    const data = releaseSnapshotFixture();
    assert.equal(snapshot(data.api, data.options), [
        'release_pr_candidate:', '  schema: simple-release-pr-candidate-v1', '  scope: identity-only',
        `  repository: "${repo}"`, '  repository_id: 10', '  pull_request: 42', '  pull_request_id: 500',
        '  target_ref: "refs/heads/release/1.0.0"', `  control_workflow_sha: "${data.options.controlSha}"`,
        `  base_sha: "${data.base}"`, `  head_sha: "${data.head}"`, `  candidate_sha: "${sha}"`,
        `  candidate_tree_sha: "${data.tree}"`, '',
    ].join('\n'));
});

test('release snapshot rejects a stale base even when the PR and official merge ref agree', () => {
    const data = releaseSnapshotFixture();
    data.branch.commit.sha = '1'.repeat(40);
    assert.throws(() => snapshot(data.api, data.options), /base is stale/);
});

test('release snapshot requires a mergeable same-repository PR with the exact ordered commit pair', () => {
    for (const [edit, expectedError] of [
        [data => { data.repository.id = 99; }, /repository identity mismatch/],
        [data => { data.pull.base.repo = { id: 99 }; }, /same repository/],
        [data => { data.pull.head.repo = { id: 99 }; }, /same repository/],
        [data => { data.pull.base.ref = 'release/2.0.0'; }, /direct release branch/],
        [data => { data.pull.mergeable = null; }, /open, mergeable/],
        [data => { data.pull.state = 'closed'; }, /open, mergeable/],
        [data => { data.branch.protected = false; }, /protected release tip/],
        [data => { data.mergeRef.object.type = 'tree'; }, /official pull request merge ref/],
        [data => { data.pull.merge_commit_sha = '1'.repeat(40); }, /official pull request merge ref/],
        [data => { data.options.candidateSha = '1'.repeat(40); }, /official pull request merge ref/],
        [data => { data.options.controlSha = data.options.candidateSha; }, /distinct exact candidate/],
        [data => { data.commit.parents.reverse(); }, /ordered release base/],
        [data => { data.commit.parents[1].sha = '1'.repeat(40); }, /pull request head parents/],
        [data => { data.commit.tree.sha = 'tree'; }, /exact commit/],
        [data => { data.comparison.status = 'diverged'; }, /outside the protected branches/],
    ]) {
        const data = releaseSnapshotFixture();
        edit(data);
        assert.throws(() => snapshot(data.api, data.options), expectedError);
    }
});

test('release snapshot rechecks PR, official ref and direct release tip before reporting', () => {
    for (const [endpoint, update, expectedError] of [
        [`${prefix}/pulls/42`, pull => ({ ...pull, id: 501 }), /changed during verification/],
        [`${prefix}/git/ref/pull/42/merge`, ref => ({ ...ref, object: { ...ref.object, sha: '1'.repeat(40) } }), /official pull request merge ref/],
        [`${prefix}/branches/release%2F1.0.0`, branch => ({ ...branch, commit: { sha: '1'.repeat(40) } }), /base is stale/],
    ]) {
        const data = releaseSnapshotFixture();
        let reads = 0;
        const api = request => {
            const result = data.api(request);
            return request === endpoint && ++reads === 2 ? update(result) : result;
        };
        assert.throws(() => snapshot(api, data.options), expectedError);
        assert.equal(reads, 2);
    }
});

function fixture() {
    const repository = { id: 10, full_name: repo };
    const runData = {
        id: 200, run_attempt: 1, run_number: 99, workflow_id: 20, path: WORKFLOW_PATH,
        repository, head_repository: repository, event: 'workflow_dispatch', head_sha: sha,
        status: 'completed', conclusion: 'failure',
    };
    const job = {
        name: JOB_NAME, run_id: 200, run_attempt: 1, head_sha: sha,
        status: 'completed', conclusion: 'success',
    };
    const artifact = {
        id: 300, name: 'phase-ladder-handoff-linux-x86_64-200-99-attempt-1',
        expired: false, digest: 'sha256:' + 'b'.repeat(64),
        workflow_run: { id: 200, repository_id: 10, head_repository_id: 10, head_sha: sha },
    };
    const comparison = { status: 'ahead' };
    const matches = [artifact];
    const responses = {
        [prefix]: repository,
        [prefix + '/actions/workflows/phase-ladder.yml']: { id: 20, path: WORKFLOW_PATH },
        [attempt]: runData,
        [prefix + '/branches/main']: { protected: true, commit: { sha: 'b'.repeat(40) } },
        [prefix + '/compare/' + sha + '...' + 'b'.repeat(40)]: comparison,
        [prefix + '/branches/release%2F1.0.0']: { protected: false },
        [jobs]: [{ jobs: [] }, { jobs: [job] }],
        [artifacts]: [{ artifacts: [] }, { artifacts: matches }],
        [artifactPath]: artifact,
    };
    const api = (endpoint, paginated = false) => {
        assert.equal(paginated, [jobs, artifacts].includes(endpoint));
        assert.ok(Object.hasOwn(responses, endpoint), endpoint);
        return responses[endpoint];
    };
    return { runData, job, artifact, comparison, matches, call: (retry = 1) => discover(api, repo, 200, retry, sha) };
}

test('accepts one successful job in a partially failed ladder', () => {
    assert.deepEqual(fixture().call(), [artifactPath, 'b'.repeat(64), 99]);
});

test('refuses a retry before calling the API', () => {
    assert.throws(() => discover(() => assert.fail('unexpected API request'), repo, 200, 2, sha),
        /first ladder attempt/);
});

test('binds run identity and protected workflow revision', () => {
    for (const [key, value] of Object.entries({
        path: '.github/workflows/other.yml', event: 'pull_request', workflow_id: 21,
        head_repository: { id: 999 }, head_sha: 'c'.repeat(40), run_attempt: 2, status: 'in_progress',
    })) {
        const data = fixture();
        data.runData[key] = value;
        assert.throws(data.call, Refused, key);
    }
    const data = fixture();
    data.comparison.status = 'diverged';
    assert.throws(data.call, /outside the protected branches/);
});

test('requires a finished successful job from the selected attempt', () => {
    for (const [key, value] of [['conclusion', 'failure'], ['run_attempt', 2]]) {
        const data = fixture();
        data.job[key] = value;
        assert.throws(data.call, /job did not succeed/);
    }
});

test('binds the exact artifact and refuses duplicate or malformed metadata', () => {
    for (const [key, value] of [
        ['expired', true], ['digest', 'b'.repeat(64)],
        ['workflow_run', { id: 999 }], ['id', Number.MAX_SAFE_INTEGER + 1],
    ]) {
        const data = fixture();
        data.artifact[key] = value;
        assert.throws(data.call, Refused, key);
    }
    const data = fixture();
    data.matches.push(data.artifact);
    assert.throws(data.call, /duplicate/);
});

// The fixture knows the standard CRC of this exact payload.
const value = Buffer.from('abc');
const crc = 0x352441c2;

function fixtureCrc(bytes) {
    let result = 0xffffffff;
    for (const byte of bytes) {
        result ^= byte;
        for (let bit = 0; bit < 8; bit++) result = (result >>> 1) ^ ((result & 1) ? 0xedb88320 : 0);
    }
    return (~result) >>> 0;
}

function archiveBytes(names, options = {}) {
    const locals = [];
    const central = [];
    let offset = 0;
    for (const name of names) {
        const nameBytes = Buffer.from(name);
        const method = options.descriptor ? 8 : 0;
        const flags = options.descriptor ? 8 : 0;
        const content = options.contents?.[name] || value;
        const data = options.descriptor ? deflateRawSync(content) : content;
        const checksum = (content === value ? crc : fixtureCrc(content)) ^ (options.badCrc ? 1 : 0);
        const local = Buffer.alloc(30);
        local.writeUInt32LE(0x04034b50, 0);
        local.writeUInt16LE(20, 4);
        local.writeUInt16LE(flags, 6);
        local.writeUInt16LE(method, 8);
        local.writeUInt16LE(nameBytes.length, 26);
        const fields = Buffer.alloc(12);
        fields.writeUInt32LE(checksum >>> 0, 0);
        fields.writeUInt32LE(data.length, 4);
        fields.writeUInt32LE(content.length, 8);
        const descriptor = Buffer.alloc(16);
        if (options.descriptor) {
            descriptor.writeUInt32LE(0x08074b50, 0);
            fields.copy(descriptor, 4);
        } else {
            fields.copy(local, 14);
        }
        const member = Buffer.concat([local, nameBytes, data, options.descriptor ? descriptor : Buffer.alloc(0)]);
        locals.push(member);
        const directory = Buffer.alloc(46);
        directory.writeUInt32LE(0x02014b50, 0);
        directory.writeUInt16LE(0x0314, 4);
        directory.writeUInt16LE(20, 6);
        directory.writeUInt16LE(flags, 8);
        directory.writeUInt16LE(method, 10);
        fields.copy(directory, 16);
        directory.writeUInt16LE(nameBytes.length, 28);
        const link = options.symlink === name || (options.symlink === true && name === packageName);
        directory.writeUInt16LE(link ? 0xa180 : 0x8180, 40);
        directory.writeUInt32LE(offset, 42);
        central.push(Buffer.concat([directory, nameBytes]));
        offset += member.length;
    }
    const directory = Buffer.concat(central);
    const end = Buffer.alloc(22);
    end.writeUInt32LE(0x06054b50, 0);
    end.writeUInt16LE(names.length, 8);
    end.writeUInt16LE(names.length, 10);
    end.writeUInt32LE(directory.length, 12);
    end.writeUInt32LE(offset, 16);
    return Buffer.concat([...locals, directory, end]);
}

async function archiveCase(t, options = {}) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'whole-test-handoff-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const archive = path.join(root, 'test.zip');
    const output = path.join(root, 'output');
    fs.mkdirSync(output);
    const bytes = archiveBytes(options.names || [...expected], options);
    if (options.localName) bytes[30] ^= 1;
    fs.writeFileSync(archive, bytes);
    const digest = options.badHash ? '0'.repeat(64) : await sha256(archive);
    return { output, runUnpack: () => unpack(archive, digest, expected, output) };
}

test('extracts the exact stored or deflated descriptor-backed archive', async t => {
    for (const descriptor of [false, true]) {
        const { output, runUnpack } = await archiveCase(t, { descriptor });
        await runUnpack();
        assert.deepEqual(new Set(fs.readdirSync(output)), expected);
        assert.equal(fs.readFileSync(path.join(output, packageName), 'utf8'), 'abc');
    }
});

test('rejects modified digest, traversal, duplicate, link and conflicting local name before extraction', async t => {
    for (const options of [
        { badHash: true }, { names: [MANIFEST, packageName, '../escaped'] },
        { names: [MANIFEST, packageName, packageName] }, { symlink: true }, { localName: true },
    ]) {
        const { output, runUnpack } = await archiveCase(t, options);
        await assert.rejects(runUnpack, Refused);
        assert.deepEqual(fs.readdirSync(output), []);
    }
});

test('rejects a bad member CRC even with a matching archive digest', async t => {
    const { runUnpack } = await archiveCase(t, { descriptor: true, badCrc: true });
    await assert.rejects(runUnpack, /CRC mismatch/);
});

test('producer archive cannot select the nested policy', async () => {
    await assert.rejects(() => unpack('unused', 'unused', null, 'unused'), /exact flat member set/);
});

const pilotWorkflow = '.github/workflows/whole-test-lanes.yml';
const pilotFiles = ['resolution-receipt.sdn', 'sspec.sdn', 'queue/gate.log',
    ...['result', 'result.expectations', 'result.trace-events.sdnstream'].map(name => `queue/trace-queue.abc/${name}`)];
const hash = bytes => createHash('sha256').update(bytes).digest('hex');

function pilotArchive(names, options = {}) {
    const worker = options.worker || 'trace-queue.abc';
    const referenceWorker = options.referenceWorker || worker;
    const verdict = `TRACE_QUEUE source_sha=${sha} executed_count=2 scenarios=S1,S2 result=pass`
        + ` worker_sha256=${'c'.repeat(64)} attempt_id=queue_ctrl_pilot:${sha}:${worker}`
        + ` evidence_ref=/fixture/build/whole-test-lanes/sspec/queue/${referenceWorker}/result.trace-events.sdnstream\n`;
    return archiveBytes(names, { ...options, contents: { 'queue/gate.log': Buffer.from(verdict) } });
}

function pilotFixture(bytes = pilotArchive(pilotFiles)) {
    const repository = { id: 10, full_name: repo };
    const runData = {
        id: 200, run_attempt: 1, workflow_id: 21, path: pilotWorkflow, head_sha: sha,
        repository, head_repository: repository, event: 'workflow_dispatch', status: 'completed', conclusion: 'success',
    };
    const jobList = ['Resolve Attested Phase 4 CLI', 'Whole Test Lane (sspec)'].map(name => ({
        name, run_id: 200, run_attempt: 1, head_sha: sha, status: 'completed', conclusion: 'success',
    }));
    const artifact = {
        id: 300, name: 'whole-test-lane-sspec-200', expired: false, expires_at: '2099-12-31T00:00:00Z',
        digest: 'sha256:' + hash(bytes), size_in_bytes: bytes.length,
        workflow_run: { id: 200, repository_id: 10, head_repository_id: 10, head_sha: sha },
    };
    const runAttempt = { ...runData };
    const matches = [artifact];
    const comparison = { status: 'ahead' };
    const responses = {
        [prefix]: repository,
        [prefix + '/actions/workflows/whole-test-lanes.yml']: { id: 21, path: pilotWorkflow },
        [run]: runData, [attempt]: runAttempt,
        [prefix + '/branches/main']: { protected: true, commit: { sha: 'b'.repeat(40) } },
        [prefix + '/compare/' + sha + '...' + 'b'.repeat(40)]: comparison,
        [prefix + '/branches/release%2F1.0.0']: { protected: false },
        [jobs]: [{ jobs: [jobList[0]] }, { jobs: [jobList[1]] }],
        [artifacts]: [{ artifacts: [] }, { artifacts: matches }],
        [artifactPath]: artifact,
    };
    const api = (endpoint, paginated = false) => {
        assert.equal(paginated, [jobs, artifacts].includes(endpoint));
        assert.ok(Object.hasOwn(responses, endpoint), endpoint);
        return responses[endpoint];
    };
    const download = endpoint => {
        assert.equal(endpoint, artifactPath + '/zip');
        return bytes;
    };
    const requested = { repository: repo, candidateSha: sha, workflowSha: sha, run: 200, attempt: 1 };
    return { runData, runAttempt, jobList, artifact, comparison, matches, requested, api, download };
}

test('pilot refuses differing candidate SHA and re-run before API access', () => {
    const { requested } = pilotFixture();
    const noApi = () => assert.fail('untrusted request reached the API');
    assert.throws(() => pilot.discover(noApi, { ...requested, attempt: 2 }), /first attempt/);
    assert.throws(() => pilot.discover(noApi, { ...requested, candidateSha: 'f'.repeat(40) }), /exact protected workflow SHA/);
});

test('pilot authenticates both run endpoints, protected ancestry and required jobs', () => {
    for (const edit of [
        data => { data.runData.run_attempt = 2; }, data => { data.runData.head_repository = { id: 999 }; },
        data => { data.runAttempt.event = 'pull_request'; }, data => { data.runAttempt.workflow_id = 22; },
        data => { data.runAttempt.head_sha = 'f'.repeat(40); }, data => { data.runAttempt.conclusion = 'failure'; },
        data => { data.comparison.status = 'diverged'; }, data => { data.jobList[1].conclusion = 'failure'; },
        data => { data.jobList[0].run_attempt = 2; },
    ]) {
        const data = pilotFixture();
        edit(data);
        assert.throws(() => pilot.discover(data.api, data.requested), Refused);
    }
});

test('pilot verifies unique artifact ownership, expiry, digest and size', () => {
    for (const edit of [
        data => { data.matches.push(data.artifact); }, data => { data.artifact.expired = true; },
        data => { data.artifact.expires_at = '2000-01-01T00:00:00Z'; }, data => { data.artifact.digest = 'bad'; },
        data => { data.artifact.workflow_run.repository_id = 999; }, data => { data.artifact.size_in_bytes = 99 * 1024 * 1024; },
    ]) {
        const data = pilotFixture();
        edit(data);
        assert.throws(() => pilot.discover(data.api, data.requested), Refused);
    }
});

test('pilot publishes only the six original files and authenticated intake', async t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pilot-acquire-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const data = pilotFixture(pilotArchive([...pilotFiles, 'sspec.log', 'queue/replays/matching/result'], { descriptor: true }));
    const output = path.join(root, 'out');
    await pilot.acquire(data.api, data.download, { ...data.requested, output });
    assert.deepEqual(fs.readdirSync(output), ['ready']);
    const ready = path.join(output, 'ready');
    assert.deepEqual(fs.readdirSync(ready).sort(), ['gate.log', 'intake.sdn', 'resolution-receipt.sdn',
        'result', 'result.expectations', 'result.trace-events.sdnstream', 'sspec.sdn']);
    assert.equal(fs.readFileSync(path.join(ready, 'result'), 'utf8'), 'abc');
    const intake = fs.readFileSync(path.join(ready, 'intake.sdn'), 'utf8');
    assert.ok(intake.includes(`  archive_sha256: "${data.artifact.digest.slice(7)}"\n`));
    assert.ok(intake.includes(`  result_sha256: "${hash(value)}"\n`));
    assert.ok(intake.includes('  run_id: 200\n  run_attempt: 1\n  artifact_id: 300\n'));
});

test('pilot never publishes missing, ambiguous, unsafe or corrupt evidence', async t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pilot-refuse-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    for (const [names, options] of [
        [pilotFiles.slice(1), {}], [[...pilotFiles, 'queue/trace-queue.other/result'], {}],
        [[...pilotFiles, '../unsafe'], {}], [[...pilotFiles, 'SSPEC.sdn'], {}],
        [pilotFiles, { symlink: 'sspec.sdn' }], [pilotFiles, { badCrc: true }],
    ]) {
        const data = pilotFixture(pilotArchive(names, options));
        await assert.rejects(() => pilot.acquire(data.api, data.download, { ...data.requested, output: path.join(root, 'out') }), Refused);
        assert.deepEqual(fs.readdirSync(root), []);
    }
    const data = pilotFixture();
    data.artifact.digest = 'sha256:' + 'f'.repeat(64);
    await assert.rejects(() => pilot.acquire(data.api, data.download, { ...data.requested, output: path.join(root, 'out') }), /SHA-256 mismatch/);
    assert.deepEqual(fs.readdirSync(root), []);
});

test('pilot refuses a valid-looking gate that names a different original worker', async t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pilot-worker-mismatch-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    for (const options of [{ worker: 'trace-queue.other' }, { referenceWorker: 'trace-queue.other' }]) {
        const data = pilotFixture(pilotArchive(pilotFiles, options));
        await assert.rejects(() => pilot.acquire(data.api, data.download, { ...data.requested, output: path.join(root, 'out') }),
            /verdict does not bind the selected original attempt directory/);
        assert.deepEqual(fs.readdirSync(root), []);
    }
});

test('pilot cannot replace a destination reserved during download', async t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pilot-race-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const data = pilotFixture();
    const output = path.join(root, 'out');
    await assert.rejects(() => pilot.acquire(data.api, endpoint => {
        fs.mkdirSync(output);
        return data.download(endpoint);
    }, { ...data.requested, output }), { code: 'EEXIST' });
    assert.deepEqual(fs.readdirSync(root), ['out']);
    assert.deepEqual(fs.readdirSync(output), []);
});

test('pilot refuses a newly rerun job before publication', async t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pilot-rerun-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const data = pilotFixture();
    await assert.rejects(() => pilot.acquire(data.api, endpoint => {
        data.runData.run_attempt = 2;
        return data.download(endpoint);
    }, { ...data.requested, output: path.join(root, 'out') }), /unexpected pilot workflow run/);
    assert.deepEqual(fs.readdirSync(root), []);
});
