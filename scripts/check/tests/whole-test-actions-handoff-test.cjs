'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { deflateRawSync } = require('node:zlib');
const { createHash } = require('node:crypto');
const { execFileSync, spawnSync } = require('node:child_process');
const { WORKFLOW_PATH, JOB_NAME, MANIFEST, Refused, discover, sha256, unpack } =
    require('../fetch-whole-test-actions-handoff.cjs');
const { snapshot } = require('../snapshot-release-pr-candidate.cjs');
const { materialize, standalonePackId } = require('../materialize-release-pr-source.cjs');
const { resolveExecutable, sha256File } = require('../git-input-verifier.cjs');
const pilot = require('../fetch-queue-pilot-intake.cjs');
const sourceIntake = require('../fetch-release-pr-source-intake.cjs');

const repo = 'ormastes/simple';
const prefix = 'repos/' + repo;

test('projects protected ancestry status before buffering large GitHub comparisons', () => {
    const fixture = `
        const assert = require('node:assert/strict');
        const child = require('node:child_process');
        const spawn = child.spawnSync;
        const prefix = 'repos/ormastes/simple';
        const workflow = '1'.repeat(40);
        const tip = '2'.repeat(40);
        const endpoint = prefix + '/compare/' + workflow + '...' + tip;
        let status = 'ahead';

        child.spawnSync = (command, args, options) => {
            assert.equal(command, 'gh');
            assert.equal(args[0], 'api');
            assert.deepEqual(args.slice(2, 4), ['--hostname', 'github.com']);
            if (args[1].startsWith(prefix + '/branches/')) {
                assert.equal(args.length, 4);
                return { status: 0, stdout: JSON.stringify({ protected: true, commit: { sha: tip } }) };
            }
            assert.equal(args[1], endpoint);
            const projected = args.length > 4;
            if (projected) assert.deepEqual(args.slice(4), ['--jq', '{status}']);
            return spawn(process.execPath, ['-e', [
                'const status = process.argv[1];',
                'const body = { status, files: [{ patch: "x".repeat(1_200_000) }] };',
                'process.stdout.write(JSON.stringify(process.argv[2] === "true" ? { status } : body));',
            ].join(' '), status, String(projected)], options);
        };

        const { ghApi, protectedWorkflowRevision } = require(process.argv[1]);
        const api = (endpoint, paginate, _hostname, projection) => ghApi(endpoint, paginate, 'github.com', projection);
        assert.throws(() => api(endpoint), { code: 'ENOBUFS' });
        for (status of ['ahead', 'identical']) {
            assert.doesNotThrow(() => protectedWorkflowRevision(api, prefix, workflow));
        }
        for (status of ['behind', 'diverged']) {
            assert.throws(() => protectedWorkflowRevision(api, prefix, workflow), /outside the protected branches/);
        }
    `;
    execFileSync(process.execPath, ['-e', fixture, require.resolve('../fetch-whole-test-actions-handoff.cjs')]);
});

test('projects hosted source intake ancestry comparison before buffering large GitHub responses', () => {
    const fixture = `
        const assert = require('node:assert/strict');
        const child = require('node:child_process');
        const spawn = child.spawnSync;
        const repo = 'ormastes/simple';
        const repoId = 1175797696;
        const prefix = 'repos/' + repo;
        const controlSha = '1'.repeat(40);
        const tip = '2'.repeat(40);
        const runId = 200;
        const workflowId = 429856998;
        const workflowPath = '.github/workflows/whole-test-lanes.yml';
        const branchName = 'release/1.0.0';
        const artifactName = 'release-pr-source-' + runId + '-1';
        const endpoint = prefix + '/compare/' + controlSha + '...' + tip;
        const expectedProjection = '{status, base_commit: {sha: (.base_commit.sha? // null)}, merge_base_commit: {sha: (.merge_base_commit.sha? // null)}}';
        let compareBody = {};
        let compareCalls = 0;

        const runPayload = {
            id: runId, run_attempt: 1, workflow_id: workflowId, path: workflowPath,
            event: 'workflow_dispatch', status: 'completed', conclusion: 'success',
            repository: { id: repoId }, head_repository: { id: repoId },
            head_branch: branchName, head_sha: controlSha,
        };
        const responses = {
            [prefix]: { id: repoId, full_name: repo },
            [prefix + '/branches/' + encodeURIComponent(branchName)]: {
                name: branchName, protected: true, commit: { sha: tip },
            },
            [prefix + '/actions/workflows/whole-test-lanes.yml']: { id: workflowId, path: workflowPath },
            [prefix + '/actions/runs/' + runId]: runPayload,
            [prefix + '/actions/runs/' + runId + '/attempts/1']: runPayload,
            [prefix + '/actions/runs/' + runId + '/attempts/1/jobs?per_page=100']: [{
                jobs: [{
                    id: 98, name: 'Collect release PR source data', status: 'completed', conclusion: 'success',
                    run_id: runId, run_attempt: 1, head_sha: controlSha, head_branch: branchName,
                }],
            }],
            [prefix + '/actions/runs/' + runId + '/artifacts?per_page=100']: [{
                artifacts: [{ id: 300, name: artifactName }],
            }],
            [prefix + '/actions/artifacts/300']: {
                id: 300, name: artifactName, expired: false,
                expires_at: new Date(Date.now() + 3600_000).toISOString(),
                digest: 'sha256:' + 'a'.repeat(64), size_in_bytes: 123,
                workflow_run: {
                    id: runId, repository_id: repoId, head_repository_id: repoId,
                    head_sha: controlSha, head_branch: branchName,
                },
            },
        };

        child.spawnSync = (command, args, options) => {
            assert.equal(command, 'gh');
            assert.equal(args[0], 'api');
            if (args[1] === endpoint) {
                assert.deepEqual(args.slice(2, 4), ['--hostname', 'github.com']);
                const projected = args.length > 4;
                if (projected) {
                    compareCalls++;
                    assert.deepEqual(args.slice(4), ['--jq', expectedProjection]);
                }
                return spawn(process.execPath, ['-e', [
                    'const raw = JSON.parse(process.argv[1]);',
                    'const projected = process.argv[2] === "true";',
                    'if (projected) {',
                    '  const sha = v => (v && typeof v === "object" && typeof v.sha === "string") ? v.sha : null;',
                    '  process.stdout.write(JSON.stringify({',
                    '    status: Object.hasOwn(raw, "status") ? raw.status : null,',
                    '    base_commit: { sha: sha(raw.base_commit) },',
                    '    merge_base_commit: { sha: sha(raw.merge_base_commit) },',
                    '  }));',
                    '} else {',
                    '  process.stdout.write(JSON.stringify({ ...raw, files: [{ patch: "x".repeat(1_200_000) }] }));',
                    '}',
                ].join(' '), JSON.stringify(compareBody), String(projected)], options);
            }
            assert.ok(Object.hasOwn(responses, args[1]), 'unexpected endpoint: ' + args[1]);
            return { status: 0, stdout: JSON.stringify(responses[args[1]]) };
        };

        const { ghApi } = require(process.argv[1]);
        const { discover } = require(process.argv[2]);
        const api = (target, paginate, _hostname, projection) => ghApi(target, paginate, 'github.com', projection);
        const request = { run: runId, attempt: 1, pr: 42, controlSha, candidateSha: '3'.repeat(40) };

        assert.throws(() => api(endpoint), { code: 'ENOBUFS' });
        for (const status of ['ahead', 'identical']) {
            compareBody = { status, base_commit: { sha: controlSha }, merge_base_commit: { sha: controlSha } };
            const found = discover(api, request);
            assert.equal(found.id, 300);
        }
        assert.equal(compareCalls, 2);
        for (const bad of [
            { status: 'behind', base_commit: { sha: controlSha }, merge_base_commit: { sha: controlSha } },
            { status: 'diverged', base_commit: { sha: controlSha }, merge_base_commit: { sha: controlSha } },
            { base_commit: { sha: controlSha }, merge_base_commit: { sha: controlSha } },
            { status: 'ahead', base_commit: { sha: '9'.repeat(40) }, merge_base_commit: { sha: controlSha } },
            { status: 'ahead', base_commit: null, merge_base_commit: { sha: controlSha } },
            { status: 'ahead', base_commit: { sha: controlSha }, merge_base_commit: {} },
            { status: 'ahead', base_commit: { sha: controlSha } },
        ]) {
            compareBody = bad;
            assert.throws(() => discover(api, request), /not an ancestor of the protected release branch/);
        }
        assert.equal(compareCalls, 9);
    `;
    execFileSync(process.execPath, ['-e', fixture,
        require.resolve('../fetch-whole-test-actions-handoff.cjs'),
        require.resolve('../fetch-release-pr-source-intake.cjs')]);
});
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
        [data => { data.pull.mergeable = null; }, /mergeability is pending/],
        [data => { data.pull.state = 'closed'; }, /expected an open pull request/],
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

const packedFeatureDeclaration = 'doc/08_tracking/trace/features/progress.sdn';

function packFixture(t, { omitParent = false, multipleChunks = false, includeFeature = false } = {}) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'candidate-pack-test-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const git = resolveExecutable('git');
    const work = path.join(root, 'work');
    fs.mkdirSync(work);
    const call = (args, input) => execFileSync(git, ['-C', work, '-c', 'user.name=fixture',
        '-c', 'user.email=fixture@example.com', '-c', 'commit.gpgsign=false', ...args], { input, maxBuffer: 4 * 1024 * 1024 });
    const resolve = arg => call(['rev-parse', arg]).toString('ascii').trim();
    call(['init', '-q', '--initial-branch=base']);
    fs.writeFileSync(path.join(work, '.gitattributes'), '*.spl filter=fixture\n');
    call(['add', '.']);
    call(['commit', '-qm', 'older history outside package']);
    const common = resolve('HEAD');
    fs.writeFileSync(path.join(work, 'base.spl'), multipleChunks ? Buffer.alloc(1280 * 1024, 'a') : 'base data\n');
    if (includeFeature) {
        const declaration = path.join(work, packedFeatureDeclaration);
        fs.mkdirSync(path.dirname(declaration), { recursive: true });
        fs.writeFileSync(declaration,
            'design_path: "doc/05_design/queue progress.md"\nrelated:[doc/05_design/queue_progress.md#old]\n');
    }
    call(['add', '.']);
    call(['commit', '-qm', 'base']);
    const base = resolve('HEAD');
    call(['checkout', '-qb', 'head', common]);
    fs.writeFileSync(path.join(work, 'head.spl'), 'head data\n');
    call(['add', '.']);
    call(['commit', '-qm', 'head']);
    const head = resolve('HEAD');
    call(['checkout', '-q', 'base']);
    call(['merge', '-q', '--no-ff', '-m', 'official candidate shape', head]);
    const candidate = resolve('HEAD');
    const tree = resolve('HEAD^{tree}');
    const objects = new Set(omitParent ? [candidate, head] : [candidate, base, head]);
    for (const commit of [candidate, base, head]) {
        objects.add(resolve(`${commit}^{tree}`));
        const records = call(['ls-tree', '-rt', '-z', commit]).toString('utf8').split('\0').filter(Boolean);
        for (const record of records) objects.add(record.split(/[ \t]/)[2]);
    }
    const pack = path.join(root, 'data.pack');
    const packArgs = multipleChunks ? ['pack-objects', '--compression=0', '--stdout'] : ['pack-objects', '--stdout'];
    fs.writeFileSync(pack, call(packArgs, [...objects].join('\n') + '\n'));
    const snapshotFile = path.join(root, 'snapshot.sdn');
    const record = [
        'release_pr_candidate:', '  schema: simple-release-pr-candidate-v1', '  scope: identity-only',
        `  repository: "${repo}"`, '  repository_id: 10', '  pull_request: 42', '  pull_request_id: 500',
        '  target_ref: "refs/heads/release/1.0.0"', `  control_workflow_sha: "${common}"`,
        `  base_sha: "${base}"`, `  head_sha: "${head}"`, `  candidate_sha: "${candidate}"`,
        `  candidate_tree_sha: "${tree}"`, '',
    ].join('\n');
    fs.writeFileSync(snapshotFile, record);
    const options = { git, gitSha256: sha256File(git), output: path.join(root, 'out'), snapshot: snapshotFile,
        snapshotSha256: hash(record), pack, packSha256: sha256File(pack), boundaries: [base, head] };
    return { options, root, work, record, candidate, tree, base, head, common };
}

test('materializes exact shallow bare Git data from a relative CLI output path without ambient config', async t => {
    const { options, root, candidate, tree, base, head } = packFixture(t, { multipleChunks: true, includeFeature: true });
    assert.ok(fs.statSync(options.pack).size > 1024 * 1024);
    const fake = path.join(root, 'not-a-config');
    fs.writeFileSync(fake, 'invalid Git config if consulted\n');
    const result = execFileSync(process.execPath, [path.join(__dirname, '..', 'materialize-release-pr-source.cjs'),
        '--git', options.git, '--git-sha256', options.gitSha256, '--snapshot', options.snapshot,
        '--snapshot-sha256', options.snapshotSha256, '--pack', options.pack, '--pack-sha256', options.packSha256,
        '--parent-boundary', base, '--parent-boundary', head, '--output', 'out'],
        { cwd: root, env: { ...process.env, GIT_CONFIG_GLOBAL: fake }, encoding: 'utf8' });
    assert.match(result, /Verified bare Git candidate under OUTPUT\/ready/);
    assert.deepEqual(fs.readdirSync(options.output), ['ready']);
    const ready = path.join(options.output, 'ready');
    const bare = path.join(ready, 'repo.git');
    assert.equal(fs.readFileSync(path.join(bare, 'HEAD'), 'utf8'), `${candidate}\n`);
    assert.equal(fs.readFileSync(path.join(bare, 'shallow'), 'utf8'), `${base}\n${head}\n`);
    assert.match(fs.readFileSync(path.join(ready, 'workspace.sdn'), 'utf8'), /execution: none/);
    for (const absent of ['hooks', 'index', 'base.spl', '.gitattributes', 'objects/info/alternates', 'refs/replace', 'FETCH_HEAD']) {
        assert.equal(fs.existsSync(path.join(bare, absent)), false, absent);
    }

    let shell;
    try {
        shell = resolveExecutable('sh');
    } catch (error) {
        if (process.platform !== 'win32') throw error;
    }
    await t.test('observes exact candidate and base feature paths in the materialized bare repository', {
        skip: !shell && 'requires a POSIX shell on PATH',
    }, () => {
        const gate = path.join(__dirname, '..', 'trace-enforce-gate.shs').split(path.sep).join('/');
        const barePath = bare.split(path.sep).join('/');
        const receiptPin = sha256File(path.join(ready, 'workspace.sdn'));
        const git = args => execFileSync(options.git, ['--git-dir', bare, ...args], { encoding: 'utf8' }).trim();
        const observe = (revision, treeOid, pin) => spawnSync(shell, [gate,
            '--repo', barePath, '--workspace-receipt-sha256', pin, '--reader-git-sha256', options.gitSha256,
            '--feature-path-references', revision, treeOid, packedFeatureDeclaration,
        ], { cwd: root, encoding: 'utf8' });

        for (const [revision, treeOid] of [[candidate, tree], [base, git(['rev-parse', base + '^{tree}'])]]) {
            const blob = git(['rev-parse', revision + ':' + packedFeatureDeclaration]);
            const result = observe(revision, treeOid, receiptPin);
            assert.ifError(result.error);
            assert.equal(result.status, 0, result.stderr);
            assert.deepEqual(result.stdout.trimEnd().split(/\r?\n/), [
                'schema: "simple.trace-feature-path-references/v1"',
                'scope: "selected-feature-declaration"',
                'commit: "' + revision + '"',
                'tree: "' + treeOid + '"',
                'source_path: "' + packedFeatureDeclaration + '"',
                'source_blob: "' + blob + '"',
                'references |line, byte_column, byte_length, target_path|',
                '    1, 15, 31, "doc/05_design/queue progress.md"',
                '    2, 10, 31, "doc/05_design/queue_progress.md"',
            ]);
        }

        const refused = observe(candidate, tree, '0'.repeat(64));
        assert.ifError(refused.error);
        assert.equal(refused.status, 2, refused.stderr);
        assert.equal(refused.stdout, '');
        assert.match(refused.stderr, /workspace receipt digest differs/);
        assert.deepEqual(fs.readdirSync(ready).sort(), ['repo.git', 'snapshot.sdn', 'workspace.sdn']);
        assert.equal(fs.existsSync(path.join(bare, 'index')), false);
        assert.equal(sha256File(path.join(ready, 'workspace.sdn')), receiptPin);
    });
});

test('refuses wrong Git and pack hashes or arbitrary shallow boundary before publishing', t => {
    const { options, common } = packFixture(t);
    for (const edit of [
        { gitSha256: '0'.repeat(64) }, { packSha256: '0'.repeat(64) }, { snapshotSha256: '0'.repeat(64) },
        { boundaries: [options.boundaries[0], common] }, { boundaries: [...options.boundaries].reverse() },
    ]) {
        assert.throws(() => materialize({ ...options, ...edit }), /digest|boundary|identity/);
        assert.equal(fs.existsSync(options.output), false);
    }
});

test('refuses wrong candidate tree and absence of an allowed parent object', t => {
    const data = packFixture(t, { omitParent: true });
    const alternate = process.env.GIT_ALTERNATE_OBJECT_DIRECTORIES;
    process.env.GIT_ALTERNATE_OBJECT_DIRECTORIES = path.join(data.work, '.git', 'objects');
    try {
        assert.throws(() => materialize(data.options), /Git .* failed|boundary objects/);
    } finally {
        if (alternate === undefined) delete process.env.GIT_ALTERNATE_OBJECT_DIRECTORIES;
        else process.env.GIT_ALTERNATE_OBJECT_DIRECTORIES = alternate;
    }
    assert.equal(fs.existsSync(data.options.output), false);
    const valid = packFixture(t);
    const wrong = valid.record.replace(`candidate_tree_sha: "${valid.tree}"`, `candidate_tree_sha: "${'0'.repeat(40)}"`);
    fs.writeFileSync(valid.options.snapshot, wrong);
    assert.throws(() => materialize({ ...valid.options, snapshotSha256: hash(wrong) }), /tree or ordered parents differ/);
    assert.equal(fs.existsSync(valid.options.output), false);
    const reversed = valid.record.replace(`base_sha: "${valid.base}"`, `base_sha: "${valid.head}"`)
        .replace(`head_sha: "${valid.head}"`, `head_sha: "${valid.base}"`);
    fs.writeFileSync(valid.options.snapshot, reversed);
    assert.throws(() => materialize({ ...valid.options, snapshotSha256: hash(reversed), boundaries: [valid.head, valid.base] }),
        /tree or ordered parents differ/);
    assert.equal(fs.existsSync(valid.options.output), false);
});

test('candidate materialization does not replace an existing destination', t => {
    const { options } = packFixture(t);
    fs.mkdirSync(options.output);
    assert.throws(() => materialize(options), /already exists/);
    assert.deepEqual(fs.readdirSync(options.output), []);
});

test('refuses authentic pack bytes with a trailer after the Git object pack', t => {
    const { options } = packFixture(t);
    fs.appendFileSync(options.pack, Buffer.from([0, 0xff, 0x0a, 0xa5]));
    assert.throws(() => materialize({ ...options, packSha256: sha256File(options.pack) }),
        /invalid standalone pack framing|installed pack size differs|Git index-pack failed: .*pack has junk at the end/);
    assert.equal(fs.existsSync(options.output), false);
});

test('accepts only the exact pack success frame without forwarded bytes', () => {
    const frame = Buffer.from(`pack\t${sha}\n`);
    assert.equal(standalonePackId(frame), sha);
    assert.throws(() => standalonePackId(Buffer.concat([frame, Buffer.from('trailing-fixture')])),
        /invalid standalone pack framing/);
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

test('pilot refuses expired or changed artifact metadata after download', async t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pilot-artifact-freshness-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const output = path.join(root, 'out');
    for (const [change, expected] of [
        [artifact => { artifact.expired = true; }, /expired/],
        [artifact => { artifact.expires_at = '2000-01-01T00:00:00Z'; }, /expired/],
        [artifact => { artifact.digest = 'sha256:' + '0'.repeat(64); }, /artifact changed/],
        [artifact => { artifact.size_in_bytes++; }, /artifact changed/],
        [artifact => { artifact.id++; }, /does not bind/],
        [artifact => { artifact.workflow_run.repository_id = 999; }, /does not bind/],
    ]) {
        const data = pilotFixture();
        await assert.rejects(() => pilot.acquire(data.api, endpoint => {
            const bytes = data.download(endpoint);
            change(data.artifact);
            return bytes;
        }, { ...data.requested, output }), expected);
        assert.deepEqual(fs.readdirSync(root), []);
    }

    const valid = pilotFixture();
    await pilot.acquire(valid.api, endpoint => {
        valid.artifact.expires_at = new Date(Date.now() + 7200_000).toISOString();
        return valid.download(endpoint);
    }, { ...valid.requested, output });
    assert.equal(fs.existsSync(path.join(output, 'ready', 'intake.sdn')), true);
});

function sourceIntakeFixture(t, mutate = () => {}) {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'release-pr-source-intake-test-'));
    t.after(() => fs.rmSync(directory, { recursive: true, force: true }));
    const data = releaseSnapshotFixture();
    data.repository.id = data.options.repositoryId = 1175797696;
    const control = data.options.controlSha;
    data.comparison.base_commit = data.comparison.merge_base_commit = { sha: control };
    const workflow = { id: 429856998, path: '.github/workflows/whole-test-lanes.yml' };
    const runRecord = { id: 200, run_attempt: 1, workflow_id: workflow.id, path: workflow.path,
        event: 'workflow_dispatch', status: 'completed', conclusion: 'success', repository: data.repository,
        head_repository: data.repository, head_branch: 'release/1.0.0', head_sha: control };
    const attemptRecord = { ...runRecord };
    const job = { id: 98, name: 'Collect release PR source data', status: 'completed', conclusion: 'success',
        run_id: 200, run_attempt: 1, head_sha: control, head_branch: 'release/1.0.0' };
    const artifact = { id: 300, name: 'release-pr-source-200-1', expired: false,
        expires_at: new Date(Date.now() + 60000).toISOString(), workflow_run: { id: 200, repository_id: data.repository.id,
            head_repository_id: data.repository.id, head_sha: control, head_branch: 'release/1.0.0' } };
    const list = [{ id: artifact.id, name: artifact.name }];
    const digest = value => createHash('sha256').update(value).digest('hex');
    const snapshotBytes = Buffer.from(snapshot(data.api, data.options));
    const pack = Buffer.from('opaque data; never checked out or executed');
    const contents = {
        'source.pack': pack,
        'snapshot.sdn': snapshotBytes,
        'source.sdn': Buffer.from([
            'release_pr_source:', '  schema: simple-release-pr-source-v1', '  scope: git-data-only', '  execution: none',
            `  candidate_sha: "${data.options.candidateSha}"`, `  tree_sha: "${data.tree}"`,
            `  base_sha: "${data.base}"`, `  head_sha: "${data.head}"`,
            `  snapshot_sha256: "${digest(snapshotBytes)}"`, `  pack_sha256: "${digest(pack)}"`,
            `  git_sha256: "${'1'.repeat(64)}"`, '',
        ].join('\n')),
    };
    mutate(contents);
    const archive = archiveBytes(Object.keys(contents), { contents });
    artifact.digest = 'sha256:' + digest(archive);
    artifact.size_in_bytes = archive.length;
    const mapping = {
        [prefix + '/actions/workflows/whole-test-lanes.yml']: workflow,
        [run]: runRecord,
        [attempt]: attemptRecord,
        [jobs]: [{ jobs: [job] }],
        [artifacts]: [{ artifacts: list }],
        [artifactPath]: artifact,
    };
    const observations = { run: 0, download: 0 };
    const api = endpoint => {
        if (endpoint === run) observations.run++;
        return Object.hasOwn(mapping, endpoint) ? mapping[endpoint] : data.api(endpoint);
    };
    const request = { run: 200, attempt: 1, pr: data.options.pr, controlSha: control,
        candidateSha: data.options.candidateSha, output: path.join(directory, 'output') };
    const download = async (endpoint, output, bytes) => {
        observations.download++;
        assert.equal(endpoint, artifactPath + '/zip');
        assert.equal(bytes, archive.length);
        fs.writeFileSync(output, archive, { flag: 'wx' });
    };
    return { request, api, download, artifact, runRecord, attemptRecord, list, data, contents, observations };
}

test('hosted source intake authenticates archive, candidate, and run before atomic publication', async t => {
    const sample = sourceIntakeFixture(t);
    await sourceIntake.acquire(sample.api, sample.download, sample.request);
    const ready = path.join(sample.request.output, 'ready');
    assert.deepEqual(fs.readdirSync(ready).sort(), ['intake.sdn', 'snapshot.sdn', 'source.pack', 'source.sdn']);
    for (const [name, bytes] of Object.entries(sample.contents)) {
        assert.deepEqual(fs.readFileSync(path.join(ready, name)), bytes);
    }
    const receipt = fs.readFileSync(path.join(ready, 'intake.sdn'), 'utf8');
    assert.match(receipt, /execution: none\n/);
    assert.match(receipt, /job_id: 98\n/);
    assert.match(receipt, /artifact_name: "release-pr-source-200-1"\n/);
    assert.equal(sample.observations.run, 3);
});

test('hosted source intake refuses rerequested attempts and artifact identity before download', async t => {
    for (const [edit, expected] of [
        [f => { f.request.attempt = 2; }, /first run attempt/],
        [f => { f.attemptRecord.run_attempt = 2; }, /workflow, branch or attempt/],
        [f => { f.runRecord.head_branch = 'main'; }, /workflow, branch or attempt/],
        [f => { f.list.push(f.list[0]); }, /one owned source artifact/],
        [f => { f.artifact.workflow_run.head_sha = f.request.candidateSha; }, /unexpected owner/],
        [f => { f.artifact.expired = true; }, /expired/],
        [f => { f.artifact.digest = 'sha256:invalid'; }, /oversized or has an unexpected owner/],
    ]) {
        const sample = sourceIntakeFixture(t);
        edit(sample);
        await assert.rejects(sourceIntake.acquire(sample.api, sample.download, sample.request), expected);
        assert.equal(sample.observations.download, 0);
        assert.equal(fs.existsSync(sample.request.output), false);
    }
});

test('hosted source intake re-samples live PR and run after the download', async t => {
    for (const [edit, expected] of [
        [f => { f.runRecord.run_attempt = 2; }, /workflow, branch or attempt/],
        [f => { f.artifact.digest = 'sha256:' + 'f'.repeat(64); }, /artifact changed/],
        [f => { f.data.pull.merge_commit_sha = '1'.repeat(40); }, /official pull request merge ref/],
        [f => { ++f.data.pull.id; }, /fresh API candidate identity/],
    ]) {
        const sample = sourceIntakeFixture(t);
        const download = async (...args) => {
            await sample.download(...args);
            edit(sample);
        };
        await assert.rejects(sourceIntake.acquire(sample.api, download, sample.request), expected);
        assert.equal(sample.observations.download, 1);
        assert.equal(fs.existsSync(sample.request.output), false);
    }
});

test('hosted source intake refuses a rerun during the final PR sample', async t => {
    const sample = sourceIntakeFixture(t);
    const pullPath = `repos/ormastes/simple/pulls/${sample.request.pr}`;
    const api = endpoint => {
        if (endpoint === pullPath && sample.observations.run === 2) {
            sample.runRecord.run_attempt = 2;
        }
        return sample.api(endpoint);
    };
    await assert.rejects(sourceIntake.acquire(api, sample.download, sample.request), /workflow, branch or attempt/);
    assert.equal(sample.observations.download, 1);
    assert.equal(fs.existsSync(sample.request.output), false);
});

test('hosted source intake rejects the wrong archive, snapshot or source receipt', async t => {
    for (const [edit, expected] of [
        [contents => { contents['extra.bin'] = Buffer.from('unselected member'); }, /unknown or duplicate members/],
        [contents => { contents['source.sdn'] = Buffer.alloc(65537, 49); }, /ZIP member exceeds/],
        [contents => { contents['snapshot.sdn'] = Buffer.from('stale'); }, /initial API candidate identity/],
        [contents => { contents['source.pack'] = Buffer.from('unbound pack'); }, /source receipt does not bind/],
    ]) {
        const sample = sourceIntakeFixture(t, edit);
        await assert.rejects(sourceIntake.acquire(sample.api, sample.download, sample.request), expected);
        assert.equal(sample.observations.run, 1, 'validate archive and receipt before the fresh API sample');
        assert.equal(fs.existsSync(sample.request.output), false);
    }
    const sample = sourceIntakeFixture(t);
    sample.artifact.digest = 'sha256:' + 'f'.repeat(64);
    await assert.rejects(sourceIntake.acquire(sample.api, sample.download, sample.request), /artifact SHA-256 mismatch/);
    assert.equal(fs.existsSync(sample.request.output), false);
});
