'use strict';

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');
const { pathToFileURL } = require('node:url');
const { resolveExecutable, sha256File } = require('../git-input-verifier.cjs');
const { collect } = require('../pack-release-pr-source.cjs');

const git = resolveExecutable('git');
const gitSha256 = sha256File(git);
const branch = 'release/1.0.0';
const repoId = 1175797696;
const control = '1111111111111111111111111111111111111111';
const pr = 42;

function gitCommand(args, cwd, input) {
    const result = spawnSync(git, args, { cwd, input, encoding: 'utf8', windowsHide: true });
    assert.equal(result.status, 0, result.stderr);
    return result.stdout.trimEnd();
}

function fixture(t) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'release-source-fixture-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const origin = path.join(root, 'official');
    fs.mkdirSync(origin);
    gitCommand(['init', '--quiet', '--bare', '--object-format=sha1'], origin);
    gitCommand(['config', 'user.name', 'Source fixture'], origin);
    gitCommand(['config', 'user.email', 'source@example.invalid'], origin);
    const blob = gitCommand(['hash-object', '-w', '--stdin'], origin, 'candidate data\n');
    const tree = gitCommand(['mktree'], origin, `100644 blob ${blob}\tfixture.md\n`);
    const base = gitCommand(['commit-tree', tree, '-m', 'release base'], origin);
    const head = gitCommand(['commit-tree', tree, '-p', base, '-m', 'PR head'], origin);
    const candidate = gitCommand(['commit-tree', tree, '-p', base, '-p', head, '-m', 'merge ref'], origin);
    gitCommand(['update-ref', `refs/pull/${pr}/merge`, candidate], origin);
    const options = { git, gitSha256, controlSha: control, candidateSha: candidate, pr, output: path.join(root, 'output') };
    function api(endpoint) {
        if (endpoint === 'repos/ormastes/simple') return { id: repoId, full_name: 'ormastes/simple' };
        if (endpoint.includes('/branches/')) return { name: branch, protected: true, commit: { sha: base } };
        if (endpoint.includes('/compare/')) return { status: 'ahead' };
        if (endpoint.endsWith(`/pulls/${pr}`)) return { id: 43, number: pr, state: 'open', merged: false, mergeable: true,
            base: { ref: branch, repo: { id: repoId }, sha: base }, head: { repo: { id: repoId }, sha: head },
            merge_commit_sha: candidate };
        if (endpoint.endsWith(`/git/ref/pull/${pr}/merge`)) return { ref: `refs/pull/${pr}/merge`,
            object: { type: 'commit', sha: candidate } };
        if (endpoint.endsWith(`/git/commits/${candidate}`)) return { sha: candidate, tree: { sha: tree },
            parents: [{ sha: base }, { sha: head }] };
        assert.fail(`unexpected API route: ${endpoint}`);
    }
    function runGit(exe, argv, config) {
        assert.equal(exe, git);
        assert.equal(config.env.GIT_CONFIG_NOSYSTEM, '1');
        assert.equal(config.env.GIT_ALLOW_PROTOCOL, 'https');
        assert.equal(config.env.GIT_TERMINAL_PROMPT, '0');
        assert.ok(!Object.keys(config.env).some(key => /TOKEN|ASKPASS|AUTH|CREDENTIAL/i.test(key) && key !== 'GIT_TERMINAL_PROMPT'));
        if (!argv.includes('fetch')) return spawnSync(exe, argv, config);
        assert.ok(argv.includes('--no-write-fetch-head'));
        assert.ok(argv.includes('--no-recurse-submodules'));
        assert.ok(argv.includes('--depth=2'));
        assert.deepEqual(argv.slice(-2), ['https://github.com/ormastes/simple.git', `refs/pull/${pr}/merge:refs/heads/candidate`]);
        // Substitute a hermetic file transport only at the test process seam.
        const fetchIndex = argv.indexOf('fetch');
        const testArgs = [...argv.slice(0, fetchIndex), '-c', 'protocol.file.allow=always',
            ...argv.slice(fetchIndex, -2), pathToFileURL(origin).href, argv.at(-1)];
        return spawnSync(exe, testArgs, { ...config, env: { ...config.env, GIT_ALLOW_PROTOCOL: 'file' } });
    }
    return { root, origin, blob, tree, base, head, candidate, options, api, runGit };
}

test('collects the exact official ref into a standalone bounded data pack', (t) => {
    const f = fixture(t);
    const receipt = collect(f.options, f);
    assert.match(receipt, /scope: git-data-only\n  execution: none/);
    const ready = path.join(f.options.output, 'ready');
    assert.deepEqual(fs.readdirSync(ready).sort(), ['snapshot.sdn', 'source.pack', 'source.sdn']);
    const pack = path.join(ready, 'source.pack');
    assert.ok(receipt.includes(`pack_sha256: "${sha256File(pack)}"`));
    assert.ok(receipt.includes(`snapshot_sha256: "${sha256File(path.join(ready, 'snapshot.sdn'))}"`));

    const imported = path.join(f.root, 'imported');
    fs.mkdirSync(imported);
    gitCommand(['init', '--quiet', '--bare', '--object-format=sha1'], imported);
    fs.writeFileSync(path.join(imported, 'shallow'), `${f.base}\n${f.head}\n`);
    gitCommand(['index-pack', '--stdin', '--strict'], imported, fs.readFileSync(pack));
    gitCommand(['update-ref', '--no-deref', 'HEAD', f.candidate], imported);
    gitCommand(['fsck', '--strict', '--full', '--no-reflogs'], imported);
    assert.equal(gitCommand(['rev-parse', 'HEAD^{tree}'], imported), f.tree);
    assert.equal(gitCommand(['cat-file', 'blob', f.blob], imported), 'candidate data');
    assert.equal(gitCommand(['rev-list', '--count', 'HEAD'], imported), '3');
    assert.equal(gitCommand(['remote'], imported), '');
});

test('refuses when the official ref changed before fetch', (t) => {
    const f = fixture(t);
    gitCommand(['update-ref', `refs/pull/${pr}/merge`, f.head], f.origin);
    assert.throws(() => collect(f.options, f), /official merge ref moved/);
    assert.ok(!fs.existsSync(f.options.output));
});

test('refuses a forged candidate tree and reordered parent snapshot', (t) => {
    const f = fixture(t);
    const commit = `/git/commits/${f.candidate}`;
    assert.throws(() => collect(f.options, { ...f, api: endpoint => {
        const value = f.api(endpoint);
        return endpoint.endsWith(commit) ? { ...value, tree: { sha: f.blob } } : value;
    } }), /tree differs/);
    assert.throws(() => collect(f.options, { ...f, api: endpoint => {
        const value = f.api(endpoint);
        return endpoint.endsWith(commit) ? { ...value, parents: [...value.parents].reverse() } : value;
    } }), /ordered release base/);
    assert.ok(!fs.existsSync(f.options.output));
});

test('refuses a changed official snapshot after packaging', (t) => {
    const f = fixture(t);
    let calls = 0;
    const api = endpoint => {
        const value = f.api(endpoint);
        if (!endpoint.endsWith(`/pulls/${pr}`) || ++calls <= 2) return value;
        return { ...value, id: value.id + 1 };
    };
    assert.throws(() => collect(f.options, { ...f, api }), /snapshot changed during source packaging/);
    assert.ok(!fs.existsSync(f.options.output));
});

test('refuses a missing ref, wrong tool digest, or occupied destination', (t) => {
    const f = fixture(t);
    gitCommand(['update-ref', '-d', `refs/pull/${pr}/merge`], f.origin);
    assert.throws(() => collect(f.options, f), /Git fetch failed/);
    assert.throws(() => collect({ ...f.options, gitSha256: '1'.repeat(64) }, f), /Git executable identity mismatch/);
    assert.ok(!fs.existsSync(f.options.output));
    fs.mkdirSync(f.options.output);
    assert.throws(() => collect(f.options, f), /source output already exists/);
});

test('CLI refuses a pull request number ending in a newline before Git or API access', () => {
    const producer = path.join(__dirname, '../pack-release-pr-source.cjs');
    const result = spawnSync(process.execPath, [producer, '--pr', '42\n'], { encoding: 'utf8', windowsHide: true });
    assert.equal(result.status, 2, result.stderr);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, /^release-pr-source: expected exact pull request number\r?\n$/);
});
