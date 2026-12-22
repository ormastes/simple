'use strict';

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');
const { pathToFileURL } = require('node:url');
const { resolveExecutable, sha256File } = require('../git-input-verifier.cjs');
const { collect, collectSelectedSource } = require('../pack-release-pr-source.cjs');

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

function fixture(t, { queue = false, changedNamespace = false } = {}) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'release-source-fixture-'));
    t.after(() => fs.rmSync(root, { recursive: true, force: true }));
    const origin = path.join(root, 'official');
    fs.mkdirSync(origin);
    gitCommand(['init', '--quiet', '--bare', '--object-format=sha1'], origin);
    gitCommand(['config', 'user.name', 'Source fixture'], origin);
    gitCommand(['config', 'user.email', 'source@example.invalid'], origin);
    const blob = gitCommand(['hash-object', '-w', '--stdin'], origin, 'candidate data\n');
    const entries = [['100644 blob', blob, 'fixture.md']];
    const makeTree = rows => gitCommand(['mktree'], origin,
        rows.map(([kind, oid, name]) => kind + ' ' + oid + '\t' + name + '\n').join(''));
    const blobOf = data => gitCommand(['hash-object', '-w', '--stdin'], origin, data);
    const queueTree = change => {
        const registry = blobOf([
            'schema: "simple.trace-namespaces/v1"',
            'namespaces |namespace_id, feature_key, owner, declaration_path, prefix_code, delegated_roots|',
            '    queue_ctrl, queue_ctrl_pilot, queue-ctrl-team, doc/08_tracking/trace/features/queue_ctrl_pilot.sdn, QUEUE, '
                + (change ? 'src/app/' : 'src/app/queue_ctrl_pilot/') + '\n',
        ].join('\n'));
        const declaration = blobOf('design_path: "doc/05_design/queue progress.md"\n');
        const featureTree = makeTree([['100644 blob', declaration, 'queue_ctrl_pilot.sdn']]);
        const traceTree = makeTree([['040000 tree', featureTree, 'features']]);
        const trackingTree = makeTree([['040000 tree', traceTree, 'trace']]);
        const docTree = makeTree([['040000 tree', trackingTree, '08_tracking']]);
        const policyTree = makeTree([['100644 blob', registry, 'namespaces.sdn']]);
        const configTree = makeTree([['040000 tree', policyTree, 'traceability']]);
        return makeTree([...entries, ['040000 tree', docTree, 'doc'], ['040000 tree', configTree, 'config']]);
    };
    const baseTree = queue ? queueTree(false) : makeTree(entries);
    const tree = changedNamespace ? queueTree(true) : baseTree;
    const base = gitCommand(['commit-tree', baseTree, '-m', 'release base'], origin);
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

test('observes registered queue paths from stock source data and refuses changed authority', t => {
    let shell;
    try {
        shell = resolveExecutable('sh');
    } catch (error) {
        if (process.platform !== 'win32') throw error;
        t.skip('requires a POSIX shell on PATH');
        return;
    }
    const helper = path.join(__dirname, '..', 'observe-release-pr-queue-paths.shs').split(path.sep).join('/');
    for (const changedNamespace of [false, true]) {
        const f = fixture(t, { queue: true, changedNamespace });
        collect(f.options, f);
        const ready = path.join(f.options.output, 'ready');
        const sourceReceipt = sha256File(path.join(ready, 'source.sdn'));
        const data = spawnSync(shell, [helper, ready.split(path.sep).join('/'), f.root.split(path.sep).join('/')],
            { encoding: 'utf8' });
        assert.ifError(data.error);
        if (changedNamespace) {
            assert.equal(data.status, 2, data.stderr);
            assert.equal(data.stdout, '');
            assert.match(data.stderr, /candidate namespace registry differs from BASE/);
        } else {
            assert.equal(data.status, 0, data.stderr);
            const lines = data.stdout.trimEnd().split(/\r?\n/);
            assert.deepEqual(lines.filter(line => line.startsWith('commit: ')), [
                'commit: "' + f.base + '"', 'commit: "' + f.candidate + '"',
            ]);
            assert.deepEqual(lines.filter(line => line.startsWith('    ')), [
                '    1, 15, 31, "doc/05_design/queue progress.md"',
                '    1, 15, 31, "doc/05_design/queue progress.md"',
            ]);
            assert.equal(lines.filter(line => line === 'scope: "selected-feature-declaration"').length, 2);
        }
        assert.deepEqual(fs.readdirSync(ready).sort(), ['snapshot.sdn', 'source.pack', 'source.sdn']);
        assert.equal(sha256File(path.join(ready, 'source.sdn')), sourceReceipt);
        assert.deepEqual(fs.readdirSync(f.root).sort(), ['official', 'output']);
    }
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

function headPinned(f) {
    return { ...f.options, candidateSha: undefined, expectedHeadSha: f.head };
}

function isPull(endpoint) {
    return endpoint.endsWith(`/pulls/${pr}`);
}

test('head-pinned collection waits for a new official merge after the release base advances', async (t) => {
    const f = fixture(t);
    const base = gitCommand(['commit-tree', f.tree, '-p', f.base, '-m', 'advanced release'], f.origin);
    const candidate = gitCommand(['commit-tree', f.tree, '-p', base, '-p', f.head, '-m', 'fresh merge'], f.origin);
    gitCommand(['update-ref', `refs/pull/${pr}/merge`, candidate], f.origin);
    const waits = [];
    let pulls = 0;
    const api = endpoint => {
        if (endpoint.endsWith(`/git/commits/${candidate}`)) {
            return { sha: candidate, tree: { sha: f.tree }, parents: [{ sha: base }, { sha: f.head }] };
        }
        const value = f.api(endpoint);
        if (isPull(endpoint)) {
            if (++pulls === 1) return value;
            if (pulls === 2) return { ...value, mergeable: null };
            return { ...value, base: { ...value.base, sha: base }, merge_commit_sha: candidate };
        }
        if (endpoint.includes('/branches/')) return { ...value, commit: { sha: base } };
        if (endpoint.includes('/git/ref/pull/')) return { ...value, object: { ...value.object, sha: candidate } };
        return value;
    };
    const receipt = await collectSelectedSource(headPinned(f), { ...f, api, wait: async ms => waits.push(ms) });
    assert.deepEqual(waits, [1000, 2000]);
    assert.match(receipt, new RegExp(`base_sha: "${base}"`));
    assert.match(receipt, new RegExp(`head_sha: "${f.head}"`));
    assert.match(receipt, new RegExp(`candidate_sha: "${candidate}"`));
    assert.match(receipt, /execution: none/);
    assert.deepEqual(fs.readdirSync(path.join(f.options.output, 'ready')).sort(),
        ['snapshot.sdn', 'source.pack', 'source.sdn']);
});

test('only pending mergeability or a stale published base gets bounded retries on the same pinned PR', async (t) => {
    const f = fixture(t);
    const cases = [
        [() => ({ mergeable: null }), [1000, 2000, 4000, 8000], /still pending/],
        [() => ({ mergeable: false }), [], /expected a mergeable pull request/],
        [() => ({ mergeable: undefined }), [], /expected a mergeable pull request/],
        [value => ({ base: { ...value.base, sha: 'a'.repeat(40) } }), [1000, 2000, 4000, 8000], /base is still stale/],
        [value => ({ base: { ...value.base, sha: 'malformed' } }), [], /invalid pull request base/],
        [value => ({ mergeable: null, base: { ...value.base, sha: 'malformed' } }), [], /invalid pull request base/],
        [(value, n) => ({ base: { ...value.base, sha: 'a'.repeat(40) }, id: value.id + (n > 1 ? 1 : 0) }),
            [1000], /identity changed/],
        [(value) => ({ mergeable: null, head: { ...value.head, sha: f.base } }), [], /identity changed/],
        [(value, n) => ({ mergeable: null, id: value.id + (n > 1 ? 1 : 0) }), [1000], /identity changed/],
        [(value, n) => n === 1 ? { mergeable: null }
            : { mergeable: true, head: { ...value.head, sha: f.base } }, [1000], /identity changed/],
        [() => { throw new Error('API unavailable'); }, [], /API unavailable/],
    ];
    for (const [mutation, expectedWaits, diagnostic] of cases) {
        const waits = [];
        let pulls = 0;
        const api = endpoint => {
            const value = f.api(endpoint);
            if (!isPull(endpoint)) return value;
            return { ...value, ...mutation(value, ++pulls) };
        };
        await assert.rejects(collectSelectedSource(headPinned(f), {
            api, wait: async ms => waits.push(ms), runGit: () => assert.fail('an unselected candidate must not reach Git'),
        }), diagnostic);
        assert.deepEqual(waits, expectedWaits);
        assert.equal(pulls, expectedWaits.length + 1);
        assert.ok(!fs.existsSync(f.options.output));
    }
});

test('selection does not use a stale merge ref or an altered head on the first exact snapshot', async (t) => {
    const f = fixture(t);
    let pullReads = 0;
    const changedHead = endpoint => {
        const value = f.api(endpoint);
        if (!isPull(endpoint) || ++pullReads === 1) return value;
        return { ...value, head: { ...value.head, sha: f.base } };
    };
    const unexpectedWait = async () => assert.fail('a selected merge must never be retried or reselected');
    await assert.rejects(collectSelectedSource(headPinned(f), { api: changedHead, wait: unexpectedWait }),
        /identity changed after selection/);
    const staleRef = endpoint => {
        const value = f.api(endpoint);
        return endpoint.includes('/git/ref/pull/') ? { ...value, object: { ...value.object, sha: f.base } } : value;
    };
    await assert.rejects(collectSelectedSource(headPinned(f), { api: staleRef, wait: unexpectedWait }),
        /does not match the exact requested candidate/);
    assert.ok(!fs.existsSync(f.options.output));
});

test('once pinned, a new base during packaging is refused without reselection', async (t) => {
    const f = fixture(t);
    let packed = false;
    let fetches = 0;
    const laterBase = 'a'.repeat(40);
    const laterCandidate = 'b'.repeat(40);
    const api = endpoint => {
        const value = f.api(endpoint);
        if (!packed) return value;
        if (isPull(endpoint)) return { ...value, base: { ...value.base, sha: laterBase }, merge_commit_sha: laterCandidate };
        if (endpoint.includes('/branches/')) return { ...value, commit: { sha: laterBase } };
        if (endpoint.includes('/git/ref/pull/')) return { ...value, object: { ...value.object, sha: laterCandidate } };
        return value;
    };
    const runGit = (exe, argv, config) => {
        const output = f.runGit(exe, argv, config);
        if (argv.includes('fetch')) fetches++;
        if (argv.includes('pack-objects')) packed = true;
        return output;
    };
    await assert.rejects(collectSelectedSource(headPinned(f), { api, runGit,
        wait: async () => assert.fail('changed release must not select another candidate') }),
    /does not match the exact requested candidate/);
    assert.equal(fetches, 1);
    assert.ok(!fs.existsSync(f.options.output));
});

test('an exact pull request refusal before fetching or publishing never retries or publishes', async (t) => {
    const f = fixture(t);
    const refusals = [
        [{ state: 'closed', mergeable: null }, 'expected an open pull request'],
        [{ mergeable: null }, 'mergeability is pending'],
        [{ mergeable: false }, 'pull request is unmergeable'],
        [{ mergeable: undefined }, 'invalid GitHub pull request mergeability value'],
    ];
    for (const [patch, diagnostic] of refusals) {
        for (const final of [false, true]) {
            let pulls = 0;
            let fetches = 0;
            let packed = false;
            const api = endpoint => {
                const value = f.api(endpoint);
                if (!isPull(endpoint) || ++pulls === 1) return value;
                return (final ? packed : true) ? { ...value, ...patch } : value;
            };
            const runGit = (exe, argv, config) => {
                if (argv.includes('fetch')) fetches++;
                const output = f.runGit(exe, argv, config);
                if (argv.includes('pack-objects')) packed = true;
                return output;
            };
            const wait = async () => assert.fail('a selected candidate must never wait or reselect');
            const stage = final ? 'before publishing source' : 'before fetching source';
            await assert.rejects(collectSelectedSource(headPinned(f), { api, runGit, wait }),
                new RegExp(`${stage}: .*${diagnostic}`));
            assert.equal(fetches, Number(final));
            assert.equal(pulls, final ? 4 : 2);
            assert.ok(!fs.existsSync(f.options.output));
        }
    }
});

test('old exact-SHA route never waits, and the CLI requires exactly one selector', async (t) => {
    const f = fixture(t);
    const wait = async () => assert.fail('exact SHA mode must never wait or reselect');
    const api = endpoint => {
        const value = f.api(endpoint);
        return isPull(endpoint) ? { ...value, mergeable: null } : value;
    };
    await assert.rejects(collectSelectedSource(f.options, { api, wait }), /before fetching source: .*mergeability is pending/);
    const stale = endpoint => {
        const value = f.api(endpoint);
        return isPull(endpoint) ? { ...value, base: { ...value.base, sha: 'a'.repeat(40) } } : value;
    };
    await assert.rejects(collectSelectedSource(f.options, { api: stale, wait }), /pull request base is stale/);
    await assert.rejects(collectSelectedSource({ ...f.options, candidateSha: 'a'.repeat(40) }, { api: f.api, wait }),
        /does not match the exact requested candidate/);
    const producer = path.join(__dirname, '../pack-release-pr-source.cjs');
    for (const selectors of [[], ['--candidate-sha', f.candidate, '--expected-head-sha', f.head]]) {
        const run = spawnSync(process.execPath, [producer, '--pr', '42', ...selectors], { encoding: 'utf8', windowsHide: true });
        assert.equal(run.status, 2, run.stderr);
        assert.match(run.stderr, /select exactly one/);
    }
});
