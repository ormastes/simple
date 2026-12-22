#!/usr/bin/env node
'use strict';

// Protected, data-only producer. This tool does not qualify a workflow run,
// check out a candidate, execute its code, or admit a test receipt.
const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { spawnSync } = require('node:child_process');
const { parseArgs } = require('node:util');
const { ghApi } = require('./fetch-whole-test-actions-handoff.cjs');
const { sha256File } = require('./git-input-verifier.cjs');
const { snapshotIdentity, snapshotRecord, selectFreshCandidate } = require('./snapshot-release-pr-candidate.cjs');

const REPOSITORY = 'ormastes/simple';
const REPOSITORY_ID = 1175797696;
const REMOTE = 'https://github.com/ormastes/simple.git';
// Bound ready publication. Fetch and pack creation still use runner scratch.
const MAX_PACK = 2 * 1024 * 1024 * 1024;
const DIGEST = /^[a-f0-9]{64}$(?![\s\S])/;

function requireThat(condition, reason) {
    if (!condition) throw new Error(reason);
}

function gitQuery(git, digest, scratch, runGit) {
    const config = path.join(scratch, 'empty.gitconfig');
    fs.writeFileSync(config, '', { flag: 'wx', mode: 0o600 });
    const platform = Object.fromEntries(Object.entries(process.env)
        .filter(([name]) => /^(SystemRoot|WINDIR)$/i.test(name)));
    const env = { ...platform, HOME: scratch, XDG_CONFIG_HOME: scratch, TMPDIR: scratch,
        TEMP: scratch, TMP: scratch, LC_ALL: 'C', GIT_CONFIG_NOSYSTEM: '1',
        GIT_CONFIG_SYSTEM: config, GIT_CONFIG_GLOBAL: config, GIT_NO_REPLACE_OBJECTS: '1',
        GIT_ALLOW_PROTOCOL: 'https', GIT_TERMINAL_PROMPT: '0' };
    return (args, output = 'pipe') => {
        requireThat(fs.lstatSync(git).isFile() && sha256File(git) === digest, 'Git executable identity mismatch');
        const run = runGit(git, ['--no-replace-objects', '-c', 'protocol.allow=never',
            '-c', 'protocol.https.allow=always', '-c', 'http.followRedirects=false',
            '-c', `core.hooksPath=${path.join(scratch, 'no-hooks')}`, ...args], {
            env, cwd: scratch, stdio: ['ignore', output, 'pipe'], encoding: 'utf8',
            windowsHide: true, timeout: 10 * 60 * 1000,
        });
        if (run.error) throw run.error;
        requireThat(run.status === 0, `Git ${args[0] === '-C' ? args[2] : args[0]} failed: ${String(run.stderr).trim()}`);
        return run.stdout;
    };
}

function packDigest(file) {
    const stat = fs.statSync(file);
    requireThat(stat.isFile() && stat.size > 0 && stat.size <= MAX_PACK, 'expected bounded source pack');
    const hash = createHash('sha256');
    const fd = fs.openSync(file, 'r');
    try {
        const block = Buffer.alloc(1024 * 1024);
        let size = 0;
        for (let count; (count = fs.readSync(fd, block)) > 0;) {
            size += count;
            requireThat(size <= MAX_PACK, 'source pack exceeded size bound');
            hash.update(block.subarray(0, count));
        }
        requireThat(size === stat.size, 'source pack size changed');
        return hash.digest('hex');
    } finally {
        fs.closeSync(fd);
    }
}

function sourceIdentityOptions(options) {
    return { repository: REPOSITORY, repositoryId: REPOSITORY_ID, pr: options.pr,
        controlSha: options.controlSha, candidateSha: options.candidateSha,
        expectedHeadSha: options.expectedHeadSha, expectedPullId: options.expectedPullId };
}

function collect(options, { api, runGit = spawnSync }) {
    requireThat(typeof options.git === 'string' && path.isAbsolute(options.git)
        && DIGEST.test(options.gitSha256 || ''), 'expected pinned absolute Git executable');
    requireThat(options.output, 'expected fresh output path');
    const output = path.resolve(options.output);
    requireThat(!fs.lstatSync(output, { throwIfNoEntry: false }), 'source output already exists');
    const identityOptions = sourceIdentityOptions(options);
    const selected = snapshotIdentity(api, identityOptions, 'before fetching source');
    const snapshot = snapshotRecord(identityOptions, selected);
    const scratch = fs.mkdtempSync(path.join(path.dirname(output), '.release-source-'));
    try {
        const query = gitQuery(options.git, options.gitSha256, scratch, runGit);
        const repo = path.join(scratch, 'source.git');
        const payload = path.join(scratch, 'payload');
        fs.mkdirSync(payload, { mode: 0o700 });
        const inRepo = (args, destination) => query(['-C', repo, ...args], destination);
        query(['init', '-q', '--bare', '--template=', '--object-format=sha1', repo]);
        inRepo(['fetch', '--quiet', '--no-tags', '--no-recurse-submodules', '--no-write-fetch-head',
            '--depth=2', REMOTE, `refs/pull/${options.pr}/merge:refs/heads/candidate`]);
        requireThat(inRepo(['rev-parse', '--verify', 'refs/heads/candidate^{commit}']).trimEnd() === selected.candidate,
            'official merge ref moved before Git fetch completed');
        requireThat(inRepo(['rev-parse', '--verify', 'refs/heads/candidate^{tree}']).trimEnd() === selected.tree,
            'fetched candidate tree differs from the snapshot');
        const raw = inRepo(['cat-file', 'commit', selected.candidate]).split('\n\n', 1)[0].split('\n');
        const parents = raw.filter(line => line.startsWith('parent '));
        requireThat(parents.length === 2 && parents[0] === `parent ${selected.base}`
            && parents[1] === `parent ${selected.head}`, 'fetched candidate ordered parents differ from the snapshot');
        // A boundary may be a root commit and need no shallow marker from Git.
        // Write the two authenticated boundaries explicitly for the standalone pack.
        fs.writeFileSync(path.join(repo, 'shallow'), `${selected.base}\n${selected.head}\n`);
        inRepo(['fsck', '--strict', '--full', '--no-reflogs', '--no-dangling']);
        const pack = path.join(payload, 'source.pack');
        const fd = fs.openSync(pack, 'wx', 0o600);
        try {
            inRepo(['pack-objects', '--stdout', '--all'], fd);
        } finally {
            fs.closeSync(fd);
        }
        const packSha = packDigest(pack);
        requireThat(snapshotRecord(identityOptions, snapshotIdentity(api, identityOptions, 'before publishing source')) === snapshot,
            'official pull request snapshot changed during source packaging');
        fs.writeFileSync(path.join(payload, 'snapshot.sdn'), snapshot, { flag: 'wx', mode: 0o600 });
        const receipt = [
            'release_pr_source:', '  schema: simple-release-pr-source-v1', '  scope: git-data-only',
            '  execution: none', `  candidate_sha: "${selected.candidate}"`, `  tree_sha: "${selected.tree}"`,
            `  base_sha: "${selected.base}"`, `  head_sha: "${selected.head}"`,
            `  snapshot_sha256: "${createHash('sha256').update(snapshot).digest('hex')}"`,
            `  pack_sha256: "${packSha}"`, `  git_sha256: "${options.gitSha256}"`, '',
        ].join('\n');
        fs.writeFileSync(path.join(payload, 'source.sdn'), receipt, { flag: 'wx', mode: 0o600 });
        fs.mkdirSync(output, { mode: 0o700 });
        fs.renameSync(payload, path.join(output, 'ready'));
        return receipt;
    } finally {
        fs.rmSync(scratch, { recursive: true, force: true });
    }
}

async function collectSelectedSource(options, deps) {
    requireThat((options.candidateSha === undefined) !== (options.expectedHeadSha === undefined),
        'select exactly one of --candidate-sha or --expected-head-sha');
    if (options.expectedHeadSha === undefined) return collect(options, deps);
    const pinned = await selectFreshCandidate(deps.api, sourceIdentityOptions(options), deps.wait);
    return collect({ ...options, ...pinned }, deps);
}

async function main() {
    try {
        const { values } = parseArgs({ options: Object.fromEntries(['pr', 'control-workflow-sha', 'candidate-sha',
            'expected-head-sha', 'git', 'git-sha256', 'output'].map(name => [name, { type: 'string' }])) });
        requireThat(/^[1-9][0-9]*$(?![\s\S])/.test(values.pr || ''), 'expected exact pull request number');
        const api = (endpoint, paginated, _hostname, projection) => ghApi(endpoint, paginated, 'github.com', projection);
        process.stdout.write(await collectSelectedSource({ pr: Number(values.pr), controlSha: values['control-workflow-sha'],
            candidateSha: values['candidate-sha'], expectedHeadSha: values['expected-head-sha'],
            git: values.git, gitSha256: values['git-sha256'], output: values.output }, { api }));
    } catch (error) {
        console.error(`release-pr-source: ${error.message}`);
        process.exitCode = 2;
    }
}

if (require.main === module) main();

module.exports = { collect, collectSelectedSource };
