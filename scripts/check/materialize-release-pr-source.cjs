#!/usr/bin/env node
'use strict';

// Tokenless, bare Git intake only. The caller must authenticate the snapshot
// and both digests out of band. No fetch, checkout, or candidate execution.
const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { spawnSync } = require('node:child_process');
const { parseArgs } = require('node:util');
const { sha256File } = require('./git-input-verifier.cjs');

const SHA = /^[a-f0-9]{40}$(?![\s\S])/;
const DIGEST = /^[a-f0-9]{64}$(?![\s\S])/;
const SNAPSHOT = ['schema', 'scope', 'repository', 'repository_id', 'pull_request', 'pull_request_id', 'target_ref',
    'control_workflow_sha', 'base_sha', 'head_sha', 'candidate_sha', 'candidate_tree_sha'];

function need(condition, reason) {
    if (!condition) throw new Error(reason);
}

function verifyInput(source, target, expected, maximum) {
    need(DIGEST.test(expected || ''), 'expected an authenticated input digest');
    const before = fs.lstatSync(source);
    need(before.isFile() && before.size > 0 && before.size <= maximum, 'expected bounded regular input');
    const input = fs.openSync(source, fs.constants.O_RDONLY | (fs.constants.O_NOFOLLOW || 0) | (fs.constants.O_NONBLOCK || 0));
    try {
        const opened = fs.fstatSync(input);
        need(opened.isFile() && opened.dev === before.dev && opened.ino === before.ino, 'input changed before opening');
        const output = target === null ? null : fs.openSync(target, 'wx', 0o600);
        try {
            const hash = createHash('sha256');
            const block = Buffer.alloc(1024 * 1024);
            let size = 0;
            for (let count; (count = fs.readSync(input, block)) > 0;) {
                size += count;
                need(size <= maximum, 'input exceeded size bound');
                hash.update(block.subarray(0, count));
                for (let written = 0; output !== null && written < count;) {
                    const part = fs.writeSync(output, block, written, count - written);
                    need(part > 0, 'short evidence copy');
                    written += part;
                }
            }
            need(size === before.size && hash.digest('hex') === expected, 'input digest or size mismatch');
        } finally {
            if (output !== null) fs.closeSync(output);
        }
    } finally {
        fs.closeSync(input);
    }
}

function readSnapshot(file) {
    const rows = fs.readFileSync(file, 'utf8').split(/\r?\n/);
    need(rows.shift() === 'release_pr_candidate:' && rows.pop() === '' && rows.length === SNAPSHOT.length,
        'invalid trusted release snapshot shape');
    const out = Object.create(null);
    for (const field of SNAPSHOT) {
        const row = rows.shift();
        const prefix = `  ${field}: `;
        need(row.startsWith(prefix), `invalid snapshot field ${field}`);
        out[field] = row.slice(prefix.length);
    }
    need(out.scope === 'identity-only' && out.schema === 'simple-release-pr-candidate-v1'
        && out.target_ref === '"refs/heads/release/1.0.0"', 'expected direct release identity-only snapshot');
    need(/^"[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+"$/.test(out.repository)
        && ['repository_id', 'pull_request', 'pull_request_id'].every(field =>
            /^[1-9][0-9]*$/.test(out[field]) && Number.isSafeInteger(Number(out[field]))),
        'invalid snapshot repository or pull request identity');
    for (const field of ['control_workflow_sha', 'base_sha', 'head_sha', 'candidate_sha', 'candidate_tree_sha']) {
        const raw = out[field];
        need(raw.startsWith('"') && raw.endsWith('"') && SHA.test(raw.slice(1, -1)), `invalid snapshot ${field}`);
        out[field] = raw.slice(1, -1);
    }
    need(new Set([out.candidate_sha, out.base_sha, out.head_sha]).size === 3
        && out.candidate_sha !== out.control_workflow_sha, 'inconsistent snapshot identity');
    return out;
}

function gitEnvironment(home) {
    const env = Object.fromEntries(Object.entries(process.env).filter(([key]) => /^(SystemRoot|WINDIR)$/i.test(key)));
    const config = path.join(home, 'empty.gitconfig');
    fs.writeFileSync(config, '', { flag: 'wx', mode: 0o600 });
    return { ...env, HOME: home, XDG_CONFIG_HOME: home, TMPDIR: home, TEMP: home, TMP: home, LC_ALL: 'C',
        GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_SYSTEM: config, GIT_CONFIG_GLOBAL: config,
        GIT_NO_REPLACE_OBJECTS: '1', GIT_ALLOW_PROTOCOL: '', GIT_TERMINAL_PROMPT: '0' };
}

function standalonePackId(frame) {
    const packId = frame.subarray(5, 45).toString('latin1');
    need(frame.length === 46 && frame.subarray(0, 5).equals(Buffer.from('pack\t'))
        && frame[45] === 10 && SHA.test(packId), 'invalid standalone pack framing');
    return packId;
}

function materialize(options) {
    const { git, gitSha256, snapshot, snapshotSha256, pack, packSha256, boundaries } = options;
    need(typeof git === 'string' && path.isAbsolute(git) && DIGEST.test(gitSha256 || ''), 'expected pinned absolute Git executable');
    need(typeof options.output === 'string' && options.output, 'expected a candidate output path');
    const output = path.resolve(options.output);
    need(!fs.lstatSync(output, { throwIfNoEntry: false }), 'candidate output already exists');
    const temporary = fs.mkdtempSync(path.join(path.dirname(output), '.candidate-materialize-'));
    try {
        const payload = path.join(temporary, 'payload');
        fs.mkdirSync(payload, { mode: 0o700 });
        const snapshotFile = path.join(payload, 'snapshot.sdn');
        verifyInput(snapshot, snapshotFile, snapshotSha256, 64 * 1024);
        const identity = readSnapshot(snapshotFile);
        const candidate = identity.candidate_sha;
        need(Array.isArray(boundaries) && boundaries.length === 2
            && boundaries[0] === identity.base_sha && boundaries[1] === identity.head_sha,
        'shallow boundary must be exactly the ordered snapshot parents');
        const packFile = path.join(temporary, 'source.pack');
        verifyInput(pack, packFile, packSha256, 2 * 1024 * 1024 * 1024);

        const repo = path.join(payload, 'repo.git');
        const env = gitEnvironment(temporary);
        const query = (args, input = 'ignore', encoding = 'utf8') => {
            need(fs.lstatSync(git).isFile() && sha256File(git) === gitSha256, 'Git executable identity mismatch');
            const run = spawnSync(git, ['--no-replace-objects', '-c', 'protocol.allow=never',
                '-c', `core.hooksPath=${path.join(temporary, 'no-hooks')}`, ...args], {
                env, cwd: temporary, stdio: [input, 'pipe', 'pipe'], encoding, windowsHide: true,
                timeout: 5 * 60 * 1000,
            });
            if (run.error) throw run.error;
            need(run.status === 0, `Git ${args[0] === '-C' ? args[2] : args[0]} failed: ${String(run.stderr).trim()}`);
            return run.stdout;
        };
        const inRepo = (args, input, encoding) => query(['-C', repo, ...args], input, encoding);
        query(['init', '-q', '--bare', '--template=', '--object-format=sha1', repo]);
        fs.writeFileSync(path.join(repo, 'shallow'), boundaries.join('\n') + '\n', { flag: 'wx', mode: 0o600 });
        const fd = fs.openSync(packFile, 'r');
        let frame;
        try {
            // No --fix-thin: a source pack cannot borrow missing base objects.
            frame = inRepo(['index-pack', '--stdin', '--strict'], fd, null);
        } finally {
            fs.closeSync(fd);
        }
        // index-pack may forward buffered input after its success frame.
        // Compare installed bytes too, in case a trailer was not buffered.
        const packId = standalonePackId(frame);
        const packs = path.join(repo, 'objects/pack');
        const names = fs.readdirSync(packs).filter(name => name.endsWith('.pack'));
        need(names.length === 1 && names[0] === `pack-${packId}.pack`, 'expected exactly the indexed pack');
        const installed = path.join(packs, names[0]);
        const stored = fs.lstatSync(installed);
        need(stored.isFile() && stored.size === fs.statSync(packFile).size, 'installed pack size differs from the verified input');
        verifyInput(installed, null, packSha256, stored.size);
        for (const object of [candidate, ...boundaries]) {
            need(inRepo(['cat-file', '-t', object]).trimEnd() === 'commit', 'candidate and both boundary objects must be commits');
        }
        const raw = inRepo(['cat-file', 'commit', candidate]).split('\n\n', 1)[0].split('\n');
        const parents = raw.filter(line => line.startsWith('parent '));
        need(raw[0] === `tree ${identity.candidate_tree_sha}` && parents.length === 2
            && parents.every((line, i) => line === `parent ${boundaries[i]}`), 'packed candidate tree or ordered parents differ');
        inRepo(['update-ref', '--no-deref', 'HEAD', candidate]);
        inRepo(['fsck', '--strict', '--full', '--no-reflogs', '--no-dangling']);
        need(inRepo(['remote']).trimEnd() === '' && !fs.existsSync(path.join(repo, 'hooks'))
            && !fs.existsSync(path.join(repo, 'objects/info/alternates'))
            && !fs.existsSync(path.join(repo, 'objects/info/http-alternates'))
            && !fs.readdirSync(packs).some(name => name.endsWith('.promisor')),
            'bare intake contains unexpected transport or execution state');
        fs.writeFileSync(path.join(payload, 'workspace.sdn'), [
            'release_pr_workspace:', '  schema: simple-release-pr-workspace-v1', '  scope: git-data-only',
            '  execution: none', `  candidate_sha: "${candidate}"`, `  tree_sha: "${identity.candidate_tree_sha}"`,
            `  base_sha: "${boundaries[0]}"`, `  head_sha: "${boundaries[1]}"`,
            `  snapshot_sha256: "${snapshotSha256}"`, `  pack_sha256: "${packSha256}"`, `  git_sha256: "${gitSha256}"`, '',
        ].join('\n'), { flag: 'wx', mode: 0o600 });
        // Reserve an operator-owned unique output. Publish only a completed
        // payload under ready, with no replacement of the caller's directory.
        fs.mkdirSync(output, { mode: 0o700 });
        fs.renameSync(payload, path.join(output, 'ready'));
    } finally {
        fs.rmSync(temporary, { recursive: true, force: true });
    }
}

if (require.main === module) {
    try {
        const { values } = parseArgs({ options: {
            ...Object.fromEntries(['git', 'git-sha256', 'snapshot', 'snapshot-sha256', 'pack', 'pack-sha256', 'output']
                .map(name => [name, { type: 'string' }])),
            'parent-boundary': { type: 'string', multiple: true },
        } });
        materialize({ git: values.git, gitSha256: values['git-sha256'], output: values.output,
            snapshot: values.snapshot, snapshotSha256: values['snapshot-sha256'], pack: values.pack,
            packSha256: values['pack-sha256'], boundaries: values['parent-boundary'] });
        console.log('Verified bare Git candidate under OUTPUT/ready. No checkout or execution.');
    } catch (error) {
        console.error(`release-pr-workspace: ${error.message}`);
        process.exitCode = 2;
    }
}

module.exports = { materialize, standalonePackId };
