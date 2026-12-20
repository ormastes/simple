'use strict';

const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

function sha256File(filename) {
    return createHash('sha256').update(fs.readFileSync(filename)).digest('hex');
}

function gitEnvironment() {
    return Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^GIT_/i.test(name)));
}

function resolveExecutable(name) {
    const dirs = path.isAbsolute(name) ? [''] : (process.env.PATH ?? '').split(path.delimiter);
    const suffix = process.platform === 'win32' && !path.extname(name) ? '.exe' : '';
    for (const dir of dirs) {
        const candidate = path.isAbsolute(name) ? name + suffix : path.join(dir, name + suffix);
        if (!path.isAbsolute(candidate)) continue;
        try {
            const resolved = fs.realpathSync(candidate);
            if (!fs.statSync(resolved).isFile()) continue;
            fs.accessSync(resolved, fs.constants.X_OK);
            return resolved;
        } catch (error) {
            if (!['ENOENT', 'ENOTDIR', 'EACCES'].includes(error.code)) throw error;
        }
    }
    throw new Error(`executable is unavailable: ${name}`);
}

function verifyGitInputs({ checkout, revision, stage = checkout, inventory, git, gitSha256,
    prefix = '', requireHead = false }) {
    if (!/^[0-9a-f]{40}$/.test(revision) || !Array.isArray(inventory) || inventory.length === 0) {
        throw new Error('expected an exact Git source commit and nonempty inventory');
    }
    if (!path.isAbsolute(git) || !/^[0-9a-f]{64}$/.test(gitSha256)) {
        throw new Error('expected a pinned absolute Git executable');
    }
    if (prefix && !prefix.endsWith('/')) throw new Error('inventory prefix must end with /');
    checkout = fs.realpathSync(checkout);
    stage = fs.realpathSync(stage);
    const env = gitEnvironment();
    const query = (args, input) => {
        if (!fs.lstatSync(git).isFile() || sha256File(git) !== gitSha256) {
            throw new Error('Git executable changed');
        }
        const result = spawnSync(git, ['--no-replace-objects', '--literal-pathspecs', '-C', checkout, ...args], {
            env, input, maxBuffer: 64 * 1024 * 1024, windowsHide: true,
        });
        if (result.error) throw result.error;
        if (result.status !== 0) {
            throw new Error(`Git ${args[0]} failed: ${result.stderr.toString('utf8').trim()}`);
        }
        return result.stdout;
    };
    const top = query(['rev-parse', '--show-toplevel']).toString('utf8').replace(/[\r\n]+$/, '');
    if (fs.realpathSync(top) !== checkout) throw new Error('source root is not a Git checkout root');
    if (query(['rev-parse', '--verify', `${revision}^{commit}`]).toString('ascii').trim() !== revision) {
        throw new Error('source commitment does not resolve');
    }
    if (requireHead && query(['rev-parse', '--verify', 'HEAD']).toString('ascii').trim() !== revision) {
        throw new Error('checkout differs from source commit');
    }

    const wanted = new Map();
    for (const name of inventory) {
        if (typeof name !== 'string' || !name.startsWith(prefix) || /[\\\x00-\x1f\x7f]/.test(name) ||
            /^[A-Za-z]:/.test(name) ||
            name.split('/').some(part => !part || part === '.' || part === '..')) {
            throw new Error(`invalid inventory path: ${name}`);
        }
        const relative = name.slice(prefix.length);
        if (wanted.has(relative)) throw new Error(`duplicate inventory path: ${name}`);
        wanted.set(relative, name);
    }
    const entries = [];
    const rows = query(['ls-tree', '-rz', '--full-tree', revision, '--', ...wanted.keys()]);
    for (const row of rows.toString('utf8').split('\0')) {
        if (!row) continue;
        const split = row.indexOf('\t');
        const relative = row.slice(split + 1);
        const name = wanted.get(relative);
        if (!name) continue;
        const entry = /^(100644|100755) blob ([0-9a-f]{40})$/.exec(row.slice(0, split));
        const staged = path.join(stage, ...name.split('/'));
        if (!entry || !fs.lstatSync(staged).isFile() || fs.realpathSync(staged) !== staged) {
            throw new Error(`expected regular Git input: ${name}`);
        }
        entries.push({ name, staged, oid: entry[2] });
        wanted.delete(relative);
    }
    if (wanted.size) {
        throw new Error(`inventory has no tracked source at ${revision}: ${wanted.values().next().value}`);
    }

    // Read the selected raw blobs in one process. The length in each header
    // frames binary data, including embedded newlines and NULs.
    const blobs = query(['cat-file', '--batch'], entries.map(entry => entry.oid).join('\n') + '\n');
    let offset = 0;
    for (const { name, staged, oid } of entries) {
        const newline = blobs.indexOf(0x0a, offset);
        if (newline === -1) throw new Error(`incomplete Git blob response: ${name}`);
        const header = /^([0-9a-f]{40}) blob ([0-9]+)$/.exec(blobs.toString('ascii', offset, newline));
        if (!header || header[1] !== oid) throw new Error(`invalid Git blob response: ${name}`);
        const start = newline + 1;
        const end = start + Number(header[2]);
        if (!Number.isSafeInteger(end) || blobs[end] !== 0x0a) {
            throw new Error(`invalid Git blob size: ${name}`);
        }
        if (!fs.readFileSync(staged).equals(blobs.subarray(start, end))) {
            throw new Error(`staged source differs from ${revision}: ${name}`);
        }
        offset = end + 1;
    }
    if (offset !== blobs.length) throw new Error('unexpected bytes after the Git blob inventory');
}

module.exports = { gitEnvironment, resolveExecutable, sha256File, verifyGitInputs };
