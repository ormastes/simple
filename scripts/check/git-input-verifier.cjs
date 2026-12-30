'use strict';

const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

function sha256File(filename) {
    return createHash('sha256').update(fs.readFileSync(filename)).digest('hex');
}

function gitBlobIdentity(filename, block) {
    const fd = fs.openSync(filename, 'r');
    try {
        const stat = fs.fstatSync(fd);
        if (!stat.isFile()) throw new Error(`expected regular Git input: ${filename}`);
        const hash = createHash('sha1').update(`blob ${stat.size}\0`);
        let read = 0;
        while (read < stat.size) {
            const count = fs.readSync(fd, block, 0, Math.min(block.length, stat.size - read), null);
            if (!count) throw new Error(`short read of staged Git input: ${filename}`);
            hash.update(block.subarray(0, count));
            read += count;
        }
        if (fs.readSync(fd, block, 0, 1, null)) throw new Error(`staged Git input grew: ${filename}`);
        return hash.digest('hex');
    } finally {
        fs.closeSync(fd);
    }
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
    prefix = '', requireHead = false, requiredPath }) {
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
    const query = (args) => {
        if (!fs.lstatSync(git).isFile() || sha256File(git) !== gitSha256) {
            throw new Error('Git executable changed');
        }
        const result = spawnSync(git, ['--no-replace-objects', '--literal-pathspecs', '-C', checkout, ...args], {
            env, maxBuffer: 64 * 1024 * 1024, windowsHide: true,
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
    // Large closures cannot fit on a Windows command line. Enumerate the
    // tree once and stream only the selected staged files into Git's raw
    // blob identity calculation, without applying working-tree filters.
    const args = ['ls-tree', '-rz', '--full-tree', revision];
    const pathBudget = [...wanted.keys()].reduce((size, name) => size + Buffer.byteLength(name) + 3, 0);
    if (!requiredPath && pathBudget <= 8000) args.push('--', ...wanted.keys());
    const rows = query(args);
    const block = Buffer.allocUnsafe(1024 * 1024);
    for (const row of rows.toString('utf8').split('\0')) {
        if (!row) continue;
        const split = row.indexOf('\t');
        const relative = row.slice(split + 1);
        const name = wanted.get(relative);
        if (!name) {
            if (requiredPath?.(relative)) throw new Error(`required Git input missing from staged inventory: ${relative}`);
            continue;
        }
        const entry = /^(100644|100755) blob ([0-9a-f]{40})$/.exec(row.slice(0, split));
        const staged = path.join(stage, ...name.split('/'));
        if (!entry || !fs.lstatSync(staged).isFile() || fs.realpathSync(staged) !== staged) {
            throw new Error(`expected regular Git input: ${name}`);
        }
        if (gitBlobIdentity(staged, block) !== entry[2]) {
            throw new Error(`staged source differs from ${revision}: ${name}`);
        }
        wanted.delete(relative);
    }
    if (wanted.size) {
        throw new Error(`inventory has no tracked source at ${revision}: ${wanted.values().next().value}`);
    }
}

module.exports = { gitEnvironment, resolveExecutable, sha256File, verifyGitInputs };
