'use strict';

// Manager-side opt-in only. The Linux worker owns kernel admission and settlement.
const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');

const POLICY = 'linux-delegated-capacity.sdn';
const FLAG = '--linux-delegated-cgroup';

function delegatedCapacity(roots) {
    if (process.platform !== 'linux') throw new Error(FLAG + ' requires Linux');
    if (!Array.isArray(roots) || roots.length !== 1) throw new Error('expected exactly one ' + FLAG);
    const [root] = roots;
    // Match builder_linux_delegated_root_valid_v2 before resolving any aliases.
    if (typeof root !== 'string' || !root.startsWith('/') || root === '/sys/fs/cgroup'
        || Buffer.byteLength(root) >= 4096 || /[\\\x00-\x1f\x7f]/.test(root)
        || root.slice(1).split('/').some(part => !part || part === '.' || part === '..')) {
        throw new Error('invalid delegated cgroup root');
    }
    if (!fs.lstatSync(root).isDirectory() || fs.realpathSync(root) !== root) {
        throw new Error('delegated cgroup must be a canonical directory');
    }
    return {
        options: [FLAG, root],
        // Read the manager's policy only after a successful run and independent verify.
        // The canonical inventory writer serializes the same bytes the manager hashes.
        receipt(state, manifestDigest, publication) {
            const file = path.join(state, POLICY);
            const expected = Buffer.from(['SIMPLE-LINUX-DELEGATED-RUN-2', manifestDigest,
                root.replaceAll('%', '%25'), ''].join('\n'));
            if (!fs.lstatSync(file).isFile() || fs.realpathSync(file) !== file) {
                throw new Error('expected a regular delegated capacity policy');
            }
            const fd = fs.openSync(file, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW | fs.constants.O_NONBLOCK);
            const bytes = Buffer.alloc(expected.length + 1);
            try {
                if (!fs.fstatSync(fd).isFile() || fs.readSync(fd, bytes) !== expected.length
                    || !bytes.subarray(0, expected.length).equals(expected)) {
                    throw new Error('delegated capacity policy differs from the manifest or root');
                }
            } finally {
                fs.closeSync(fd);
            }
            const policy = bytes.subarray(0, expected.length);
            const digest = createHash('sha256').update(policy).digest('hex');
            if (publication) {
                const copy = path.join(publication, POLICY);
                fs.writeFileSync(copy, policy, { flag: 'wx', mode: 0o600 });
                if (!fs.readFileSync(copy).equals(policy)) throw new Error('delegated policy projection changed');
            }
            return { linux_delegated_capacity_sha256: digest };
        },
    };
}

module.exports = { delegatedCapacity };
