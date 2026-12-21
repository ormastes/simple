#!/usr/bin/env node
'use strict';

const { createHash } = require('node:crypto');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const { Transform } = require('node:stream');
const { pipeline } = require('node:stream/promises');
const { parseArgs } = require('node:util');
const { createInflateRaw } = require('node:zlib');

const WORKFLOW_PATH = '.github/workflows/phase-ladder.yml';
const JOB_NAME = 'Retain private Linux x86_64 producer handoff';
const TRUSTED_REFS = ['main', 'release%2F1.0.0'];
const MANIFEST = 'phase-ladder-handoff.sdn';
const COMMIT = /^[a-f0-9]{40}$(?![\s\S])/;
const DIGEST = /^sha256:[a-f0-9]{64}$(?![\s\S])/;

class Refused extends Error {}

function requireThat(condition, message) {
    if (!condition) throw new Refused(message);
}

function gh(args, options = {}) {
    const result = spawnSync('gh', ['api', ...args], options);
    if (result.error) throw result.error;
    requireThat(result.status === 0, 'GitHub API request failed');
    return result.stdout;
}

function ghApi(endpoint, paginated = false, hostname, projection) {
    const args = paginated ? [endpoint, '--paginate', '--slurp'] : [endpoint];
    if (hostname) args.push('--hostname', hostname);
    if (projection) args.push('--jq', projection);
    return JSON.parse(gh(args));
}

function protectedWorkflowRevision(api, prefix, workflowSha) {
    for (const ref of TRUSTED_REFS) {
        const branch = api(prefix + '/branches/' + ref);
        if (branch.protected !== true) continue;
        const tip = branch.commit.sha;
        requireThat(COMMIT.test(tip), 'protected branch has no exact revision');
        // Filter large compare responses before they reach Node's stdout buffer.
        const comparison = api(prefix + '/compare/' + workflowSha + '...' + tip, false, undefined, '{status}');
        if (['identical', 'ahead'].includes(comparison.status)) return;
    }
    throw new Refused('producer workflow revision is outside the protected branches');
}

function positive(value) {
    return Number.isSafeInteger(value) && value > 0;
}

function discover(api, repository, runId, attempt, workflowSha) {
    requireThat(attempt === 1, 'private producer bundles require the first ladder attempt');
    const prefix = 'repos/' + repository;
    const info = api(prefix);
    requireThat(positive(info.id) && info.full_name.toLowerCase() === repository.toLowerCase(),
        'Actions repository identity mismatch');
    const workflow = api(prefix + '/actions/workflows/phase-ladder.yml');
    requireThat(positive(workflow.id) && workflow.path === WORKFLOW_PATH, 'unexpected producer workflow path');
    const runPath = prefix + '/actions/runs/' + runId;
    const attemptPath = runPath + '/attempts/' + attempt;
    const run = api(attemptPath);
    requireThat(run.id === runId && run.run_attempt === attempt && run.workflow_id === workflow.id
        && run.path === WORKFLOW_PATH && run.event === 'workflow_dispatch'
        && run.repository.id === info.id && run.head_repository.id === info.id
        && run.head_sha === workflowSha && run.status === 'completed'
        && ['success', 'failure'].includes(run.conclusion),
    'unexpected producer workflow run, revision, attempt or result');
    protectedWorkflowRevision(api, prefix, workflowSha);
    const jobs = api(attemptPath + '/jobs?per_page=100', true)
        .flatMap(page => page.jobs).filter(job => job.name === JOB_NAME);
    requireThat(jobs.length === 1 && jobs[0].status === 'completed' && jobs[0].conclusion === 'success'
        && jobs[0].run_id === runId && jobs[0].run_attempt === attempt && jobs[0].head_sha === workflowSha,
    'producer handoff job did not succeed on the selected attempt');
    requireThat(positive(run.run_number), 'malformed producer run number');
    const name = ['phase-ladder-handoff-linux-x86_64', runId, run.run_number, 'attempt', attempt].join('-');
    const artifacts = api(runPath + '/artifacts?per_page=100', true)
        .flatMap(page => page.artifacts).filter(artifact => artifact.name === name);
    requireThat(artifacts.length === 1, 'missing or duplicate producer handoff artifact');
    const id = artifacts[0].id;
    requireThat(positive(id), 'invalid artifact id');
    const artifactPath = prefix + '/actions/artifacts/' + id;
    const artifact = api(artifactPath);
    const owner = artifact.workflow_run;
    requireThat(artifact.id === id && artifact.name === name && artifact.expired === false
        && DIGEST.test(artifact.digest) && owner.id === runId && owner.repository_id === info.id
        && owner.head_repository_id === info.id && owner.head_sha === workflowSha,
    'producer artifact metadata does not bind the selected run');
    return [artifactPath, artifact.digest.slice(7), run.run_number];
}

function readAt(fd, offset, length) {
    const bytes = Buffer.alloc(length);
    let offsetInBuffer = 0;
    while (offsetInBuffer < length) {
        const count = fs.readSync(fd, bytes, offsetInBuffer, length - offsetInBuffer, offset + offsetInBuffer);
        requireThat(count > 0, 'truncated producer ZIP');
        offsetInBuffer += count;
    }
    return bytes;
}

// Actions uploads use single-disk ZIP32, with stored or raw-deflated members.
// Read the directory for file identity and types, never extract by archive path.
function zipMembers(fd, expected) {
    const nested = expected === null;
    const size = fs.fstatSync(fd).size;
    const tailSize = Math.min(size, 65535 + 22);
    const tail = readAt(fd, size - tailSize, tailSize);
    let eocd;
    for (let i = tail.length - 22; i >= 0; i--) {
        if (tail.readUInt32LE(i) === 0x06054b50 && i + 22 + tail.readUInt16LE(i + 20) === tail.length) {
            eocd = tail.subarray(i);
            break;
        }
    }
    const count = eocd ? eocd.readUInt16LE(10) : 0;
    requireThat(eocd && eocd.readUInt32LE(4) === 0 && eocd.readUInt16LE(8) === count
        && (nested ? count > 0 && count <= 4096 : count === expected.size),
    'producer archive contains missing, unknown or duplicate members');
    const directory = eocd.readUInt32LE(16);
    const end = directory + eocd.readUInt32LE(12);
    requireThat(end === size - eocd.length, 'invalid producer ZIP central directory');
    const members = [];
    const names = new Set(expected);
    let cursor = directory;
    for (let i = 0; i < count; i++) {
        requireThat(cursor + 46 <= end, 'invalid producer ZIP central directory');
        const central = readAt(fd, cursor, 46);
        const flags = central.readUInt16LE(8);
        const method = central.readUInt16LE(10);
        const crc = central.readUInt32LE(16);
        const compressed = central.readUInt32LE(20);
        const bytes = central.readUInt32LE(24);
        const length = central.readUInt16LE(28);
        const attrs = central.readUInt32LE(38);
        const mode = attrs >>> 16;
        const local = central.readUInt32LE(42);
        requireThat(central.readUInt32LE(0) === 0x02014b50 && central.readUInt16LE(34) === 0
            && (flags & ~0x080e) === 0 && (method === 0 || method === 8)
            && (nested || compressed > 0 && bytes > 0) && compressed !== 0xffffffff && bytes !== 0xffffffff
            && (method !== 0 || compressed === bytes), 'unsupported producer ZIP entry');
        requireThat(!(attrs & 0x10) && ((mode & 0xf000) === 0 || (mode & 0xf000) === 0x8000),
            'producer archive member is not a nonempty regular file');
        const nameOffset = cursor + 46;
        cursor = nameOffset + length + central.readUInt16LE(30) + central.readUInt16LE(32);
        requireThat(cursor <= end, 'invalid producer ZIP central directory');
        const nameBytes = readAt(fd, nameOffset, length);
        const name = nameBytes.toString('utf8');
        if (nested) {
            const canonical = name.toLowerCase();
            requireThat(Buffer.from(name).equals(nameBytes) && !names.has(canonical)
                && name.split('/').every(part => /^[A-Za-z0-9_.-]+$(?![\s\S])/.test(part) && !part.endsWith('.')),
            'selected archive contains an unsafe or duplicate member path');
            names.add(canonical);
        } else {
            requireThat(/^[A-Za-z0-9_.-]+$/.test(name) && name !== '.' && name !== '..'
                && Buffer.from(name).equals(nameBytes) && names.delete(name),
            'producer archive contains missing, unknown or duplicate members');
        }
        requireThat(local + 30 + length <= directory, 'invalid producer ZIP local header');
        const header = readAt(fd, local, 30);
        const start = local + 30 + length + header.readUInt16LE(28);
        const finish = start + compressed;
        requireThat(header.readUInt32LE(0) === 0x04034b50 && header.readUInt16LE(6) === flags
            && header.readUInt16LE(8) === method && header.readUInt16LE(26) === length && finish <= directory
            && readAt(fd, local + 30, length).equals(nameBytes),
        'invalid producer ZIP local header');
        if (flags & 8) {
            const descriptor = readAt(fd, finish, Math.min(16, directory - finish));
            const matches = offset => descriptor.length >= offset + 12 && descriptor.readUInt32LE(offset) === crc
                && descriptor.readUInt32LE(offset + 4) === compressed && descriptor.readUInt32LE(offset + 8) === bytes;
            const signature = descriptor.length >= 4 && descriptor.readUInt32LE(0) === 0x08074b50;
            const offset = signature && matches(4) ? 4 : 0;
            requireThat(matches(offset), 'invalid producer ZIP data descriptor');
            members.push({ name, method, crc, bytes, local, start, finish, end: finish + offset + 12 });
        } else {
            requireThat(header.readUInt32LE(14) === crc && header.readUInt32LE(18) === compressed
                && header.readUInt32LE(22) === bytes, 'invalid producer ZIP local sizes or CRC');
            members.push({ name, method, crc, bytes, local, start, finish, end: finish });
        }
    }
    requireThat(cursor === end, 'invalid producer ZIP central directory');
    members.sort((left, right) => left.local - right.local);
    let priorEnd = 0;
    for (const member of members) {
        requireThat(member.local >= priorEnd, 'overlapping producer ZIP entries');
        priorEnd = member.end;
    }
    return members;
}

const crcTable = Uint32Array.from({ length: 256 }, (_, value) => {
    for (let i = 0; i < 8; i++) value = (value >>> 1) ^ ((value & 1) ? 0xedb88320 : 0);
    return value;
});

function memberCheck(member) {
    let crc = 0xffffffff;
    let bytes = 0;
    return new Transform({
        transform(chunk, encoding, callback) {
            bytes += chunk.length;
            if (bytes > member.bytes) return callback(new Refused('producer ZIP member size mismatch'));
            for (const value of chunk) crc = (crc >>> 8) ^ crcTable[(crc ^ value) & 0xff];
            callback(null, chunk);
        },
        flush(callback) {
            if (bytes !== member.bytes || (~crc >>> 0) !== member.crc) {
                return callback(new Refused('producer ZIP member size or CRC mismatch'));
            }
            callback();
        },
    });
}

async function sha256(archive) {
    const digest = createHash('sha256');
    for await (const chunk of fs.createReadStream(archive)) digest.update(chunk);
    return digest.digest('hex');
}

async function verifiedMembers(archive, digest, expected) {
    requireThat(await sha256(archive) === digest, 'Actions artifact SHA-256 mismatch');
    const fd = fs.openSync(archive, 'r');
    try {
        return zipMembers(fd, expected);
    } finally {
        fs.closeSync(fd);
    }
}

async function extractMember(archive, member, file) {
    const input = fs.createReadStream(archive, { start: member.start, end: member.finish - 1 });
    const output = fs.createWriteStream(file, { flags: 'wx', mode: 0o600 });
    const streams = member.method === 8 ? [input, createInflateRaw()] : [input];
    await pipeline([...streams, memberCheck(member), output]);
}

async function unpack(archive, digest, expected, destination, limits) {
    requireThat(expected instanceof Set, 'producer archive requires an exact flat member set');
    const members = await verifiedMembers(archive, digest, expected);
    if (limits !== undefined) {
        requireThat(limits instanceof Map && members.every(member => positive(limits.get(member.name))
            && member.bytes > 0 && member.bytes <= limits.get(member.name)),
        'ZIP member exceeds its declared bound');
    }
    for (const member of members) {
        await extractMember(archive, member, path.join(destination, member.name));
    }
}

// Only the explicitly selected data files reach disk. The producer entry
// point does not use this nested policy or accept anything outside its list.
async function unpackSelected(archive, digest, select, maxBytes, destination) {
    const entries = new Map((await verifiedMembers(archive, digest, null)).map(member => [member.name, member]));
    const selected = select([...entries.keys()]);
    for (const [source, name] of selected) {
        const member = entries.get(source);
        requireThat(member && member.bytes > 0 && member.bytes <= maxBytes && member.start < member.finish
            && /^[A-Za-z0-9_.-]+$(?![\s\S])/.test(name) && !name.endsWith('.'), 'missing or invalid selected archive member');
    }
    for (const [source, name] of selected) {
        await extractMember(archive, entries.get(source), path.join(destination, name));
    }
    return selected;
}

async function main() {
    const { values } = parseArgs({ options: Object.fromEntries(
        ['repository', 'run', 'attempt', 'workflow-sha', 'output'].map(name => [name, { type: 'string' }])) });
    const { repository, run, attempt, output } = values;
    const workflowSha = values['workflow-sha'];
    requireThat(/^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$(?![\s\S])/.test(repository), 'expected a repository in owner/name form');
    requireThat(COMMIT.test(workflowSha), 'expected an exact workflow revision');
    requireThat([run, attempt].every(value => /^[1-9][0-9]*$(?![\s\S])/.test(value) && positive(Number(value))),
        'expected a positive integer');
    requireThat(output && !fs.lstatSync(output, { throwIfNoEntry: false }), 'producer output path already exists');
    const [artifactPath, digest, runNumber] = discover(ghApi, repository, Number(run), Number(attempt), workflowSha);
    const name = 'simple-bootstrap-0.0.0-actions.' + run + '.' + attempt + '-linux-x86_64.spk';
    const temporary = fs.mkdtempSync(path.join(path.dirname(output), '.actions-producer-'));
    try {
        const archive = path.join(temporary, 'producer.zip');
        const payload = path.join(temporary, 'payload');
        fs.mkdirSync(payload);
        const fd = fs.openSync(archive, 'wx', 0o600);
        try {
            gh([artifactPath + '/zip'], { stdio: ['ignore', fd, 'inherit'] });
        } finally {
            fs.closeSync(fd);
        }
        await unpack(archive, digest, new Set([MANIFEST, name, name + '.sha256']), payload);
        requireThat(!fs.lstatSync(output, { throwIfNoEntry: false }), 'producer output path already exists');
        fs.renameSync(payload, output);
    } finally {
        fs.rmSync(temporary, { recursive: true, force: true });
    }
    console.log('run_number=' + runNumber);
    console.log('artifact_sha256=' + digest);
}

if (require.main === module) {
    main().catch(error => {
        console.error('Actions producer handoff refused: ' + error.message);
        process.exitCode = 2;
    });
}

module.exports = {
    WORKFLOW_PATH, JOB_NAME, MANIFEST, Refused, discover, sha256, unpack, unpackSelected,
    gh, ghApi, protectedWorkflowRevision,
};
