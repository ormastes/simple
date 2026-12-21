'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { deflateRawSync } = require('node:zlib');
const { WORKFLOW_PATH, JOB_NAME, MANIFEST, Refused, discover, sha256, unpack } =
    require('../fetch-whole-test-actions-handoff.cjs');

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

function archiveBytes(names, options = {}) {
    const locals = [];
    const central = [];
    let offset = 0;
    for (const name of names) {
        const nameBytes = Buffer.from(name);
        const method = options.descriptor ? 8 : 0;
        const flags = options.descriptor ? 8 : 0;
        const data = options.descriptor ? deflateRawSync(value) : value;
        const checksum = options.badCrc ? crc ^ 1 : crc;
        const local = Buffer.alloc(30);
        local.writeUInt32LE(0x04034b50, 0);
        local.writeUInt16LE(20, 4);
        local.writeUInt16LE(flags, 6);
        local.writeUInt16LE(method, 8);
        local.writeUInt16LE(nameBytes.length, 26);
        const fields = Buffer.alloc(12);
        fields.writeUInt32LE(checksum, 0);
        fields.writeUInt32LE(data.length, 4);
        fields.writeUInt32LE(value.length, 8);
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
        directory.writeUInt16LE(name === packageName && options.symlink ? 0xa180 : 0x8180, 40);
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
