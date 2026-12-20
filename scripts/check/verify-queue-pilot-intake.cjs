#!/usr/bin/env node
'use strict';

// Data-only verifier for the S1/S2 interpreter pilot. --intake is a trusted,
// out-of-band handoff from a caller that already authenticated the protected
// workflow, successful job, exact attempt and Actions archive. The caller
// selects six flat files from that archive and records their byte digests.
// Keep the names of the two top-level SDN files, map queue/gate.log to gate.log,
// and flatten only the original triple from the unique queue/trace-queue.*
// attempt. Never select copies under queue/replays. This contract describes
// the Linux-hosted Whole Test Lanes artifact, including its absolute POSIX
// evidence_ref, even when the offline verifier itself runs on Windows.
// Never take --intake from candidate artifacts. This tool does not authorize
// those inputs, contact GitHub, or grant acceptance for a typed/native case.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { execFileSync } = require('node:child_process');
const { parseArgs, TextDecoder } = require('node:util');

const SHA = /^[0-9a-f]{40}$(?![\s\S])/;
const DIGEST = /^[0-9a-f]{64}$(?![\s\S])/;
const FILES = {
    'resolution-receipt.sdn': 'resolution_sha256',
    'sspec.sdn': 'sspec_sha256',
    'gate.log': 'gate_sha256',
    result: 'result_sha256',
    'result.expectations': 'expectations_sha256',
    'result.trace-events.sdnstream': 'events_sha256',
};

function requireThat(condition, message) {
    if (!condition) throw new Error(message);
}

function inputBytes(file) {
    const before = fs.lstatSync(file);
    requireThat(before.isFile(), `not a regular file: ${file}`);
    const fd = fs.openSync(file, fs.constants.O_RDONLY | (fs.constants.O_NOFOLLOW || 0));
    try {
        const opened = fs.fstatSync(fd);
        requireThat(opened.isFile() && opened.dev === before.dev && opened.ino === before.ino
            && opened.size > 0 && opened.size <= 1024 * 1024, `invalid evidence file: ${file}`);
        const bytes = Buffer.alloc(opened.size + 1);
        requireThat(fs.readSync(fd, bytes, 0, bytes.length, 0) === opened.size, `file changed: ${file}`);
        return bytes.subarray(0, opened.size);
    } finally {
        fs.closeSync(fd);
    }
}

function lines(bytes) {
    return new TextDecoder('utf-8', { fatal: true }).decode(bytes).split(/\r?\n/);
}

function scalarRecord(bytes, title) {
    const rows = lines(bytes).filter(row => row !== '' && !row.startsWith('#'));
    requireThat(rows.shift() === `${title}:`, `expected ${title} record`);
    const values = Object.create(null);
    for (const row of rows) {
        const match = /^  ([a-z][a-z_0-9]*): (.+)$/.exec(row);
        requireThat(match && !Object.hasOwn(values, match[1]), `invalid or duplicate field in ${title}`);
        values[match[1]] = match[2];
    }
    return values;
}

function matches(record, expected, label) {
    for (const [name, value] of Object.entries(expected)) {
        requireThat(record[name] === value, `${label} field ${name} mismatch`);
    }
}

function quoted(record, key) {
    const raw = record[key];
    requireThat(typeof raw === 'string' && /^"[^"\x00-\x1f]*"$/.test(raw), `invalid ${key}`);
    return raw.slice(1, -1);
}

function decimal(record, key, minimum = 1) {
    const raw = record[key];
    const value = Number(raw);
    requireThat(typeof raw === 'string' && /^(0|[1-9][0-9]*)$/.test(raw)
        && Number.isSafeInteger(value) && value >= minimum, `invalid ${key}`);
    return value;
}

function gitEnvironment() {
    const env = Object.fromEntries(Object.entries(process.env)
        .filter(([key]) => !/^(?:GIT_|GH_TOKEN$|GITHUB_TOKEN$)/i.test(key)));
    env.GIT_NO_REPLACE_OBJECTS = '1';
    return env;
}

function verify({ repo, 'candidate-sha': candidate, intake, 'evidence-dir': directory }) {
    requireThat(repo && intake && directory && SHA.test(candidate || ''),
        'expected --repo, --candidate-sha, --intake and --evidence-dir');
    const id = scalarRecord(inputBytes(intake), 'trusted_queue_pilot_intake');
    const run = decimal(id, 'run_id');
    const runAttempt = decimal(id, 'run_attempt');
    const artifact = decimal(id, 'artifact_id');
    requireThat(/^[\w.-]+\/[\w.-]+$/.test(quoted(id, 'repository')),
        'invalid trusted repository identity');
    requireThat(SHA.test(quoted(id, 'workflow_sha')) && DIGEST.test(quoted(id, 'archive_sha256')),
        'invalid trusted workflow or archive identity');
    matches(id, {
        schema: 'simple-queue-pilot-trusted-intake-v1', scope: 'pilot-sspec',
        job_conclusion: 'success', source_commit: `"${candidate}"`,
        artifact_name: `"whole-test-lane-sspec-${run}"`,
    }, 'trusted intake');
    const checkout = path.resolve(repo);
    const gitOptions = { env: gitEnvironment(), encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] };
    requireThat(execFileSync('git', ['-C', checkout, 'cat-file', '-t', candidate], gitOptions).trimEnd() === 'commit',
        'candidate Git object must be a commit');

    const inputs = new Map();
    for (const [name, field] of Object.entries(FILES)) {
        const bytes = inputBytes(path.join(directory, name));
        const digest = quoted(id, field);
        requireThat(createHash('sha256').update(bytes).digest('hex') === digest, `${name} digest mismatch`);
        inputs.set(name, bytes);
    }

    const resolution = scalarRecord(inputs.get('resolution-receipt.sdn'), 'whole_test_cli_resolution');
    const cli = quoted(resolution, 'cli_digest');
    const producer = quoted(resolution, 'producer_digest');
    const producerSource = quoted(resolution, 'producer_source_commit');
    requireThat(DIGEST.test(cli) && DIGEST.test(producer) && SHA.test(producerSource)
        && DIGEST.test(quoted(resolution, 'runtime_digest')), 'invalid resolved compiler authority identity');
    requireThat(['3', '4'].includes(resolution.producer_phase), 'expected Phase 3 or Phase 4 producer');
    matches(resolution, {
        schema: 'simple-whole-test-cli-resolution-v1', status: 'resolved',
        host_triple: '"x86_64-unknown-linux-gnu"',
        source_commit: `"${candidate}"`, compiler_source_commit: `"${candidate}"`,
    }, 'CLI resolution');
    if (resolution.producer_phase === '4' && producerSource === candidate) {
        requireThat(producer === cli, 'same-candidate Phase 4 producer and CLI digests must match');
    }

    const spec = scalarRecord(inputs.get('sspec.sdn'), 'whole_test_lane');
    matches(spec, {
        schema: 'simple-whole-test-lane-v1', lane: 'sspec', mode: 'interpreter',
        selected_provider: 'interpreter', status: 'pass', exit_code: '0', dry_run: 'false',
        source_commit: `"${candidate}"`, compiler_source_commit: `"${candidate}"`,
        cli_digest: `"${cli}"`, producer_digest: `"${producer}"`,
        producer_source_commit: `"${producerSource}"`, producer_phase: resolution.producer_phase,
        failed: '0',
    }, 'SSpec');
    const executed = decimal(spec, 'executed', 0);
    requireThat(executed === decimal(spec, 'passed', 0) && decimal(spec, 'expected') ===
        executed + decimal(spec, 'skipped', 0) + decimal(spec, 'pending', 0), 'inconsistent SSpec tally');

    const managed = lines(inputs.get('gate.log')).filter(row => /^TRACE_QUEUE(?: |$)/.test(row));
    requireThat(managed.length === 1 && !lines(inputs.get('gate.log')).some(row => row.startsWith('TRACE_QUEUE_REPLAY ')),
        'expected one managed queue attempt');
    const prefix = `TRACE_QUEUE source_sha=${candidate} executed_count=2 scenarios=S1,S2 result=pass worker_sha256=${cli} attempt_id=queue_ctrl_pilot:${candidate}:`;
    requireThat(managed[0].startsWith(prefix), 'managed queue attempt identity mismatch');
    const match = /^(trace-queue\.[A-Za-z0-9]+) evidence_ref=(\/[^\r\n]+)\/\1\/result\.trace-events\.sdnstream$/.exec(managed[0].slice(prefix.length));
    const laneRoot = '/build/whole-test-lanes/sspec/queue';
    requireThat(match && match[2].endsWith(laneRoot) && !/\/queue\/replays(?:\/|$)/.test(match[2])
        && !match[2].slice(1).split('/').some(part => part === '' || part === '.' || part === '..'),
        'invalid managed queue evidence reference');
    const attempt = `queue_ctrl_pilot:${candidate}:${match[1]}`;
    const events = lines(inputs.get('result.trace-events.sdnstream'));
    requireThat(events.pop() === '' && events.length === 4 && events.every(row => {
        const fields = row.split(', ');
        return fields[1] === `attempt_id: "${attempt}"` && fields[3] === `binary_digest: ${cli}`;
    }), 'queue events do not bind the managed attempt and compiler');

    // Reuse the protected production parser on copied, verified data. The
    // candidate repository is consulted as Git objects and never executed.
    const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'queue-pilot-intake-'));
    try {
        for (const name of ['result', 'result.expectations', 'result.trace-events.sdnstream']) {
            fs.writeFileSync(path.join(temporary, name), inputs.get(name), { mode: 0o600 });
        }
        const output = execFileSync('sh', [path.join(__dirname, 'trace-queue-result.shs'), checkout,
            candidate, '--queue-result', path.join(temporary, 'result')], gitOptions);
        requireThat(output.trimEnd() === `TRACE_QUEUE_REPLAY source_sha=${candidate} scenarios=S1,S2 diagnostic_only=true`,
            'unexpected production reader result');
    } finally {
        fs.rmSync(temporary, { recursive: true, force: true });
    }
    return `QUEUE_PILOT_INTAKE source_sha=${candidate} run_id=${run} run_attempt=${runAttempt}`
        + ` artifact_id=${artifact} attempt_id=${attempt} transport=caller-verified`;
}

if (require.main === module) {
    try {
        const { values } = parseArgs({ options: Object.fromEntries(
            ['repo', 'candidate-sha', 'intake', 'evidence-dir'].map(name => [name, { type: 'string' }])) });
        console.log(verify(values));
    } catch (error) {
        console.error(`queue-pilot-intake: ${error.stderr?.trim() || error.message}`);
        process.exitCode = 2;
    }
}

module.exports = { verify };
