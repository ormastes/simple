'use strict';

// Build and check native SPipe leaves with a one-task Linux BuildRunner job.
const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { once } = require('node:events');
const { createInterface } = require('node:readline');
const { spawn, spawnSync } = require('node:child_process');
const { parseArgs } = require('node:util');
const { constants: { signals } } = require('node:os');
const { resolveExecutable, verifyGitInputs } = require('./git-input-verifier.cjs');

const SCRIPT = 'scripts/check/check-spipe-managed-host.cjs';
const VERIFIER = 'scripts/check/git-input-verifier.cjs';
const COMPILER = 'tools/simple';
const LEDGER_GATE = 'scripts/check/check-spipe-artifact-ledger.shs';
const SUBMODULE_ROOT = 'src/spipe-module/';
const SUBMODULE_COMMIT = 'e3f82e2c748fd87f07c7acdee194d5e66d500697';
const DISPATCH_ENTRY = SUBMODULE_ROOT + 'src/spipe_cli/main.spl';
const DISPATCH_GATE = SUBMODULE_ROOT + 'test/integration/native_artifact_dispatch_test.js';
// Ordered top-level test names in DISPATCH_GATE at SUBMODULE_COMMIT.
const DISPATCH_CASES = Object.freeze([
    'native artifact dispatch preserves argv, cwd, streams and status for one hop',
    'native artifact dispatch requires an explicit absolute host',
    'native artifact dispatch checks the operation before the host',
]);
const SUBMODULE_FILES = Object.freeze([
    DISPATCH_ENTRY, SUBMODULE_ROOT + 'src/spipe_cli/core.spl',
    SUBMODULE_ROOT + 'package.json', DISPATCH_GATE,
]);
const BUILD_LAYOUT = {
    'host-ledger': ['src/app/spipe/main.spl', 'src/app', 'spipe'],
    'submodule-dispatcher': [DISPATCH_ENTRY, SUBMODULE_ROOT + 'src', 'spipe-dispatcher'],
};
const LEDGER_MARKERS = {
    settlement: 'PASS SPipe cross-process settlement, retry, contention and malformed ledger',
    concurrence: 'PASS SPipe cross-process settlement, same-key concurrence, path precondition and restart',
};
const NODE_ENV_KEYS = ['NODE_OPTIONS', 'NODE_PATH', 'NODE_V8_COVERAGE'];

function requireCondition(condition, explanation) {
    if (!condition) throw new Error(explanation);
}

function lines(data) {
    return data.toString().replace(/(?:\r\n|\r|\n)$/, '').split(/\r\n|\r|\n/);
}

function sha(filename) {
    const fd = fs.openSync(filename, 'r');
    try {
        const hash = createHash('sha256');
        const buffer = Buffer.allocUnsafe(1024 * 1024);
        let size;
        while ((size = fs.readSync(fd, buffer, 0, buffer.length, null)) > 0) {
            hash.update(buffer.subarray(0, size));
        }
        return hash.digest('hex');
    } finally {
        fs.closeSync(fd);
    }
}

function regular(filename) {
    requireCondition(fs.lstatSync(filename, { throwIfNoEntry: false })?.isFile(),
        'expected regular file: ' + filename);
    return fs.realpathSync(filename);
}

function pinned(filename, expected) {
    const original = regular(filename);
    requireCondition(sha(original) === expected, 'supplied digest does not match: ' + filename);
    return original;
}

function command(program, args, { capture = false, ...options } = {}) {
    const result = spawnSync(program, args, { stdio: capture ? ['ignore', 'pipe', 'inherit'] : 'inherit',
        maxBuffer: 64 * 1024 * 1024, ...options });
    if (result.error) throw result.error;
    requireCondition(result.status === 0, program + ' failed: ' + (result.signal ?? result.status));
    return result.stdout;
}

function verifyTls(readelf, readelfSha, binary, launch = command) {
    const symbols = launch(pinned(readelf, readelfSha), ['--dyn-syms', '--wide', binary], { capture: true });
    const dynamic = launch(pinned(readelf, readelfSha), ['-d', binary], { capture: true });
    requireCondition(/\bUND +SSL_connect@OPENSSL_3[.]/.test(symbols), 'host lacks the real OpenSSL 3 SSL_connect import');
    for (const soname of ['libssl.so.3', 'libcrypto.so.3']) {
        requireCondition(new RegExp('\\(NEEDED\\).*\\[' + regexLiteral(soname) + '\\]').test(dynamic),
            'missing ELF dependency ' + soname);
    }
    return Buffer.concat([symbols, Buffer.from('\n'), dynamic]);
}

function admittedEnv(args, inherited = process.env) {
    const bearings = [[args.tools, args['tools-sha']], [args.snapshot, args['snapshot-sha']]];
    if (args.role === 'host-ledger') bearings.push([args.readelf, args['readelf-sha']]);
    for (const [filename, expected] of bearings) {
        requireCondition(sha(regular(filename)) === expected, 'admitted input digest mismatch: ' + filename);
    }
    requireCondition(fs.lstatSync(args.runtime, { throwIfNoEntry: false })?.isDirectory(), 'unsafe runtime authority');
    const unsafe = ['LD_PRELOAD', 'LD_LIBRARY_PATH', 'LD_AUDIT', 'CPATH', 'C_INCLUDE_PATH',
        'CPLUS_INCLUDE_PATH', 'LIBRARY_PATH'];
    requireCondition(!unsafe.some(name => inherited[name]), 'loader and compiler search overrides are not allowed');
    const env = {
        ...inherited,
        SIMPLE_MANAGED_NATIVE_TOOLS: '1',
        SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_PATH: args.tools,
        SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_SHA256: args['tools-sha'],
        SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH: args.runtime,
        SIMPLE_MANAGED_RUNTIME_SNAPSHOT_PATH: args.snapshot,
        SIMPLE_MANAGED_RUNTIME_SNAPSHOT_SHA256: args['snapshot-sha'],
        SIMPLE_FILE_WORKERS: '1',
        SIMPLE_NO_STUB_FALLBACK: '1',
        SIMPLE_NO_BOOTSTRAP_DELEGATE: '1',
        SIMPLE_DIRECT_FAST_PATH: '0',
        SIMPLE_SCV_MODE: 'native',
        SIMPLE_NATIVE_BUILD_RUST: '0',
        SIMPLE_BOOTSTRAP_STAGE3: '0',
        SIMPLE_BOOTSTRAP_STAGE4: '0',
        SIMPLE_BOOTSTRAP_WHOLE_PROGRAM: '0',
        SIMPLE_NATIVE_RUNTIME_BUNDLE: 'core-c-bootstrap',
        SIMPLE_RUNTIME_PATH: args.runtime,
    };
    // MIR_SHARDING=0 also disables this revision's unified file-worker pool.
    for (const key of [...NODE_ENV_KEYS, 'SIMPLE_LINK_OBJECTS', 'SIMPLE_PARSE_SHARDING', 'SIMPLE_MIR_SHARDING',
        'SIMPLE_HIR_SHARDING', 'SIMPLE_MIR_SHARD', 'SIMPLE_HIR_SHARD', 'SIMPLE_PARSE_SHARD',
        'SIMPLE_MIR_SHARD_LINK', 'SIMPLE_ALLOW_PHASED_DEBUG_BUILD', 'SIMPLE_NATIVE_BUILD_WORKER',
        'SIMPLE_BOOTSTRAP_STAGE3_REQUESTED_ROUTE', 'SIMPLE_MANAGED_PHASE4_SOURCE_ROOT',
        'SIMPLE_MANAGED_PHASE4_SOURCE_AUTHORITY_PATH', 'SIMPLE_MANAGED_PHASE4_SOURCE_AUTHORITY_SHA256']) {
        delete env[key];
    }
    return env;
}

function regexLiteral(value) {
    return value.replace(/[.*+?^$\x7b\x7d()|[\]\\]/g, '\\$&');
}

async function worker(args) {
    const root = process.cwd();
    const [entry, source, artifact] = BUILD_LAYOUT[args.role];
    const cache = path.join(root, '.builder-cache/native');
    requireCondition(path.resolve(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR || '') === cache,
        'BuildRunner private native cache is required');
    requireCondition(!fs.lstatSync(path.join(root, artifact), { throwIfNoEntry: false }), 'native output already exists');
    const env = admittedEnv(args);
    const compiler = pinned(path.join(root, COMPILER), args['compiler-sha']);
    fs.chmodSync(compiler, 0o500);
    env.SIMPLE_BINARY = compiler;
    env.SIMPLE_CACHE = path.join(root, '.builder-cache/machine');
    const child = spawn(compiler, ['native-build', '--refresh-source-authority', '--backend', 'llvm',
        '--threads', args.threads, '--runtime-bundle', 'core-c-bootstrap', '--runtime-path', args.runtime,
        '--cache-dir', cache, '--entry-closure', '--mode', 'one-binary', '--source', path.join(root, source),
        '--source', path.join(root, 'src/lib'), '--entry', path.join(root, entry), '--output', path.join(root, artifact)],
    { env, stdio: ['inherit', 'pipe', 'pipe'] });
    const entryReceipt = new RegExp('^\\[file-worker-unit-reuse\\] unit=' + regexLiteral(root) +
        '/build/scv/snapshots/scv-revision-v[12]-[0-9a-f]{64}/' + regexLiteral(entry) +
        ' action=recompiled cache_key=[0-9a-f]{64}\\s*$');
    let fileWorker = false;
    let unitReceipts = 0;
    for (const stream of [child.stdout, child.stderr]) {
        stream.pipe(process.stdout, { end: false });
        const reader = createInterface({ input: stream, crlfDelay: Infinity });
        reader.on('line', line => {
            fileWorker ||= /^\[file-worker\] workers=[1-9][0-9]* /.test(line);
            if (entryReceipt.test(line)) unitReceipts++;
        });
    }
    const [status] = await once(child, 'close');
    requireCondition(status === 0, 'SPipe native compiler failed');
    requireCondition(fileWorker && unitReceipts === 1, 'compiler did not report file-to-object SPipe entry recompilation');
    if (args.role === 'host-ledger') verifyTls(args.readelf, args['readelf-sha'], regular(path.join(root, artifact)));
}

function verifyReceipt(filename, binary, artifact = 'spipe') {
    const result = lines(fs.readFileSync(regular(filename), 'utf8'));
    requireCondition(result.length === 13 && result[0] === 'SIMPLE-BUILD-RESULT-1' && result[1] === artifact &&
        /^[1-9][0-9]*$/.test(result[2]) && /^[0-9a-f]{64}$/.test(result[3]) && result[4] &&
        result[5] === 'OK' && result[6] === '0' && result[10] === '1' && result[11] === artifact &&
        result[12] === sha(binary), 'published SPipe binary does not match the BuildRunner receipt');
}

function ledgerPassed(profile, status, stdout) {
    const output = lines(stdout);
    const markers = output.filter(line => line.startsWith('PASS SPipe '));
    const expected = LEDGER_MARKERS[profile];
    return status === 0 && markers.length === 1 && markers[0] === expected && output.at(-1) === expected;
}

function transportPassed(status, stdout) {
    const count = String(DISPATCH_CASES.length);
    const planLine = '1..' + count;
    const expected = new Map([['tests', count], ['pass', count], ['fail', '0'], ['cancelled', '0'],
        ['skipped', '0'], ['todo', '0']]);
    const output = lines(stdout);
    if (status !== 0 || output[0] !== 'TAP version 13' ||
        output.filter(line => line.startsWith('TAP version ')).length !== 1 ||
        output.filter(line => line.startsWith('1..')).join(' ') !== planLine) return false;
    const plan = output.indexOf(planLine);
    let verdicts = 0;
    for (const [index, line] of output.entries()) {
        if (line.startsWith('Bail out!')) return false;
        if (/^(?:ok|not ok)(?:\s|$)/.test(line)) {
            const name = DISPATCH_CASES[verdicts];
            verdicts++;
            if (index >= plan || name === undefined || line !== 'ok ' + verdicts + ' - ' + name) return false;
        }
        const footer = /^# ([^ ]+)(?: (.*))?$/.exec(line);
        if (!footer || !['tests', 'pass', 'fail', 'cancelled', 'skipped', 'todo'].includes(footer[1])) continue;
        if (index <= plan || !expected.has(footer[1]) || expected.get(footer[1]) !== footer[2]) return false;
        expected.delete(footer[1]);
    }
    return verdicts === DISPATCH_CASES.length && expected.size === 0;
}

function verifySelectedInputs(args, stage, inventory, git, gitSha256, verify = verifyGitInputs) {
    const module = inventory.filter(name => name.startsWith(SUBMODULE_ROOT));
    const root = inventory.filter(name => name !== COMPILER && !name.startsWith(SUBMODULE_ROOT));
    if (args.role === 'submodule-dispatcher') {
        requireCondition(module.length === SUBMODULE_FILES.length && SUBMODULE_FILES.every(name => module.includes(name)),
            'dispatcher requires the exact reviewed submodule source and test inventory');
        verify({ checkout: args['submodule-checkout'], revision: SUBMODULE_COMMIT, stage,
            inventory: module, git, gitSha256, prefix: SUBMODULE_ROOT });
    } else {
        requireCondition(module.length === 0, 'submodule inventory is reserved for the dispatcher role');
    }
    // The admitted CLI is separately bound by SHA-256.
    verify({ checkout: args.checkout, revision: args['source-revision'], stage, inventory: root, git, gitSha256 });
}

function verifyStageLayout(stage, inventory, subdirectories) {
    const declared = new Set(inventory);
    requireCondition(declared.size === inventory.length, 'duplicate canonical inventory path');
    const pending = subdirectories ? subdirectories.map(name => path.join(stage, name)) : [stage];
    while (pending.length > 0) {
        const directory = pending.pop();
        const metadata = fs.lstatSync(directory, { throwIfNoEntry: false });
        if (!metadata) continue;
        requireCondition(metadata.isDirectory(), 'expected SPipe source directory: ' + directory);
        for (const item of fs.readdirSync(directory, { withFileTypes: true })) {
            const filename = path.join(directory, item.name);
            requireCondition(!item.isSymbolicLink(), 'symlink in SPipe source stage: ' + filename);
            if (item.isDirectory()) {
                pending.push(filename);
            } else {
                const relative = path.relative(stage, filename).split(path.sep).join('/');
                requireCondition(declared.has(relative) || relative === 'inputs.txt' || relative === 'links.txt',
                    'unlisted file in SPipe source stage: ' + relative);
            }
        }
    }
}

function verifyResolutionReceipt(filename, source, compilerSha) {
    const [header, ...records] = lines(fs.readFileSync(regular(filename), 'utf8'));
    requireCondition(header === 'whole_test_cli_resolution:', 'unknown CLI resolution receipt');
    const fields = new Map();
    for (const record of records) {
        const match = /^  ([a-z_]+): (.+)$/.exec(record);
        requireCondition(match && !fields.has(match[1]), 'malformed or duplicate CLI resolution receipt field');
        fields.set(match[1], match[2]);
    }
    const expected = {
        schema: 'simple-whole-test-cli-resolution-v1',
        source_commit: JSON.stringify(source),
        compiler_source_commit: JSON.stringify(source),
        host_triple: '"x86_64-unknown-linux-gnu"',
        cli_digest: JSON.stringify(compilerSha),
        status: 'resolved',
    };
    requireCondition(Object.entries(expected).every(([key, value]) => fields.get(key) === value),
        'CLI resolution receipt differs from the selected source, target or executable');
    const floor = fields.get('compiler_phase_floor');
    const phase = fields.get('producer_phase');
    requireCondition(['3', '4'].includes(floor) && ['3', '4'].includes(phase) && phase >= floor,
        'CLI resolution receipt is below its release producer floor');
}

function writeResult(filename, role, source, exitCode, passed, digests, profile) {
    const dispatcher = role === 'submodule-dispatcher';
    const record = [
        'format: "spipe-managed-' + (dispatcher ? 'dispatcher' : 'host-ledger') + '-v1"',
        'role: "' + role + '"',
        'source_scope: "selected-pinned-inventory"',
        'acceptance_credit: none',
    ];
    const outcome = passed ? 'pass' : 'fail';
    if (dispatcher) {
        record.push('transport_exit: ' + exitCode, 'transport_outcome: "' + outcome + '"');
    } else {
        record.push('ledger_profile: "' + profile + '"', 'ledger_exit: ' + exitCode,
            'host_check_outcome: "' + outcome + '"');
    }
    record.push('mode: "native"', 'backend: "llvm"', 'source_sha: "' + source + '"');
    if (dispatcher) record.push('submodule_source_sha: "' + SUBMODULE_COMMIT + '"');
    for (const [name, digest] of Object.entries(digests)) record.push(name + '_sha256: "' + digest + '"');
    fs.writeFileSync(filename, record.join('\n') + '\n');
}

function runGate(program, args, cwd, env, stdout, stderr) {
    const out = fs.openSync(stdout, 'wx');
    try {
        const err = fs.openSync(stderr, 'wx');
        try {
            const child = spawnSync(program, args, { cwd, env, stdio: ['inherit', out, err] });
            if (child.error) throw child.error;
            return child.status ?? -signals[child.signal];
        } finally {
            fs.closeSync(err);
        }
    } finally {
        fs.closeSync(out);
    }
}

function qualify(args) {
    const executionEnv = admittedEnv(args);
    const managerEnv = { ...process.env };
    for (const name of NODE_ENV_KEYS) delete managerEnv[name];
    const { stage, work } = args;
    const [entry, , artifact] = BUILD_LAYOUT[args.role];
    const dispatcher = args.role === 'submodule-dispatcher';
    const gate = dispatcher ? DISPATCH_GATE : LEDGER_GATE;
    const outcomeFile = dispatcher ? 'transport' : 'ledger';
    const compiler = pinned(path.join(stage, COMPILER), args['compiler-sha']);
    const stagedWorker = pinned(path.join(stage, SCRIPT), sha(regular(__filename)));
    const stagedVerifier = pinned(path.join(stage, VERIFIER), sha(regular(require.resolve('./git-input-verifier.cjs'))));
    const inventoryPath = regular(path.join(stage, 'inputs.txt'));
    const linkPath = regular(path.join(stage, 'links.txt'));
    const inventory = lines(fs.readFileSync(inventoryPath, 'utf8'));
    requireCondition(fs.readFileSync(linkPath).length === 0, 'SPipe source stage must use no links');
    for (const required of [SCRIPT, VERIFIER, COMPILER, gate, entry]) {
        requireCondition(inventory.includes(required), 'missing canonical inventory member: ' + required);
    }
    verifyStageLayout(stage, inventory);
    const evidenceInputs = {
        compiler, runner: regular(args.runner), writer: regular(args.writer), template: regular(args.template),
        tool_authority: regular(args.tools), runtime_snapshot: regular(args.snapshot), worker: stagedWorker,
        git_input_verifier: stagedVerifier, [outcomeFile + '_gate']: regular(path.join(stage, gate)),
        input_inventory: inventoryPath, link_inventory: linkPath, git: resolveExecutable('git'),
        node: regular(process.execPath),
    };
    if (dispatcher) {
        evidenceInputs.node_package = regular(path.join(stage, SUBMODULE_ROOT, 'package.json'));
    } else {
        evidenceInputs.ledger_shell = resolveExecutable('sh');
        evidenceInputs.readelf = regular(args.readelf);
    }
    if (args['resolution-receipt']) evidenceInputs.resolution_receipt = regular(args['resolution-receipt']);
    const hashes = Object.fromEntries(Object.entries(evidenceInputs).map(([name, filename]) => [name, sha(filename)]));
    const git = evidenceInputs.git;
    verifySelectedInputs(args, stage, inventory, git, hashes.git);
    if (args['resolution-receipt']) {
        verifyResolutionReceipt(pinned(evidenceInputs.resolution_receipt, hashes.resolution_receipt),
            args['source-revision'], args['compiler-sha']);
    }
    for (const name of ['runner', 'writer', 'template']) {
        requireCondition(hashes[name] === args[name + '-sha'], name + ' does not match the supplied digest');
    }

    // The canonical writer binds the staged inventory, Node program, worker arguments and outputs.
    const manifest = path.join(work, artifact + '.sdn');
    const state = path.join(work, 'state');
    const published = path.join(work, 'published');
    for (const directory of [work, state, published]) fs.mkdirSync(directory);
    const workerArgs = [SCRIPT, 'worker', '--role', args.role, '--threads', args.threads];
    const keys = ['compiler-sha', 'tools', 'tools-sha', 'runtime', 'snapshot', 'snapshot-sha'];
    if (!dispatcher) keys.push('readelf', 'readelf-sha');
    for (const key of keys) workerArgs.push('--' + key, args[key]);
    const template = pinned(evidenceInputs.template, args['template-sha']);
    const node = pinned(evidenceInputs.node, hashes.node);
    command(pinned(evidenceInputs.writer, args['writer-sha']), ['--job-from-inventory', template, node, stage, artifact,
        'native', artifact, 'inputs.txt', '--memory-limit-bytes', args['memory-bytes'], '--links-inventory', 'links.txt',
        '--manifest', manifest, '--', ...workerArgs], { env: managerEnv });
    const options = ['--manifest', manifest, '--state', state, '--source-root', stage, '--output-root', published];
    command(pinned(evidenceInputs.runner, args['runner-sha']), ['run', ...options], { env: managerEnv });
    const verification = command(pinned(evidenceInputs.runner, args['runner-sha']), ['verify', ...options],
        { capture: true, env: managerEnv });
    fs.writeFileSync(path.join(work, 'verify.log'), verification);
    requireCondition(lines(verification).filter(line => line === 'builder: verified tasks=1').length === 1,
        'BuildRunner did not verify the exact one-task job');

    const binary = regular(path.join(published, artifact));
    const receipt = path.join(state, 'receipts', artifact + '.sdn');
    verifyReceipt(receipt, binary, artifact);
    fs.accessSync(binary, fs.constants.X_OK);
    const built = { manifest, build_receipt: receipt, [dispatcher ? 'dispatcher' : 'host']: binary };
    if (!dispatcher) {
        const tls = verifyTls(evidenceInputs.readelf, args['readelf-sha'], binary);
        built.openssl_elf = path.join(work, 'openssl-elf.log');
        fs.writeFileSync(built.openssl_elf, tls);
    }
    Object.assign(evidenceInputs, built);
    for (const [name, filename] of Object.entries(built)) hashes[name] = sha(filename);
    requireCondition(Object.entries(evidenceInputs).every(([name, filename]) => sha(filename) === hashes[name]),
        'qualification input changed before SPipe execution');

    executionEnv.TMPDIR = path.join(work, outcomeFile + '-tmp');
    fs.mkdirSync(executionEnv.TMPDIR);
    const stdout = path.join(work, outcomeFile + '.stdout');
    const stderr = path.join(work, outcomeFile + '.stderr');
    const exitFile = path.join(work, outcomeFile + '.exit');
    let status;
    if (dispatcher) {
        executionEnv.SPIPE_NATIVE_CLI = binary;
        executionEnv.SPIPE_NATIVE_CLI_SHA256 = hashes.dispatcher;
        status = runGate(pinned(node, hashes.node), ['--test', '--test-reporter=tap', path.join(stage, gate)],
            path.join(stage, SUBMODULE_ROOT), executionEnv, stdout, stderr);
    } else {
        status = runGate(pinned(evidenceInputs.ledger_shell, hashes.ledger_shell), [path.join(stage, gate), binary],
            stage, executionEnv, stdout, stderr);
    }
    fs.writeFileSync(exitFile, String(status) + '\n');
    const output = fs.readFileSync(stdout);
    const passed = dispatcher ? transportPassed(status, output) : ledgerPassed(args['ledger-profile'], status, output);
    verifyReceipt(receipt, binary, artifact);
    requireCondition(Object.entries(evidenceInputs).every(([name, filename]) => sha(filename) === hashes[name]),
        'qualification input changed');
    verifyStageLayout(stage, inventory, ['src', 'test', 'config', 'tools']);
    verifySelectedInputs(args, stage, inventory, git, hashes.git);
    requireCondition(lines(fs.readFileSync(regular(inventoryPath))).join('\n') === inventory.join('\n') &&
        fs.readFileSync(regular(linkPath)).length === 0, 'canonical inventory changed');
    hashes[outcomeFile + '_stdout'] = sha(stdout);
    hashes[outcomeFile + '_stderr'] = sha(stderr);
    hashes[outcomeFile + '_exit'] = sha(exitFile);
    const result = dispatcher ? 'submodule-dispatcher-result.sdn' : 'host-ledger-result.sdn';
    writeResult(path.join(work, result), args.role, args['source-revision'], status, passed, hashes, args['ledger-profile']);
    const label = dispatcher ? 'native submodule dispatcher' : 'native host ledger';
    requireCondition(passed, (dispatcher ? 'native SPipe dispatcher transport' : 'release ledger gate') +
        ' did not pass: ' + work);
    console.log('PASS SPipe managed ' + label + ': ' + work);
}

const COMMON_REQUIRED = ['tools', 'runtime', 'snapshot', 'compiler-sha', 'tools-sha', 'snapshot-sha'];
const QUALIFY_REQUIRED = ['stage', 'work', 'runner', 'writer', 'template', 'checkout', 'memory-bytes',
    'source-revision', 'runner-sha', 'writer-sha', 'template-sha'];
const COMMON_FLAGS = ['role', 'readelf', 'readelf-sha', 'threads'];
const QUALIFY_FLAGS = ['resolution-receipt', 'submodule-checkout', 'ledger-profile'];

function parseCli(argv) {
    if (argv.length === 1 && ['--help', '-h'].includes(argv[0])) return { help: 'qualify|worker' };
    const [mode, ...rest] = argv;
    requireCondition(mode === 'qualify' || mode === 'worker', 'expected qualify or worker');
    const required = mode === 'qualify' ? [...COMMON_REQUIRED, ...QUALIFY_REQUIRED] : COMMON_REQUIRED;
    const flags = mode === 'qualify' ? [...COMMON_FLAGS, ...QUALIFY_FLAGS] : COMMON_FLAGS;
    const options = Object.fromEntries([...required, ...flags].map(name => [name, { type: 'string' }]));
    options.help = { type: 'boolean', short: 'h' };
    const { values } = parseArgs({ args: rest, options });
    if (values.help) return { help: mode, required, flags };
    for (const key of required) requireCondition(Object.hasOwn(values, key), '--' + key + ' is required');
    values.role ??= 'host-ledger';
    values.threads ??= '2';
    values['ledger-profile'] ??= 'settlement';
    requireCondition(Object.hasOwn(BUILD_LAYOUT, values.role), 'unknown SPipe role: ' + values.role);
    requireCondition(Object.hasOwn(LEDGER_MARKERS, values['ledger-profile']), 'unknown SPipe ledger profile');
    for (const key of ['threads', ...(mode === 'qualify' ? ['memory-bytes'] : [])]) {
        requireCondition(/^[+-]?[0-9]+$/.test(values[key]), '--' + key + ' must be an integer');
        values[key] = BigInt(values[key]).toString();
    }
    return { mode, args: values };
}

async function main(argv) {
    let invocation;
    try {
        invocation = parseCli(argv);
    } catch (error) {
        console.error('SPipe qualification argument error: ' + error.message);
        return 2;
    }
    if (invocation.help) {
        const usage = [...(invocation.required || []), ...(invocation.flags || [])].map(key => '--' + key);
        console.log(['Usage: node', SCRIPT, invocation.help, ...usage].join(' '));
        return 0;
    }
    try {
        const { mode, args } = invocation;
        requireCondition(process.platform === 'linux', 'native SPipe qualification requires Linux');
        requireCondition(Number(process.versions.node.split('.')[0]) >= 20, 'Node.js 20 or later is required');
        requireCondition(NODE_ENV_KEYS.every(name => !process.env[name]), 'ambient Node runtime options are not allowed');
        requireCondition(BigInt(args.threads) > 0n, 'threads must be positive');
        for (const name of ['tools', 'runtime', 'snapshot']) {
            requireCondition(path.isAbsolute(args[name]), name + ' must be absolute');
        }
        if (args.role === 'host-ledger') {
            requireCondition(args.readelf && path.isAbsolute(args.readelf) && args['readelf-sha'],
                'host-ledger requires an absolute readelf path and its digest');
        }
        if (mode === 'worker') {
            await worker(args);
            return 0;
        }
        requireCondition(BigInt(args['memory-bytes']) > 0n, 'memory limit must be positive');
        for (const name of ['stage', 'work', 'runner', 'writer', 'template', 'checkout']) {
            requireCondition(path.isAbsolute(args[name]), name + ' must be absolute');
        }
        requireCondition(args['resolution-receipt'] === undefined || path.isAbsolute(args['resolution-receipt']),
            'resolution receipt must be absolute');
        if (args.role === 'submodule-dispatcher') {
            requireCondition(args['submodule-checkout'] && path.isAbsolute(args['submodule-checkout']),
                'submodule-dispatcher requires an absolute submodule checkout');
            requireCondition(args['ledger-profile'] === 'settlement', 'ledger profile applies only to the host-ledger role');
        } else {
            requireCondition(args['submodule-checkout'] === undefined, 'submodule checkout applies only to the dispatcher role');
        }
        qualify(args);
        return 0;
    } catch (error) {
        console.error('SPipe qualification failed: ' + error.message);
        return 1;
    }
}

if (require.main === module) main(process.argv.slice(2)).then(status => { process.exitCode = status; });

module.exports = { admittedEnv, COMPILER, DISPATCH_GATE, ledgerPassed, LEDGER_MARKERS, parseCli,
    sha, SUBMODULE_COMMIT, SUBMODULE_FILES, SUBMODULE_ROOT, transportPassed, verifyReceipt,
    verifyResolutionReceipt, verifySelectedInputs, verifyStageLayout, verifyTls, writeResult };
