'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { spawnSync } = require('node:child_process');
const { parseArgs } = require('node:util');
const gitInput = require('./git-input-verifier.cjs');

const adapter = 'scripts/check/run-managed-windows-hello.cjs';
const verifier = 'scripts/check/git-input-verifier.cjs';
const fixture = 'test/04_smoke/bootstrap_hello_world.spl';
const target = 'x86_64-pc-windows-msvc';
const bundle = 'hello-evidence.zip';
const maxMemberBytes = 64 * 1024 * 1024;
const members = ['hello.obj', 'hello.exe', 'hello.stdout', 'object.log', 'link.log', 'result.sdn'];
const taskRoles = ['compiler', 'runner', 'writer', 'template', 'clang', 'linker', 'tar'];
const sha = gitInput.sha256File;

function requireThat(ok, reason) {
    if (!ok) throw new Error(reason);
}

function portable(filename) {
    return filename.replaceAll('\\', '/');
}

function managerInvocations({ roles, node, stage, manifest, state, output, config }) {
    return {
        writerArgs: ['--job-from-inventory', portable(roles.template), portable(node), portable(stage),
            'hello', 'native-hello', bundle, 'inputs.txt', '--memory-limit-bytes', config['memory-bytes'],
            '--links-inventory', 'links.txt', '--work-timeout-ms', '900000', '--manifest', portable(manifest),
            '--', adapter, '--worker', config.source, config['compiler-sha256'], config['runtime-sha256'],
            roles.clang, config['clang-sha256'], roles.linker, config['linker-sha256'],
            roles.tar, config['tar-sha256']],
        jobArgs: ['--manifest', portable(manifest), '--state', portable(state),
            '--source-root', portable(stage), '--output-root', portable(output)],
    };
}

function canonical(input, directory = false) {
    const resolved = fs.realpathSync(input);
    const stat = fs.lstatSync(input);
    requireThat(!stat.isSymbolicLink() && (directory ? stat.isDirectory() : stat.isFile())
        && path.resolve(input).toLowerCase() === resolved.toLowerCase(), 'unusable or aliased input ' + input);
    return resolved;
}

function pin(filename, digest) {
    requireThat(/^[0-9a-f]{64}$/.test(digest) && sha(canonical(filename)) === digest,
        'input identity changed: ' + filename);
}

function execute(program, args, { stderrEmpty = false, ...options } = {}) {
    const result = spawnSync(program, args, { windowsHide: true, timeout: 900000, ...options });
    if (result.error) throw result.error;
    requireThat(result.status === 0, 'command failed: ' + program + ' (' + result.status + ')');
    requireThat(!stderrEmpty || result.stderr.length === 0,
        'managed native Hello wrote stderr: ' + result.stderr?.toString('utf8'));
    return result.stdout;
}

function safeEnvironment() {
    const result = {};
    for (const [name, value] of Object.entries(process.env)) {
        const key = name.toUpperCase();
        if (!/^(SIMPLE_|BOOTSTRAP_|NODE_|TAR_OPTIONS$|TAPE$|CC$|CXX$|CL$|_CL_$|LINK$|_LINK_$)/.test(key)) result[key] = value;
    }
    return result;
}

function snapshot(filename, maxBytes = maxMemberBytes) {
    const file = canonical(filename);
    requireThat(fs.statSync(file).size <= maxBytes, 'oversized Hello evidence: ' + file);
    const data = fs.readFileSync(file);
    requireThat(data.length <= maxBytes, 'oversized Hello evidence: ' + file);
    return { data, digest: createHash('sha256').update(data).digest('hex') };
}

function checkNativeFiles(directory) {
    const object = snapshot(path.join(directory, 'hello.obj')).data;
    const exe = snapshot(path.join(directory, 'hello.exe')).data;
    const offset = exe.length >= 64 ? exe.readUInt32LE(60) : 0;
    requireThat(object.length > 20 && object.readUInt16LE(0) === 0x8664, 'missing Windows x64 COFF object');
    requireThat(exe.length > 1024 && exe.readUInt16LE(0) === 0x5a4d && offset >= 64
        && offset <= exe.length - 6 && exe.readUInt32LE(offset) === 0x4550
        && exe.readUInt16LE(offset + 4) === 0x8664, 'missing Windows x64 PE executable');
    const stdout = snapshot(path.join(directory, 'hello.stdout'), 64).data.toString('utf8');
    requireThat(stdout === 'hello\n' || stdout === 'hello\r\n', 'native Hello stdout differs');
}

function verifyFilePool(log) {
    const rows = log.split(/\r?\n/).filter(row => row.startsWith('[file-worker] completed_workers='));
    requireThat(rows.length === 1
        && /^\[file-worker\] completed_workers=[1-9][0-9]* failed_workers=0 failed_modules=0 unfinished=0 peak_live_workers=[1-9][0-9]*\/[1-9][0-9]* ledger=.+$/.test(rows[0]),
    'linked Hello lacks one completed file-worker pool');
}

function resultRecord(directory, expected) {
    verifyFilePool(snapshot(path.join(directory, 'link.log')).data.toString('utf8'));
    const fields = { schema: 'simple-managed-windows-hello-fixture-v1', fixture_source_commit: expected.source,
        caller_pinned_compiler_sha256: expected.compiler, runtime_inventory_sha256: expected.runtime,
        target, backend: 'llvm', link_compile_route: 'file-worker-pool', executed_count: 1 };
    for (const name of members.slice(0, -1)) {
        const member = snapshot(path.join(directory, name));
        fields[name.replace('.', '_') + '_sha256'] = member.digest;
    }
    return Object.entries(fields).map(([key, value]) => key + ': ' + JSON.stringify(value)).join('\n') + '\n';
}

function worker([source, compilerDigest, runtimeDigest, clang, clangDigest, linker, linkerDigest, tar, tarDigest]) {
    const root = fs.realpathSync(process.cwd());
    const native = path.join(root, '.builder-cache', 'native');
    requireThat(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR
        && path.resolve(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR).toLowerCase() === native.toLowerCase(),
    'worker requires private Windows BuildRunner cache');
    const compiler = path.join(root, 'compiler.exe');
    const hello = path.join(root, fixture);
    pin(compiler, compilerDigest);
    pin(clang, clangDigest);
    pin(linker, linkerDigest);
    pin(tar, tarDigest);
    requireThat(path.basename(linker).toLowerCase() === 'lld-link.exe', 'expected MSVC lld-link.exe');
    const env = safeEnvironment();
    env.PATH = [path.dirname(linker), path.dirname(clang), env.PATH].join(path.delimiter);
    Object.assign(env, {
        SIMPLE_BINARY: compiler, SIMPLE_BIN: compiler, SIMPLE_PROJECT_ROOT: root,
        SIMPLE_LIB: path.join(root, 'src'), SIMPLE_CC: clang, SIMPLE_WINDOWS_ABI: 'msvc',
        SIMPLE_LINKER: 'lld-link', SIMPLE_FILE_WORKERS: '1', SIMPLE_DIRECT_FAST_PATH: '0', SIMPLE_SCV_MODE: 'native',
        SIMPLE_NO_STUB_FALLBACK: '1', SIMPLE_NO_BOOTSTRAP_DELEGATE: '1',
        SIMPLE_NATIVE_BUILD_CACHE_DIR: native, SIMPLE_RT_OBJ_CACHE_DIR: path.join(root, '.builder-cache', 'runtime'),
        SIMPLE_HIR_CACHE_DIR: path.join(root, '.builder-cache', 'hir'),
        SIMPLE_FRONTEND_CACHE_DIR: path.join(root, '.builder-cache', 'frontend'),
        SIMPLE_USER_STORAGE_ROOT: path.join(root, '.builder-cache', 'user'),
        SIMPLE_CACHE: path.join(root, '.builder-cache', 'machine'),
    });
    const command = ['native-build', '--refresh-source-authority', '--target', target, '--backend', 'llvm', '--threads', '1',
        '--runtime-bundle', 'core-c-bootstrap', '--runtime-path', path.join(root, 'runtime'),
        '--cache-dir', native, '--source', path.join(root, 'src/lib'),
        '--entry-closure', '--entry', hello, '--mode', 'one-binary'];
    function logged(program, args, output, mergeStderr) {
        const fd = fs.openSync(output, 'wx');
        try {
            execute(program, args, { cwd: root, env, stdio: ['ignore', fd, mergeStderr ? fd : 'pipe'], stderrEmpty: !mergeStderr });
        } finally {
            fs.closeSync(fd);
        }
    }
    logged(compiler, [...command, '--emit-entry-object', '--output', 'hello.obj'], 'object.log', true);
    logged(compiler, [...command, '--output', 'hello.exe'], 'link.log', true);
    logged(path.join(root, 'hello.exe'), [], 'hello.stdout', false);
    checkNativeFiles(root);
    fs.writeFileSync('result.sdn', resultRecord(root,
        { source, compiler: compilerDigest, runtime: runtimeDigest }), { flag: 'wx' });
    pin(compiler, compilerDigest);
    pin(clang, clangDigest);
    pin(linker, linkerDigest);
    pin(tar, tarDigest);
    execute(tar, ['-a', '-cf', bundle, ...members], { cwd: root, env });
    pin(tar, tarDigest);
}

function proof(receipt, archiveSha, memoryBytes) {
    const fields = receipt.trimEnd().split(/\r?\n/);
    requireThat(fields.length === 13 && fields[0] === 'SIMPLE-BUILD-RESULT-1' && fields[1] === 'hello'
        && /^[1-9][0-9]*$/.test(fields[2]) && /^[0-9a-f]{64}$/.test(fields[3])
        && /^[a-zA-Z0-9][a-zA-Z0-9_.-]*$/.test(fields[4])
        && fields[5] === 'OK' && fields[6] === '0' && fields[10] === '1'
        && fields[11] === bundle && fields[12] === archiveSha, 'invalid managed Hello result receipt');
    return { root: path.join('attempts', 'hello', fields[2], fields[4]),
        host: fields[4],
        content: {
            format: 'simple-build-memory-v1', task_identity: fields[3], requested_policy: 'enforce',
            reserved_bytes: memoryBytes, enforcement: 'job-memory', enforced_bytes: memoryBytes,
            peak_metric: 'job-commit-peak',
        } };
}

function verifyMemory(receipt, expected) {
    const rows = receipt.trimEnd().split(/\r?\n/);
    requireThat(rows.length === 8 && Object.entries(expected).every(([name, value]) => rows.includes(name + '=' + value))
        && rows.some(row => /^observed_peak_bytes=[0-9]+$/.test(row)), 'missing Windows JobObject memory proof');
}

function verifyRoleReceipt(content, config) {
    const fields = new Map();
    for (const line of content.trimEnd().split(/\r?\n/)) {
        const split = line.indexOf('=');
        const key = line.slice(0, split);
        requireThat(split > 0 && !fields.has(key), 'invalid manager image receipt field');
        fields.set(key, line.slice(split + 1));
    }
    const pins = { format: 'SIMPLE-PROVISIONAL-IMAGES-1', stage: 'manager', diagnostic_only: '1',
        target, builder_sha256: config['runner-sha256'], manifest_sha256: config['writer-sha256'],
        template_sha256: config['template-sha256'], compiler_tool_digest: config['clang-sha256'],
        linker_tool_digest: config['linker-sha256'] };
    requireThat(Object.entries(pins).every(([key, value]) => fields.get(key) === value)
        && /^[0-9a-f]{64}$/.test(fields.get('worker_sha256')), 'Windows manager image role mismatch');
    return { program: fields.get('worker_program'), digest: fields.get('worker_sha256') };
}

function templateWorker(content) {
    const lines = content.split(/\r?\n/);
    requireThat(lines[0] === 'SIMPLE-BUILD-RUN-4' && lines[3] === '1' && lines[4] === 'bootstrap-local'
        && lines[5] === 'local' && lines[6] === '' && /^[0-9a-f]{64}$/.test(lines[9])
        && lines[10] === '1' && lines[11] === '1', 'unexpected managed Windows host template');
    const escapes = { '%25': '%', '%09': '\t', '%0D': '\r', '%0A': '\n' };
    requireThat(!/%(?!25|09|0D|0A)/.test(lines[8]), 'invalid template worker path escape');
    const program = lines[8].replace(/%25|%09|%0D|%0A/g, code => escapes[code]);
    requireThat(program.length > 0 && !/[\t\r\n\0]/.test(program), 'invalid template worker path');
    return { program, digest: lines[9] };
}

function resolveTemplateWorker(template, expected, lookup = canonical) {
    const actual = templateWorker(template);
    requireThat(expected.program && actual.digest === expected.digest
        && lookup(actual.program).toLowerCase() === lookup(expected.program).toLowerCase(),
    'host template worker differs from manager image role');
    return lookup(actual.program);
}

function managed(config) {
    requireThat(path.isAbsolute(config.git) && path.parse(config.git).root.length > 1,
        '--git requires an absolute Windows executable path');
    const git = canonical(config.git);
    const gitSha256 = config['git-sha256'];
    pin(git, gitSha256);
    const checkout = canonical(config.checkout, true);
    const harness = canonical(path.resolve(__dirname, '../..'), true);
    const runtimeRoot = canonical(config.runtime, true);
    const evidence = canonical(config.output, true);
    requireThat(![checkout, harness].some(root => {
        const rel = path.relative(root, evidence);
        return rel === '' || (rel !== '..' && !rel.startsWith('..' + path.sep) && !path.isAbsolute(rel));
    }), 'evidence root must be outside both checkouts');
    requireThat(/^[0-9a-f]{40}$/.test(config.source) && /^[0-9a-f]{40}$/.test(config.harness)
        && /^[1-9][0-9]*$/.test(config['memory-bytes']), 'expected source commits and bounded job memory');
    const roles = { git };
    for (const name of taskRoles) {
        roles[name] = canonical(config[name]);
        pin(roles[name], config[name + '-sha256']);
    }
    const roleReceipt = canonical(config['roles-receipt']);
    pin(roleReceipt, config['roles-receipt-sha256']);
    const expectedWorker = verifyRoleReceipt(fs.readFileSync(roleReceipt, 'utf8'), config);
    const workerProgram = resolveTemplateWorker(fs.readFileSync(roles.template, 'utf8'), expectedWorker);
    pin(workerProgram, expectedWorker.digest);
    const env = safeEnvironment();
    const node = canonical(process.execPath);
    pin(node, config['node-sha256']);
    function gitCommand(root, argv) {
        pin(git, gitSha256);
        return execute(git, ['-C', root, ...argv],
            { encoding: 'utf8', env: gitInput.gitEnvironment(), maxBuffer: 8 * 1024 * 1024 });
    }
    function verifyClean() {
        requireThat(gitCommand(checkout, ['rev-parse', 'HEAD']).trim() === config.source,
            'trial checkout no longer has the reviewed fixture revision');
        requireThat(gitCommand(checkout, ['status', '--porcelain', '--untracked-files=normal',
            '--ignore-submodules=none']) === '', 'trial checkout is dirty');
    }
    verifyClean();
    gitInput.verifyGitInputs({ checkout: harness, revision: config.harness, git, gitSha256,
        requireHead: true, inventory: [adapter, verifier, 'scripts/check/check-typed-queue-incremental.cjs'] });
    const { runtimeIdentity, queueSourcePath, EXTERNAL_HEADERS } = require('./check-typed-queue-incremental.cjs');

    const inputs = gitCommand(checkout, ['ls-tree', '-r', '-z', '--name-only', config.source,
        'src/lib', 'src/runtime']).split('\0').filter(queueSourcePath);
    requireThat(inputs.includes('src/lib/io_runtime.spl'), 'missing committed standard library');
    inputs.push(fixture, ...EXTERNAL_HEADERS);
    const runtime = runtimeIdentity(runtimeRoot);
    const inventoryDigest = map => createHash('sha256').update(
        [...map].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
            .map(([file, digest]) => digest + '  ' + file + '\n').join('')).digest('hex');
    requireThat(inventoryDigest(runtime) === config['runtime-sha256'], 'wrong pinned runtime inventory');

    const lane = fs.mkdtempSync(path.join(evidence, 'windows-managed-hello.'));
    const stage = path.join(lane, 'source');
    const state = path.join(lane, 'state');
    const output = path.join(lane, 'published');
    for (const dir of [stage, state, output]) fs.mkdirSync(dir);
    const inventory = new Map();
    function copy(input, relative) {
        const parts = relative.split('/');
        requireThat(parts.every(part => part && part !== '.' && part !== '..' && !/[\\:<>"|?*\r\n]/.test(part)),
            'invalid staged path: ' + relative);
        const key = relative.toLowerCase();
        requireThat(!inventory.has(key), 'ambiguous staged path: ' + relative);
        const dest = path.join(stage, relative);
        fs.mkdirSync(path.dirname(dest), { recursive: true });
        fs.copyFileSync(canonical(input), dest, fs.constants.COPYFILE_EXCL);
        inventory.set(key, relative);
        return dest;
    }
    for (const filename of inputs) copy(path.join(checkout, filename), filename);
    gitInput.verifyGitInputs({ checkout, revision: config.source, git, gitSha256,
        requireHead: true, stage, inventory: inputs, requiredPath: queueSourcePath });
    for (const filename of [adapter, verifier]) copy(path.join(harness, filename), filename);
    gitInput.verifyGitInputs({ checkout: harness, revision: config.harness, git, gitSha256,
        requireHead: true, stage, inventory: [adapter, verifier] });
    const stagedCompiler = copy(roles.compiler, 'compiler.exe');
    pin(stagedCompiler, config['compiler-sha256']);
    for (const [filename, digest] of runtime) {
        pin(copy(path.join(runtimeRoot, filename), 'runtime/' + filename), digest);
    }

    fs.writeFileSync(path.join(stage, 'inputs.txt'), [...inventory.keys()].sort()
        .map(key => inventory.get(key)).join('\n') + '\n', { flag: 'wx' });
    fs.writeFileSync(path.join(stage, 'links.txt'), '', { flag: 'wx' });
    const manifest = path.join(lane, 'job.sdn');
    const { writerArgs, jobArgs: job } = managerInvocations({ roles, node, stage, manifest, state, output, config });
    execute(roles.writer, writerArgs, { env, stdio: 'inherit' });
    const manifestSha = sha(canonical(manifest));
    execute(roles.runner, ['run', ...job], { env, timeout: 1200000, stdio: 'inherit' });
    const verified = execute(roles.runner, ['verify', ...job], { env, encoding: 'utf8' });
    requireThat(verified.split(/\r?\n/).includes('builder: verified tasks=1'), 'manager has not verified one Hello job');
    const archive = canonical(path.join(output, bundle));
    requireThat(fs.statSync(archive).size <= members.length * maxMemberBytes, 'oversized Hello bundle');
    const archiveSha = sha(archive);
    const receipt = canonical(path.join(state, 'receipts', 'hello.sdn'));
    const resultReceipt = snapshot(receipt, 8192);
    const memory = proof(resultReceipt.data.toString('utf8'), archiveSha, config['memory-bytes']);
    const memoryFile = canonical(path.join(state, memory.root, 'compiler.memory'));
    const memoryReceipt = snapshot(memoryFile, 8192);
    verifyMemory(memoryReceipt.data.toString('utf8'), memory.content);
    const retirement = canonical(path.join(state, memory.root, 'compiler.reaped'));
    const retirementReceipt = snapshot(retirement, 8192);
    requireThat(retirementReceipt.data.toString('utf8').replace(/\r\n/g, '\n') ===
        memory.content.task_identity + '\n' + memory.host, 'Windows job retirement is unproven');

    const dest = path.join(lane, 'verified');
    fs.mkdirSync(dest);
    const listed = execute(roles.tar, ['-tf', archive], { env, encoding: 'utf8', maxBuffer: 8192 })
        .trimEnd().split(/\r?\n/);
    requireThat(listed.length === members.length && members.every(name => listed.includes(name)),
        'unexpected Hello archive inventory');
    for (const name of members) {
        const bytes = execute(roles.tar, ['-xOf', archive, name], { env, maxBuffer: maxMemberBytes });
        fs.writeFileSync(path.join(dest, name), bytes, { flag: 'wx' });
    }
    checkNativeFiles(dest);
    requireThat(fs.readFileSync(path.join(dest, 'result.sdn'), 'utf8') === resultRecord(dest,
        { source: config.source, compiler: config['compiler-sha256'], runtime: config['runtime-sha256'] }),
    'managed Hello evidence differs from its result');
    verifyClean();
    for (const [name, filename] of Object.entries(roles)) pin(filename, config[name + '-sha256']);
    pin(node, config['node-sha256']);
    pin(roleReceipt, config['roles-receipt-sha256']);
    pin(stagedCompiler, config['compiler-sha256']);
    for (const [filename, digest] of runtime) pin(path.join(stage, 'runtime', filename), digest);
    pin(manifest, manifestSha);
    pin(archive, archiveSha);
    pin(workerProgram, expectedWorker.digest);
    pin(receipt, resultReceipt.digest);
    pin(memoryFile, memoryReceipt.digest);
    pin(retirement, retirementReceipt.digest);
    requireThat(inventoryDigest(runtimeIdentity(runtimeRoot)) === config['runtime-sha256'], 'runtime inputs changed');
    const pins = { status: 'PASS', scope: 'managed-windows-hello-fixture', fixture_source_commit: config.source,
        compiler_origin: 'not-verified', windows_worker_sha256: expectedWorker.digest,
        harness_commit: config.harness, manifest_sha256: manifestSha, manager_receipt_sha256: resultReceipt.digest,
        memory_receipt_sha256: memoryReceipt.digest, retirement_sha256: retirementReceipt.digest, bundle_sha256: archiveSha, verified_result_sha256: sha(path.join(dest, 'result.sdn')) };
    for (const [name, value] of Object.entries(config)) {
        if (name.endsWith('-sha256')) pins[name.replaceAll('-', '_')] = value;
    }
    pins.caller_pinned_compiler_sha256 = pins.compiler_sha256;
    delete pins.compiler_sha256;
    fs.writeFileSync(path.join(lane, 'managed-hello.sdn'),
        Object.entries(pins).map(([name, value]) => name + ': ' + JSON.stringify(value)).join('\n') + '\n',
        { flag: 'wx' });
    console.log('Managed Windows Hello verified: ' + lane);
}

function main(argv) {
    const keys = ['checkout', 'source', 'harness', 'output', 'memory-bytes', 'runtime',
        'runtime-sha256', 'node-sha256', 'roles-receipt', 'roles-receipt-sha256'];
    for (const role of [...taskRoles, 'git']) keys.push(role, role + '-sha256');
    if (argv.length === 1 && argv[0] === '--help') {
        console.log('Usage: node ' + adapter + '\n  ' + keys.map(key => '--' + key + ' VALUE').join('\n  '));
        console.log('Use independently pinned role digests and an absolute Windows --git executable path.');
        return;
    }
    requireThat(process.platform === 'win32', 'managed Windows Hello requires native Windows Node');
    requireThat(process.execArgv.length === 0 && !Object.keys(process.env).some(name =>
        /^(NODE_OPTIONS|NODE_PATH)$/i.test(name)), 'use a clean Node invocation without preload options');
    if (argv[0] === '--worker') {
        requireThat(argv.length === 10, 'invalid managed Hello worker invocation');
        worker(argv.slice(1));
        return;
    }
    const options = Object.fromEntries(keys.map(key => [key, { type: 'string' }]));
    const { values } = parseArgs({ args: argv, options });
    for (const key of keys) requireThat(values[key], 'missing --' + key);
    managed(values);
}

module.exports = { proof, verifyMemory, checkNativeFiles, resultRecord, verifyRoleReceipt, resolveTemplateWorker, verifyFilePool, portable, managerInvocations };

if (require.main === module) {
    try {
        main(process.argv.slice(2));
    } catch (error) {
        console.error(error.message);
        process.exitCode = 1;
    }
}
