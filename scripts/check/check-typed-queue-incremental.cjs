'use strict';

const fs = require('node:fs');
const os = require('node:os');
const { createHash } = require('node:crypto');
const path = require('node:path');
const childProcess = require('node:child_process');

const SCRIPT = 'scripts/check/check-typed-queue-incremental.cjs';
const CAPACITY_HELPER = 'scripts/check/linux-delegated-capacity.cjs';
const FIXTURE = 'test/fixtures/unit_native/typed_queue.spl';
const GUARD = 'scripts/check/check-typed-queue.shs';
const CLI = process.platform === 'win32' ? 'compiler.exe' : 'compiler';
const BUNDLE = 'queue-evidence.zip';
const WINDOWS_TAR = path.join(process.env.SystemRoot || 'C:/Windows', 'System32', 'tar.exe');
const CALL = '    configure_queue(7_qid, 64_qdepth)';
const IMPORTED = 'imported-api';
const PROVIDER = 'queue_api.spl';
const PHASES = ['cold', 'warm', 'edited', 'restored'];
const FOCUS = {
    'focused-local': ['suffix', 'swapped', 'raw', 'constructors', 'swapped_constructors'],
    'focused-api': ['nvme_queue_config_valid', 'nvme_queue_config_swapped', 'nvme_queue_config_raw',
        'queue_exports_valid', 'queue_exports_swapped', 'queue_exports_raw', 'sibling_qid', 'sibling_qdepth',
        'queue_exports_qid', 'queue_exports_qdepth',
        'queue_scope_valid', 'queue_scope_swapped',
        'queue_generic_valid', 'queue_generic_swapped', 'queue_generic_raw'],
};
const SCOPE_PROVIDERS = ['queue_scope_submission', 'queue_scope_completion'];
const API_INPUTS = [
    ...['queue_client', 'queue_exports', 'queue_scope_client', ...SCOPE_PROVIDERS, 'queue_generic_client']
        .map(name => 'test/fixtures/unit_native/' + name + '.spl'),
    ...['nvme_queue_config', 'nvme_admin', 'nvme_admin_types', 'nvme_types', 'nvme_payload', 'hil_queue']
        .map(name => 'examples/09_embedded/simpleos_nvme_fw/fw/' + name + '.spl'),
];

function insist(condition, reason) {
    if (!condition) throw new Error(reason);
}
function statIfPresent(name) {
    try {
        return fs.lstatSync(name);
    } catch (error) {
        if (error.code !== 'ENOENT') throw error;
        return null;
    }
}
function regular(name) {
    return Boolean(statIfPresent(name)?.isFile());
}
function forward(name) {
    return name.split(path.sep).join('/');
}
function lines(value) {
    const rows = value.replace(/\r\n/g, '\n').split('\n');
    if (rows.at(-1) === '') rows.pop();
    return rows;
}
function equalLines(actual, expected) {
    return actual.length === expected.length && actual.every((line, index) => line === expected[index]);
}
function regexLiteral(value) {
    return value.replace(/[.*+?()[\]{}^$\\|]/g, '\\$&');
}
function positive(name) {
    return name === 'suffix' || name === 'constructors' || name.endsWith('_valid');
}
function focusedFiles(scope) {
    const files = ['status.log', 'work.path'];
    for (const name of FOCUS[scope]) {
        for (const ext of ['.spl', '.check.log', '.compile.log']) files.push(name + ext);
        if (positive(name)) {
            for (const ext of ['.exe', '.entered', '.run.log', '.stderr']) files.push(name + ext);
        }
    }
    return files;
}
function focusedStatus(scope) {
    const status = [];
    for (const name of FOCUS[scope]) {
        const code = positive(name) ? 0 : 1;
        status.push(name + ' check exit=' + code, name + ' compile exit=' + code);
        if (code === 0) status.push(name + ' run exit=0');
    }
    return status.join('\n') + '\n';
}
function execute(argv, options = {}) {
    const result = childProcess.spawnSync(argv[0], argv.slice(1), options);
    if (result.error) throw result.error;
    insist(result.status !== null, 'command terminated without exit status: ' + argv[0]);
    return result;
}
function checked(argv, options = {}) {
    const result = execute(argv, options);
    insist(result.status === 0, 'command failed (' + result.status + '): ' + argv[0]);
    return result;
}
function recordCommand(argv, cwd, env, stdout, stderr = stdout) {
    const out = fs.openSync(stdout, 'wx');
    try {
        if (stderr === stdout) {
            return execute(argv, { cwd, env, stdio: ['ignore', out, out] }).status;
        }
        const err = fs.openSync(stderr, 'wx');
        try {
            return execute(argv, { cwd, env, stdio: ['ignore', out, err] }).status;
        } finally {
            fs.closeSync(err);
        }
    } finally {
        fs.closeSync(out);
    }
}
function archiveEnvironment() {
    const env = { ...process.env, LC_ALL: 'C' };
    const ambient = ['ZIP', 'ZIPOPT', 'UNZIP', 'UNZIPOPT', 'ZIPINFO', 'ZIPINFOOPT', 'TAR_OPTIONS', 'TAPE'];
    for (const name of Object.keys(env)) {
        if (ambient.includes(name.toUpperCase())) delete env[name];
    }
    return env;
}
function createArchive(bundle, names, cwd) {
    insist(!statIfPresent(bundle), 'stale queue evidence archive');
    for (const name of names) insist(regular(path.join(cwd, name)), 'invalid evidence: ' + name);
    const argv = process.platform === 'win32'
        ? [WINDOWS_TAR, '-a', '-cf', bundle, ...names]
        : ['zip', '-q', bundle, ...names];
    checked(argv, { cwd, env: archiveEnvironment(), stdio: 'inherit' });
}
function unpackEvidence(bundle, expected, destination, inspect = null) {
    insist(regular(bundle), 'expected regular queue evidence archive');
    const windows = process.platform === 'win32';
    const listed = windows ? [WINDOWS_TAR, '-tf', bundle] : ['unzip', '-Z1', bundle];
    const names = lines(checked(listed, { encoding: 'utf8', env: archiveEnvironment() }).stdout);
    insist(equalLines(names.sort(), [...expected].sort()), 'unexpected queue evidence inventory');
    for (const name of expected) {
        // Never let archive metadata create a filesystem path. Stream only a
        // known flat entry to our own freshly opened regular destination.
        const argv = windows ? [WINDOWS_TAR, '-xOf', bundle, name] : ['unzip', '-p', bundle, name];
        const filename = path.join(destination, name);
        const output = fs.openSync(filename, 'wx');
        try {
            checked(argv, { env: archiveEnvironment(), stdio: ['ignore', output, 'inherit'] });
        } finally {
            fs.closeSync(output);
        }
        if (inspect) inspect(name, filename);
    }
}
function verifyProjection(scope, directory) {
    insist(Object.hasOwn(FOCUS, scope), 'unknown focused queue evidence case');
    const expected = focusedFiles(scope);
    const controls = ['job.sdn', 'queue.sdn', BUNDLE];
    const optional = 'linux-delegated-capacity.sdn';
    insist(statIfPresent(directory)?.isDirectory(), 'expected regular evidence directory');
    const allowed = new Set([...expected, ...controls, 'identity.sdn', optional]);
    const projected = fs.readdirSync(directory);
    insist(projected.every(name => allowed.has(name) && regular(path.join(directory, name))),
        'unexpected published queue projection inventory');

    // Hash stock file bytes even when the calling shell selects a dry host.
    // Use one reusable bounded buffer for large archived executables.
    const buffer = Buffer.alloc(1024 * 1024);
    function digest(filename) {
        const input = fs.openSync(filename, 'r');
        const hash = createHash('sha256');
        try {
            insist(fs.fstatSync(input).isFile(), 'expected regular queue evidence file: ' + filename);
            let size;
            while ((size = fs.readSync(input, buffer, 0, buffer.length, null)) !== 0) {
                hash.update(buffer.subarray(0, size));
            }
            return hash.digest('hex');
        } finally {
            fs.closeSync(input);
        }
    }
    const controlPaths = controls.map(name => path.join(directory, name));
    const hashes = controlPaths.map(digest);
    const capacity = path.join(directory, optional);
    function capacityDigest() {
        const entry = statIfPresent(capacity);
        if (!entry) return '-';
        insist(entry.isFile(), 'expected regular delegated capacity policy');
        return digest(capacity);
    }
    const policyHash = capacityDigest();
    const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'typed-queue-projection.'));
    try {
        unpackEvidence(controlPaths[2], expected, scratch, (name, extracted) => {
            const sidecar = path.join(directory, name);
            insist(regular(sidecar) && digest(sidecar) === digest(extracted),
                'published queue evidence differs from archive: ' + name);
            fs.unlinkSync(extracted);
        });
        insist(equalLines(controlPaths.map(digest), hashes), 'queue evidence controls changed during projection check');
        insist(capacityDigest() === policyHash, 'delegated capacity policy changed during projection check');
        return [...hashes, policyHash];
    } finally {
        for (const name of expected) {
            const filename = path.join(scratch, name);
            if (statIfPresent(filename)) fs.unlinkSync(filename);
        }
        fs.rmdirSync(scratch);
    }
}
function workload(fixture, scope) {
    const source = fixture.replace(/\r\n/g, '\n');
    const sourceLines = lines(source);
    const count = value => sourceLines.filter(line => line === value).length;
    insist(count(CALL) === 1 && source.split('typed_queue.entered').length === 2, 'queue fixture changed');
    if (scope === 'local') {
        let edited = source;
        for (const [name, from, to] of [['QueueId', 'qid', 'qdepth'], ['QueueDepth', 'qdepth', 'qid']]) {
            const declaration = 'pub unit ' + name + ': i64 as ';
            insist(count(declaration + from) === 1, 'missing ' + name + ' suffix declaration');
            edited = edited.replace(declaration + from, declaration + to);
        }
        return { original: source, edited, location: (sourceLines.indexOf(CALL) + 1) + ':' + (CALL.indexOf('(') + 2) };
    }
    insist(scope === IMPORTED, 'unknown queue case');
    const main = 'fn main():\n';
    const start = source.indexOf(main);
    const provider = source.slice(0, start);
    const signature = 'pub fn configure_queue(id: QueueId, depth: QueueDepth):';
    insist(start >= 0 && source.slice(start + main.length).trimEnd() === CALL
        && provider.split(signature).length === 2, 'queue API fixture changed');
    const call = CALL.replace('7_qid, 64_qdepth', 'QueueId(value: 7), QueueDepth(value: 64)');
    const importer = 'use queue_api.{QueueId, QueueDepth, configure_queue}\n\n' + main + call + '\n';
    return {
        original: provider,
        edited: provider.replace(signature, signature.replace('id: QueueId', 'id: QueueDepth')),
        location: (lines(importer).indexOf(call) + 1) + ':' + (call.indexOf('(') + 2),
        importer,
    };
}
function receipt(log, source, warm, minimum = 1, folder = 'queue') {
    const summaries = [...log.matchAll(/^\[file-workers\] (\d+) reused \/ (\d+) rebuilt \/ link=(reused|relinked)$/gm)];
    insist(summaries.length === 1, 'expected one file-worker summary');
    const [, hits, rebuilt, link] = summaries[0];
    if (warm) insist(Number(hits) >= minimum && rebuilt === '0' && link === 'reused', 'expected a warm restore');
    else insist(hits === '0' && Number(rebuilt) >= minimum && link === 'relinked', 'expected a cold build');

    let root = path.dirname(source);
    for (const part of folder.split('/')) root = path.dirname(root);
    const snapshot = new RegExp('^' + regexLiteral(forward(root))
        + '/build/scv/snapshots/scv-revision-v[12]-[0-9a-f]{64}/'
        + regexLiteral(folder + '/' + path.basename(source)) + '$');
    const rows = [...log.matchAll(/^\[file-worker-unit-reuse\] unit=(.+) action=(\w+) cache_key=([0-9a-f]{64})$/gm)]
        .filter(row => snapshot.test(row[1]));
    insist(rows.length === 1 && rows[0][2] === (warm ? 'reused' : 'recompiled'), 'expected queue source receipt');
    return [rows[0][1], rows[0][3]];
}
function identities(log, source, warm, scope) {
    if (scope !== IMPORTED) return receipt(log, source, warm);
    const client = receipt(log, source, warm, 2);
    const provider = receipt(log, path.join(path.dirname(source), PROVIDER), warm, 2);
    insist(path.dirname(client[0]) === path.dirname(provider[0]), 'different queue snapshots');
    return [client, provider];
}
function checkDiagnostic(log, location, scope) {
    const mismatch = scope === IMPORTED ? 'expected QueueDepth, found QueueId' : 'expected QueueId, found QueueDepth';
    const head = /^(?:\[file-worker\] first-error owner=\S+ )?(?:error: |\[ERROR\] \[compile\] )?\[typecheck\] (?:[^ \n]*[./\\])?typed_queue(?:\.spl)?: /.source;
    const error = new RegExp(head + regexLiteral(location)
        + ': type mismatch: ' + mismatch + '(?:\\|\\|\\|.*)?$', 'm');
    insist(error.test(log) && !log.includes('[file-workers]'), 'expected the first argument mismatch with no successful link verdict');
}
function checkRejection(status, log, location, exe, marker, scope) {
    insist(status === 1 && !statIfPresent(exe) && !statIfPresent(marker),
        'edited queue must exit 1 without an executable or function entry');
    checkDiagnostic(log, location, scope);
}
function isolateArtifactCache(root) {
    const native = path.join(root, '.builder-cache', 'native');
    const cache = path.join(native, 'warm-artifact-v2');
    const target = path.join(root, 'cold-warm-artifact-v2');
    const current = statIfPresent(cache);
    insist(fs.realpathSync(native) === native && !statIfPresent(target)
        && (!current || (current.isDirectory() && fs.realpathSync(cache) === cache)),
    'unexpected final-artifact cache location');
    if (current) fs.renameSync(cache, target);
}
function focusedGuard(stage, scope, ...args) {
    checked(['sh', GUARD, ...args, ...(scope === 'focused-api' ? ['--api'] : [])], {
        cwd: stage, stdio: 'inherit',
    });
}
function verifyFocused(bundle, scope, stage, out) {
    unpackEvidence(bundle, focusedFiles(scope), out);
    const read = name => fs.readFileSync(path.join(out, name), 'utf8');
    insist(read('status.log') === focusedStatus(scope), 'incorrect focused statuses');
    const work = read('work.path');
    insist(path.isAbsolute(work) && !work.split(/[\\/]/).includes('..'), 'invalid attempt path');
    for (const name of FOCUS[scope]) {
        const log = read(name + '.compile.log').replace(/\r\n/g, '\n');
        insist(!log.includes('exact final artifact restored')
            && /^\[file-worker\] workers=[1-9][0-9]* hir_ledger=/m.test(log), name + ': missing file worker');
        if (positive(name)) {
            insist(!log.includes('[file-worker] aggregate failure'), name + ': contradictory link verdict');
            const folder = 'queue/' + name;
            const source = path.join(work, folder, name + '.spl');
            // Direct, re-exported and generic calls all use the firmware implementation.
            const firmware = ['nvme_queue_config_valid', 'queue_exports_valid', 'queue_generic_valid'].includes(name);
            const providers = name === 'queue_scope_valid' ? SCOPE_PROVIDERS
                : firmware ? ['nvme_queue_config'] : [];
            const minimum = 1 + providers.length;
            const [entry] = receipt(log, source, false, minimum, folder);
            for (const provider of providers) {
                const [unit] = receipt(log, path.join(work, folder, provider + '.spl'), false, minimum, folder);
                insist(path.dirname(unit) === path.dirname(entry), name + ': providers came from different snapshots');
            }
            insist(fs.statSync(path.join(out, name + '.exe')).size > 0
                && read(name + '.entered') === 'entered'
                && equalLines(lines(read(name + '.run.log')), ['queue 7 64']), name + ': invalid positive control');
        } else {
            const failures = log.split('\n').filter(line => line.startsWith('[file-worker] aggregate failure'));
            // focusedStatus already requires compile exit=1. The pool must
            // report the same exit for a module failure with no blocker.
            const rejectedModule = /^\[file-worker\] aggregate failure exit=1 failed_modules=[1-9][0-9]* blocked=; link blocked(?![\s\S])/;
            insist(!log.includes('[file-workers]') && failures.length === 1 && rejectedModule.test(failures[0]),
                name + ': expected one native module rejection with no infrastructure blocker');
        }
    }
    focusedGuard(stage, scope, '--audit', forward(out));
}
function verifyBundle(bundle, fixture, scope) {
    const { original, edited, location, importer } = workload(fixture, scope);
    const positives = ['cold', 'warm', 'restored'];
    const expected = ['source.path', 'original.spl', 'edited.spl', 'status.log', 'edited.log'];
    if (importer) for (const phase of PHASES) expected.push(phase + '.entry.spl');
    for (const name of positives) for (const suffix of ['.log', '-run.log', '.entered']) expected.push(name + suffix);
    const scratch = fs.mkdtempSync(path.join(path.dirname(bundle), 'queue-verify.'));
    try {
        unpackEvidence(bundle, expected, scratch);
        const read = name => fs.readFileSync(path.join(scratch, name), 'utf8').replace(/\r\n/g, '\n');
        insist(equalLines(lines(read('status.log')), [
            'cold 0', 'cold-run 0', 'warm 0', 'warm-run 0', 'edited 1', 'restored 0', 'restored-run 0',
        ]), 'missing queue revision or unexpected exit');
        insist(read('original.spl') === original && read('edited.spl') === edited, 'wrong source revisions');
        if (importer) {
            for (const phase of PHASES) {
                insist(fs.readFileSync(path.join(scratch, phase + '.entry.spl')).equals(Buffer.from(importer)),
                    'published importer changed');
            }
        }
        const source = read('source.path');
        insist(path.isAbsolute(source) && path.basename(source) === 'typed_queue.spl'
            && path.basename(path.dirname(source)) === 'queue', 'unexpected queue source identity');
        insist(JSON.stringify(identities(read('cold.log'), source, false, scope)) ===
            JSON.stringify(identities(read('warm.log'), source, true, scope)), 'published unit identity changed');
        checkDiagnostic(read('edited.log'), location, scope);
        for (const name of positives) {
            insist(read(name + '.log').trim() && equalLines(lines(read(name + '-run.log')), ['queue 7 64'])
                && read(name + '.entered') === 'entered', 'missing positive control');
        }
    } finally {
        for (const name of expected) { const filename = path.join(scratch, name); if (statIfPresent(filename)) fs.unlinkSync(filename); }
        fs.rmdirSync(scratch);
    }
}

function nativeContext(root) {
    const native = path.join(root, '.builder-cache', 'native');
    insist(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR
        && path.resolve(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR) === native,
    'expected the private BuildRunner native cache');
    const compiler = path.join(root, CLI);
    insist(regular(compiler), 'expected regular staged compiler');
    fs.chmodSync(compiler, fs.statSync(compiler).mode | 0o100);
    const env = {
        ...process.env, SIMPLE_BINARY: compiler, SIMPLE_BIN: compiler,
        SIMPLE_LIB: path.join(root, 'src'), SIMPLE_TYPECHECK_PROFILE: 'critical',
        SIMPLE_NO_STUB_FALLBACK: '1', SIMPLE_NO_BOOTSTRAP_DELEGATE: '1',
        SIMPLE_USER_STORAGE_ROOT: path.join(root, '.builder-cache', 'user'),
        SIMPLE_FILE_WORKERS: '1', SIMPLE_CACHE: path.join(root, '.builder-cache', 'machine'),
        SIMPLE_SCV_MODE: 'native',
    };
    const command = [compiler, 'native-build', '--refresh-source-authority', '--backend', 'llvm',
        '--threads', '1', '--runtime-bundle', 'core-c-bootstrap', '--runtime-path',
        path.join(root, 'runtime'), '--cache-dir', native, '--entry-closure', '--mode', 'one-binary'];
    return { native, compiler, env, command };
}
function focusedWorker(scope, root, context) {
    const { compiler, env: baseEnv, command: baseCommand, native } = context;
    const env = { ...baseEnv, SIMPLE_DIRECT_FAST_PATH: '0', SIMPLE_BOOTSTRAP_WHOLE_PROGRAM: '0',
        SIMPLE_NATIVE_BUILD_RUST: '0', SIMPLE_NATIVE_RUNTIME_BUNDLE: 'core-c-bootstrap' };
    for (const key of ['SIMPLE_HIR_SHARDING', 'SIMPLE_MIR_SHARDING', 'SIMPLE_NATIVE_BUILD_WORKER',
        'SIMPLE_ALLOW_PHASED_DEBUG_BUILD', 'SIMPLE_LINK_OBJECTS', 'SIMPLE_MIR_SHARD_LINK',
        'SIMPLE_PARSE_SHARD', 'SIMPLE_MIR_SHARD', 'SIMPLE_HIR_SHARD']) delete env[key];

    for (const name of FOCUS[scope]) {
        const cache = path.join(native, name);
        fs.mkdirSync(native, { recursive: true });
        fs.mkdirSync(cache);
        const privateEnv = { ...env, SIMPLE_NATIVE_BUILD_CACHE_DIR: cache, SIMPLE_CACHE: path.join(cache, 'machine'),
            SIMPLE_USER_STORAGE_ROOT: path.join(cache, 'user'), SIMPLE_FRONTEND_CACHE_DIR: path.join(cache, 'frontend'),
            SIMPLE_HIR_CACHE_DIR: path.join(cache, 'hir') };
        const command = [...baseCommand];
        command[command.indexOf('--cache-dir') + 1] = cache;
        const source = path.join(root, 'queue', name, name + '.spl');
        const exe = path.join(root, name + '.exe');
        const marker = path.join(root, name + '.entered');
        const before = fs.readFileSync(source);

        function absent() {
            insist(!statIfPresent(exe) && !statIfPresent(marker), name + ': unexpected executable or entry marker');
        }
        function invoke(phase, argv) {
            const log = path.join(root, name + '.' + phase + '.log');
            const error = phase === 'run' ? path.join(root, name + '.stderr') : log;
            const code = recordCommand(argv, root, privateEnv, log, error);
            fs.appendFileSync(path.join(root, 'status.log'), name + ' ' + phase + ' exit=' + code + '\n');
            insist(code === (positive(name) ? 0 : 1), name + ' ' + phase + ' exit=' + code);
        }
        absent();
        invoke('check', [compiler, 'check', 'queue/' + name + '/' + name + '.spl']);
        absent();
        invoke('compile', [...command, '--source', path.dirname(source), '--source',
            path.join(root, 'src', 'lib'), '--entry', source, '--output', exe]);
        if (positive(name)) {
            insist(regular(exe) && !statIfPresent(marker), name + ': invalid executable or premature entry');
            invoke('run', [exe]);
        } else absent();
        insist(fs.readFileSync(source).equals(before), name + ': input changed');
        fs.writeFileSync(path.join(root, path.basename(source)), before);
    }
    fs.writeFileSync(path.join(root, 'work.path'), forward(root));
    createArchive(path.join(root, BUNDLE), focusedFiles(scope), root);
}
function runWorker(scope = 'local', root = fs.realpathSync(process.cwd())) {
    const context = nativeContext(root);
    if (Object.hasOwn(FOCUS, scope)) {
        focusedWorker(scope, root, context);
        return;
    }
    const { env, command } = context;
    const source = path.join(root, 'queue', 'typed_queue.spl');
    fs.mkdirSync(path.dirname(source));
    const exe = path.join(root, 'queue.exe');
    const marker = path.join(root, 'typed_queue.entered');
    const { original, edited, location, importer } = workload(fs.readFileSync(path.join(root, FIXTURE), 'utf8'), scope);
    const mutable = importer ? path.join(path.dirname(source), PROVIDER) : source;
    if (importer) fs.writeFileSync(source, importer);
    command.push('--source', path.dirname(source), '--source', path.join(root, 'src/lib'),
        '--entry', source, '--output', exe);

    function invoke(name, argv) {
        const log = path.join(root, name + '.log');
        const code = recordCommand(argv, root, env, log);
        fs.appendFileSync(path.join(root, 'status.log'), name + ' ' + code + '\n');
        return { code, log: fs.readFileSync(log, 'utf8').replace(/\r\n/g, '\n') };
    }
    let identity;
    for (const phase of PHASES) {
        if (phase !== 'warm') fs.writeFileSync(mutable, phase === 'edited' ? edited : original);
        insist(!statIfPresent(exe) && !statIfPresent(marker), 'stale queue evidence');
        const { code, log } = invoke(phase, command);
        if (importer) {
            const entry = fs.readFileSync(source);
            insist(entry.equals(Buffer.from(importer)), 'importer changed during build');
            fs.writeFileSync(path.join(root, phase + '.entry.spl'), entry);
        }
        if (phase === 'edited') {
            checkRejection(code, log, location, exe, marker, scope);
            continue;
        }
        insist(code === 0 && regular(exe) && !statIfPresent(marker), phase + ' must build without entering configure_queue');
        if (phase === 'cold') {
            identity = identities(log, source, false, scope);
            isolateArtifactCache(root);
        }
        if (phase === 'warm') {
            insist(JSON.stringify(identities(log, source, true, scope)) === JSON.stringify(identity),
                'queue unit identity changed without an edit');
        }
        const run = invoke(phase + '-run', [exe]);
        insist(run.code === 0 && equalLines(lines(run.log), ['queue 7 64'])
            && fs.readFileSync(marker).equals(Buffer.from('entered')), phase + ' output or entry marker failed');
        fs.renameSync(exe, path.join(root, phase + '.exe'));
        fs.renameSync(marker, path.join(root, phase + '.entered'));
    }
    fs.writeFileSync(path.join(root, 'original.spl'), original);
    fs.writeFileSync(path.join(root, 'edited.spl'), edited);
    fs.writeFileSync(path.join(root, 'source.path'), forward(source));
    const evidence = ['original.spl', 'edited.spl', 'source.path', 'status.log', 'edited.log'];
    if (importer) for (const phase of PHASES) evidence.push(phase + '.entry.spl');
    for (const phase of ['cold', 'warm', 'restored']) {
        evidence.push(phase + '.log', phase + '-run.log', phase + '.entered');
    }
    createArchive(path.join(root, BUNDLE), evidence, root);
}

module.exports = {
    API_INPUTS, BUNDLE, CLI, FIXTURE, FOCUS, GUARD, IMPORTED, SCRIPT,
    checkDiagnostic, checkRejection, focusedGuard, focusedStatus, focusedFiles, identities,
    isolateArtifactCache, positive, receipt, runWorker, verifyBundle, verifyFocused, workload,
    createArchive, unpackEvidence, verifyProjection,
};

const gitVerifier = require('./git-input-verifier.cjs');
const EXTERNAL_HEADERS = [
    'examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry_impl.h',
    'examples/09_embedded/simple_os/arch/common/simpleos_reclaim_heap.h',
    'src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h',
    'src/compiler/70.backend/backend_plugin/abi/simple_llvm_ir_object_v1.h',
    'tools/counterpart/sdk/c/simple_counterpart_abi.h',
];

function* treeFiles(root) {
    for (const item of fs.readdirSync(root, { withFileTypes: true })) {
        const full = path.join(root, item.name);
        if (item.isDirectory()) yield* treeFiles(full);
        else if (item.isFile()) yield full;
        else insist(false, 'expected regular staged inventory path: ' + full);
    }
}

function queueSourcePath(name) {
    return name.startsWith('src/runtime/') || (name.startsWith('src/lib/') && name.endsWith('.spl'));
}
function runtimeIdentity(root) {
    const selected = new Map();
    const validExtensions = new Set(['.a', '.lib', '.o', '.obj', '.dll', '.so', '.dylib']);
    for (const filename of treeFiles(root)) {
        const name = forward(path.relative(root, filename));
        if (validExtensions.has(path.extname(filename)) || path.basename(filename) === 'hosted-runtime.env') {
            selected.set(name, gitVerifier.sha256File(filename));
        }
    }
    insist(selected.size > 0, 'hosted runtime inputs missing');
    const receiptFile = path.join(root, 'hosted-runtime.env');
    insist(regular(receiptFile), 'missing frozen hosted runtime receipt');
    const fields = {};
    for (const line of lines(fs.readFileSync(receiptFile, 'utf8'))) {
        const [key, value] = line.split(/=(.*)/s, 2);
        if (['schema', 'status', 'relative_path', 'sha256'].includes(key)) {
            insist(value !== undefined && !Object.hasOwn(fields, key), 'malformed hosted runtime receipt');
            fields[key] = value;
        }
    }
    const rel = fields.relative_path ?? '';
    insist(fields.schema === 'simple-bootstrap-hosted-runtime-authority-v1' && fields.status === 'frozen'
        && /^deps\/libspl_hosted_runtime[A-Za-z0-9_.-]*\.rlib$/.test(rel), 'invalid hosted runtime authority');
    const lib = path.join(root, rel);
    const siblings = fs.readdirSync(path.dirname(lib)).filter(name => /^libspl_hosted_runtime.*\.rlib$/.test(name));
    insist(statIfPresent(path.dirname(lib))?.isDirectory() && regular(lib)
        && equalLines(siblings, [path.basename(lib)]) && gitVerifier.sha256File(lib) === fields.sha256,
    'hosted runtime library mismatch');
    for (const name of selected.keys()) {
        if (['libsimple_native_all.a', 'simple_native_all.lib'].includes(path.basename(name).toLowerCase())) selected.delete(name);
    }
    insist(selected.get('hosted-runtime.env') === gitVerifier.sha256File(receiptFile), 'runtime receipt changed');
    selected.set(rel, fields.sha256);
    return selected;
}
// The parent selects these inputs once for both focused matrices. Reuse the
// staged inventory here so the pin covers exactly what the native worker gets.
function focusedManagerPin(args, runtime = runtimeIdentity(args.runtime), hashes = {
    runner_sha256: gitVerifier.sha256File(args.runner),
    manifest_writer_sha256: gitVerifier.sha256File(args.writer),
    template_sha256: gitVerifier.sha256File(args.template),
    node_sha256: gitVerifier.sha256File(process.execPath),
}) {
    const roles = [hashes.runner_sha256, hashes.manifest_writer_sha256, hashes.template_sha256,
        hashes.node_sha256, runtime.get('hosted-runtime.env')];
    const inventory = [...runtime.keys()].sort().map(name => [name, runtime.get(name)]);
    const digest = createHash('sha256').update(JSON.stringify([roles, args.memoryBytes, inventory])).digest('hex');
    return [...roles, digest].join(' ');
}
function writeSdn(filename, fields) {
    let text = '';
    for (const [key, value] of Object.entries(fields)) text += key + ': ' + JSON.stringify(value) + '\n';
    fs.writeFileSync(filename, text, { encoding: 'utf8', flag: 'wx' });
}
function managed(args) {
    const { case: scope, compiler, runner, writer, template, runtime: runtimeRoot } = args;
    const focused = Object.hasOwn(FOCUS, scope);
    const producer = fs.realpathSync(process.execPath);
    const source = fs.realpathSync(process.cwd());
    insist(/^[0-9a-f]{40}$/.test(args.sourceCommit ?? '') && /^[0-9a-f]{64}$/.test(args.compilerSha256 ?? ''),
        'missing or invalid admitted source or compiler identity');
    const inputs = { compiler, runner, manifest_writer: writer, template, node: producer, script: SCRIPT, fixture: FIXTURE, git_input_verifier: 'scripts/check/git-input-verifier.cjs' };
    if (focused) {
        insist(args.resultsRoot && statIfPresent(args.resultsRoot)?.isDirectory(), 'expected existing focused results root');
        inputs.guard = GUARD;
    }
    const git = gitVerifier.resolveExecutable('git');
    const gitSha256 = gitVerifier.sha256File(git);
    const roots = args['linux-delegated-cgroup'];
    let capacity;
    if (roots !== undefined) {
        // The policy helper belongs to the manager checkout, never to the worker inventory.
        gitVerifier.verifyGitInputs({
            checkout: source, revision: args.sourceCommit, inventory: [SCRIPT, inputs.git_input_verifier, CAPACITY_HELPER],
            git, gitSha256, requireHead: true,
        });
        inputs.capacity_helper = path.join(source, CAPACITY_HELPER);
    }
    const hashes = {};
    for (const [name, filename] of Object.entries(inputs)) hashes[name + '_sha256'] = gitVerifier.sha256File(filename);
    if (roots !== undefined) capacity = require(inputs.capacity_helper).delegatedCapacity(roots);
    insist(hashes.compiler_sha256 === args.compilerSha256, 'wrong admitted compiler');
    const runtime = runtimeIdentity(runtimeRoot);
    if (focused) {
        const pin = focusedManagerPin(args, runtime, hashes);
        insist(args.managerPin === undefined || pin === args.managerPin, 'focused queue manager inputs changed');
        hashes.manager_inputs_sha256 = pin.split(' ').at(-1);
    }
    fs.mkdirSync('build', { recursive: true });
    const lane = fs.realpathSync(fs.mkdtempSync(path.join('build', 'queue-incremental.')));
    console.log('Queue evidence at ' + lane);
    const stage = path.join(lane, 'source');
    const state = path.join(lane, 'state');
    const output = path.join(lane, 'published');
    for (const root of [stage, state, output]) {
        fs.mkdirSync(root, { mode: 0o700 });
        fs.chmodSync(root, 0o700);
    }
    function stageFile(filename, relative) {
        const dest = path.join(stage, relative);
        fs.mkdirSync(path.dirname(dest), { recursive: true });
        fs.copyFileSync(filename, dest, fs.constants.COPYFILE_EXCL);
    }
    insist(regular('src/lib/io_runtime.spl'), 'missing standard library');
    const sources = [...treeFiles('src/lib'), ...treeFiles('src/runtime')].map(forward).filter(queueSourcePath);
    for (const filename of [SCRIPT, FIXTURE, inputs.git_input_verifier, ...EXTERNAL_HEADERS, ...sources]) {
        stageFile(filename, filename);
    }
    if (focused) {
        for (const filename of [GUARD, ...(scope === 'focused-api' ? API_INPUTS : [])]) {
            stageFile(filename, filename);
        }
    }
    const inventory = [...treeFiles(stage)].map(filename => forward(path.relative(stage, filename)));
    gitVerifier.verifyGitInputs({
        checkout: source, revision: args.sourceCommit, stage, inventory, git, gitSha256, requireHead: true,
        requiredPath: queueSourcePath,
    });
    if (focused) focusedGuard(stage, scope, '--prepare');
    stageFile(compiler, CLI);
    for (const [name, relative] of [['compiler', CLI], ['script', SCRIPT], ['fixture', FIXTURE]]) {
        insist(gitVerifier.sha256File(path.join(stage, relative)) === hashes[name + '_sha256'],
            name + ' changed during staging');
    }
    for (const [name, digest] of runtime) {
        stageFile(path.join(runtimeRoot, name), path.join('runtime', name));
        insist(gitVerifier.sha256File(path.join(stage, 'runtime', name)) === digest, 'runtime changed during staging');
    }
    const paths = [...treeFiles(stage)].map(filename => forward(path.relative(stage, filename)));
    paths.sort((a, b) => a.toLowerCase() < b.toLowerCase() ? -1 : a.toLowerCase() > b.toLowerCase() ? 1 : 0);
    insist(new Set(paths.map(name => name.toLowerCase())).size === paths.length, 'ambiguous staged path');
    fs.writeFileSync(path.join(stage, 'inputs.txt'), paths.join('\n') + '\n', { flag: 'wx' });
    fs.writeFileSync(path.join(stage, 'links.txt'), '', { flag: 'wx' });
    const manifest = path.join(lane, 'job.sdn');
    const workerArgs = scope === 'local' ? [] : ['--case', scope];
    checked([writer, '--job-from-inventory', template, producer, stage, 'queue', 'incremental', BUNDLE, 'inputs.txt',
        '--memory-limit-bytes', args.memoryBytes, '--links-inventory', 'links.txt', '--work-timeout-ms', '3600000',
        '--manifest', manifest, '--', SCRIPT, '--worker', ...workerArgs], { stdio: 'inherit' });
    inputs.manifest = manifest;
    hashes.manifest_sha256 = gitVerifier.sha256File(manifest);
    const options = ['--manifest', manifest, '--state', state, '--source-root', stage, '--output-root', output];
    if (capacity) options.push(...capacity.options);
    checked([runner, 'run', ...options], { stdio: 'inherit' });
    const result = checked([runner, 'verify', ...options], { encoding: 'utf8' });
    insist(lines(result.stdout).includes('builder: verified tasks=1'), 'manager has not verified the queue job');
    const receiptName = path.join(state, 'receipts', 'queue.sdn');
    const bundle = path.join(output, BUNDLE);
    const record = lines(fs.readFileSync(receiptName, 'utf8'));
    insist(record.length === 13 && equalLines(record.slice(0, 2), ['SIMPLE-BUILD-RESULT-1', 'queue'])
        && equalLines(record.slice(5, 7), ['OK', '0'])
        && equalLines(record.slice(10), ['1', BUNDLE, gitVerifier.sha256File(bundle)]),
    'published evidence does not match the queue job receipt');
    let published = lane;
    if (focused) {
        published = fs.realpathSync(fs.mkdtempSync(path.join(args.resultsRoot, 'typed-queue.')));
        verifyFocused(bundle, scope, stage, published);
        for (const file of [manifest, receiptName, bundle]) {
            fs.copyFileSync(file, path.join(published, path.basename(file)), fs.constants.COPYFILE_EXCL);
        }
    } else verifyBundle(bundle, fs.readFileSync(FIXTURE, 'utf8'), scope);
    for (const [name, filename] of Object.entries(inputs)) {
        insist(gitVerifier.sha256File(filename) === hashes[name + '_sha256'], name + ' changed during execution');
    }
    if (focused) {
        insist(gitVerifier.sha256File(path.join(published, BUNDLE)) === record[12]
            && gitVerifier.sha256File(path.join(published, 'job.sdn')) === hashes.manifest_sha256
            && gitVerifier.sha256File(path.join(published, 'queue.sdn')) === gitVerifier.sha256File(receiptName),
        'published queue evidence changed during projection');
        if (capacity) Object.assign(hashes, capacity.receipt(state, hashes.manifest_sha256, published));
        writeSdn(path.join(published, 'identity.sdn'), {
            format: 'typed-queue-focused-v1', case: scope, hosted_receipt_sha256: runtime.get('hosted-runtime.env'),
            mode: 'file-to-object', backend: 'llvm', status: 'PASS', source_commit: args.sourceCommit,
            executed_count: FOCUS[scope].length, ...hashes,
            bundle_sha256: record[12], receipt_sha256: gitVerifier.sha256File(path.join(published, 'queue.sdn')),
        });
        console.log('Typed queue evidence: ' + published);
        console.log(scope === 'focused-local' ? 'PASS typed queue semantic check and native LLVM execution'
            : 'PASS NVMe queue constructors, command bounds, imports and re-exports');
    } else {
        if (capacity) Object.assign(hashes, capacity.receipt(state, hashes.manifest_sha256),
            { capacity_source_commit: args.sourceCommit });
        writeSdn(path.join(lane, 'identity.sdn'), {
            format: 'typed-queue-incremental-v1', ...(scope === IMPORTED ? { case: scope } : {}),
            source_commit: args.sourceCommit, hosted_receipt_sha256: runtime.get('hosted-runtime.env'),
            ...hashes, bundle_sha256: record[12], receipt_sha256: gitVerifier.sha256File(receiptName),
        });
        console.log('PASS managed incremental typed queue' + (scope === IMPORTED ? ' imported-api' : ''));
    }
}

function main(argv) {
    if (argv[0] === '--verify-projection') {
        insist(argv.length === 3, 'usage: --verify-projection CASE DIRECTORY');
        console.log(verifyProjection(argv[1], argv[2]).join(' '));
        return;
    }
    const { parseArgs } = require('node:util');
    const worker = argv[0] === '--worker';
    const options = { case: { type: 'string', default: 'local' } };
    if (!worker) {
        options['linux-delegated-cgroup'] = { type: 'string', multiple: true };
        for (const name of ['compiler', 'runner', 'writer', 'template', 'runtime', 'memory-bytes',
            'compiler-sha256', 'source-commit', 'results-root']) options[name] = { type: 'string' };
    }
    const args = parseArgs({ args: worker ? argv.slice(1) : argv, options }).values;
    const scope = args.case;
    insist(['local', IMPORTED, ...Object.keys(FOCUS)].includes(scope), 'unknown queue case');
    if (worker) {
        runWorker(scope);
        return;
    }
    for (const name of ['compiler', 'runner', 'writer', 'template', 'runtime']) {
        insist(args[name], 'missing --' + name);
        args[name] = fs.realpathSync(args[name]);
    }
    insist(/^[1-9][0-9]*$/.test(args['memory-bytes'] ?? ''), 'expected positive --memory-bytes');
    args.memoryBytes = args['memory-bytes'];
    args.compilerSha256 = args['compiler-sha256'];
    args.sourceCommit = args['source-commit'];
    if (Object.hasOwn(FOCUS, scope)) {
        args.resultsRoot = args['results-root'] ? path.resolve(args['results-root']) : undefined;
        args.managerPin = process.env.TYPED_QUEUE_MANAGER_PIN;
        delete process.env.TYPED_QUEUE_MANAGER_PIN;
    }
    process.chdir(path.resolve(__dirname, '../..'));
    managed(args);
}

Object.assign(module.exports, { managed, runtimeIdentity, focusedManagerPin, queueSourcePath, EXTERNAL_HEADERS });
if (require.main === module) {
    try {
        main(process.argv.slice(2));
    } catch (error) {
        console.error(error.message);
        process.exitCode = 1;
    }
}
