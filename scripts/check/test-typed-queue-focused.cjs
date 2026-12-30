'use strict';

const assert = require('node:assert/strict');
const child = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');

const gate = require('./check-typed-queue-incremental.cjs');
const gitGate = require('./git-input-verifier.cjs');
const source = path.resolve(__dirname, '../..');
const git = gitGate.resolveExecutable('git');
const realSpawn = child.spawnSync.bind(child);

function gitFixture(root, ...args) {
    const result = realSpawn(git, ['-C', root, '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
        '-c', 'core.autocrlf=false', '-c', 'commit.gpgsign=false', ...args], {
        encoding: 'utf8', env: { ...gitGate.gitEnvironment(), GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: path.join(root, "unused-global.gitconfig") },
    });
    assert.equal(result.status, 0, result.stderr);
    return result.stdout.trim();
}
function commit(root) {
    gitFixture(root, 'add', '-f', '.');
    gitFixture(root, 'commit', '-qm', 'Synthetic queue inputs');
    return gitFixture(root, 'rev-parse', 'HEAD');
}
function sandbox(t, action) {
    t.mock.method(console, 'log', () => {});
    const temp = fs.realpathSync(os.tmpdir());
    const directory = fs.realpathSync(fs.mkdtempSync(path.join(temp, 'typed-queue-oracle.')));
    const previous = process.cwd();
    t.after(() => {
        assert.equal(path.dirname(directory), temp);
        assert.match(path.basename(directory), /^typed-queue-oracle\./);
        fs.rmSync(directory, { recursive: true, force: true });
    });
    try {
        return action(directory);
    } finally {
        process.chdir(previous);
    }
}
function localWrite(root, name, text = '') {
    const file = path.join(root, name);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, text);
    return file;
}
function copySource(root, name) {
    fs.mkdirSync(path.dirname(path.join(root, name)), { recursive: true });
    fs.copyFileSync(path.join(source, name), path.join(root, name));
}
function compileSimulator(scope, argv, options, compiled) {
    const root = options.cwd;
    const output = options.stdio[1];
    const log = text => fs.writeSync(output, text + '\n');
    assert.equal(options.env.SIMPLE_NO_STUB_FALLBACK, '1');
    assert.equal(options.env.SIMPLE_FILE_WORKERS, '1');
    if (argv.length === 1) {
        const name = path.basename(argv[0], '.exe');
        assert.equal(gate.positive(name), true);
        localWrite(root, name + '.entered', 'entered');
        log('queue 7 64');
        return { status: 0 };
    }
    const check = argv[1] === 'check';
    const sourceFile = check ? path.join(root, argv[2]) : argv[argv.indexOf('--entry') + 1];
    const rel = path.relative(root, sourceFile).split(path.sep).join('/');
    const name = path.basename(sourceFile, '.spl');
    const snapshot = [root.split(path.sep).join('/'), 'build/scv/snapshots',
        'scv-revision-v2-' + 'c'.repeat(64), rel].join('/');
    const source = fs.readFileSync(sourceFile, 'utf8');
    assert.ok(source.includes('"' + name + '.entered"'));
    const generic = name.startsWith('queue_generic_');
    if (scope === 'focused-api') {
        const providers = name.startsWith('queue_scope_')
            ? ['queue_scope_submission.spl', 'queue_scope_completion.spl']
            : generic ? ['nvme_queue_config.spl'] : ['queue_exports.spl', 'nvme_queue_config.spl'];
        for (const selected of providers) {
            assert.equal(fs.statSync(path.join(path.dirname(sourceFile), selected)).isFile(), true);
        }
        if (generic) {
            const args = { queue_generic_valid: 'id, depth', queue_generic_swapped: 'depth, id', queue_generic_raw: '7, depth' };
            assert.ok(source.includes('use nvme_queue_config.{QueueId, QueueDepth, QueueConfig, configure_queue}'));
            assert.ok(source.includes('    val id = apply_first([original.id], \\item: item)'));
            assert.ok(source.includes('    val depth = apply_first([original.depth], \\item: item)'));
            assert.equal(source.split('\n')[12], '    val config = configure_queue(' + args[name] + ')');
        }
    }
    const cache = path.join(root, '.builder-cache', 'native', name);
    assert.equal(options.env.SIMPLE_NATIVE_BUILD_CACHE_DIR, cache);
    assert.equal(options.env.SIMPLE_CACHE, path.join(cache, 'machine'));
    assert.equal(options.env.SIMPLE_USER_STORAGE_ROOT, path.join(cache, 'user'));
    if (check) {
        assert.equal(fs.existsSync(path.join(cache, 'simulated-prior-case')), false);
        localWrite(cache, 'simulated-prior-case', name);
    }
    if (!check) {
        assert.deepEqual(argv.slice(1, 5), ['native-build', '--refresh-source-authority', '--backend', 'llvm']);
        assert.equal(argv.includes('--entry-closure'), true);
        assert.equal(argv[argv.indexOf('--source') + 1], path.dirname(sourceFile));
        assert.equal(argv.at(-1), path.join(root, name + '.exe'));
        assert.deepEqual(fs.readdirSync(path.dirname(sourceFile)).filter(file => gate.FOCUS[scope].includes(path.basename(file, '.spl'))),
            [name + '.spl']);
        log('[file-worker] workers=1 hir_ledger=hir mir_ledger=mir');
        compiled.push(name);
    }
    if (gate.positive(name)) {
        if (check) log('Semantic check passed with complete syntax and semantic coverage (1 file(s))');
        else {
            fs.writeFileSync(argv.at(-1), 'synthetic');
            const providers = name === 'queue_scope_valid' ? ['queue_scope_submission', 'queue_scope_completion']
                : scope === 'focused-api' ? ['nvme_queue_config'] : [];
            log('[file-workers] 0 reused / ' + (1 + providers.length) + ' rebuilt / link=relinked');
            log('[file-worker-unit-reuse] unit=' + snapshot + ' action=recompiled cache_key=' + 'a'.repeat(64));
            for (const provider of providers) {
                const unit = snapshot.slice(0, -name.length - '.spl'.length) + provider + '.spl';
                log('[file-worker-unit-reuse] unit=' + unit + ' action=recompiled cache_key=' + 'b'.repeat(64));
            }
        }
        return { status: 0 };
    }
    const suffixCase = /^(sibling|queue_exports)_(qid|qdepth)$/.exec(name);
    if (suffixCase) {
        const [, route, suffix] = suffixCase;
        const owner = route === 'sibling' ? 'nvme_queue_config' : 'queue_exports';
        assert.ok(source.includes('use ' + owner + '.{QueueId, QueueDepth, QueueConfig, configure_queue, queue_create_cq_cmd}'));
        const argumentsText = suffix === 'qid' ? '7_qid, QueueDepth(value: 64)' : 'QueueId(value: 7), 64_qdepth';
        assert.ok(source.includes('    val config = configure_queue(' + argumentsText + ')'));
        const at = suffix === 'qid' ? '20:34' : '20:53';
        const message = 'unresolved type: ' + suffix;
        log(check ? rel + ':0:0: error[E1011]: ' + message
            : '[hir-fatal] HIR lowering error in ' + name + ' (' + snapshot + ':' + at + '): ' + message);
    } else {
        const crossScope = name === 'queue_scope_swapped';
        const at = crossScope ? '15:21' : generic ? '13:34' : scope === 'focused-api' ? '20:34' : '13:21';
        const found = crossScope ? 'CompletionId' : name.endsWith('raw') ? 'i64' : 'QueueDepth';
        const message = 'type mismatch: expected QueueId, found ' + found;
        log(check ? rel + ':' + at + ': error[E1003]: ' + message
            : '[file-worker] first-error owner=w [typecheck] queue.' + name + ': ' + at + ': ' + message);
    }
    if (!check) {
        const report = '[file-worker] aggregate failure exit=1 failed_modules=1 blocked=; link blocked';
        log(name === 'sibling_qdepth' ? report + '\r' : report);
    }
    return { status: 1 };
}
const capacityHelper = 'scripts/check/linux-delegated-capacity.cjs';
const policyFile = 'linux-delegated-capacity.sdn';
const delegatedOption = '--linux-delegated-cgroup';

function focused(t, scope, delegated = false) {
    sandbox(t, root => {
        for (const name of [gate.SCRIPT, gate.GUARD, gate.FIXTURE, 'scripts/check/git-input-verifier.cjs', ...gate.API_INPUTS]) {
            copySource(root, name);
        }
        if (delegated) copySource(root, capacityHelper);
        const sourceInputs = ['examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry_impl.h',
            'examples/09_embedded/simple_os/arch/common/simpleos_reclaim_heap.h',
            'src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h',
            'src/compiler/70.backend/backend_plugin/abi/simple_llvm_ir_object_v1.h',
            'tools/counterpart/sdk/c/simple_counterpart_abi.h', 'src/lib/io_runtime.spl', 'src/runtime/core.c'];
        const toolFiles = ['compiler.bin', 'runner', 'writer', 'template', 'runtime/core.a',
            'runtime/libsimple_native_all.a'];
        for (const name of [...sourceInputs, ...toolFiles]) localWrite(root, name);
        const hosted = localWrite(root, 'runtime/deps/libspl_hosted_runtime.rlib', 'runtime');
        localWrite(root, 'runtime/hosted-runtime.env',
            'schema=simple-bootstrap-hosted-runtime-authority-v1\nstatus=frozen\n'
            + 'relative_path=deps/libspl_hosted_runtime.rlib\nsha256=' + gitGate.sha256File(hosted) + '\n');
        const results = path.join(root, 'results');
        fs.mkdirSync(results);
        gitFixture(root, 'init', '-q', '--object-format=sha1');
        const revision = commit(root);
        const args = {
            case: scope, resultsRoot: results, sourceCommit: revision, compiler: path.join(root, 'compiler.bin'),
            runner: path.join(root, 'runner'), writer: path.join(root, 'writer'), template: path.join(root, 'template'),
            runtime: path.join(root, 'runtime'), memoryBytes: '1024',
        };
        args.compilerSha256 = gitGate.sha256File(args.compiler);
        const delegation = path.join(root, 'fixture 30%');
        args.managerPin = gate.focusedManagerPin(args);
        if (delegated) {
            fs.mkdirSync(delegation);
            args['linux-delegated-cgroup'] = [delegation];
        }
        let stage;
        const compiled = [];
        const stagedCommands = [];
        const mock = t.mock.method(child, 'spawnSync', (command, argv, options) => {
            if (command === args.writer) {
                stage = argv[3];
                assert.ok(!argv.includes(delegatedOption) && !argv.includes(delegation));
                assert.ok(!fs.existsSync(path.join(stage, capacityHelper)));
                assert.equal(fs.statSync(path.join(stage, 'runtime/deps/libspl_hosted_runtime.rlib')).isFile(), true);
                assert.equal(fs.existsSync(path.join(stage, 'runtime/libsimple_native_all.a')), false);
                assert.deepEqual(argv.slice(-4), [gate.SCRIPT, '--worker', '--case', scope]);
                const listing = fs.readFileSync(path.join(stage, 'inputs.txt'), 'utf8');
                assert.ok(listing.includes('queue/' + gate.FOCUS[scope][0] + '/'));
                fs.writeFileSync(argv[argv.indexOf('--manifest') + 1], 'job');
                stagedCommands.push('writer');
                return { status: 0 };
            }
            if (command === args.runner) {
                assert.deepEqual(argv.slice(9), delegated ? [delegatedOption, delegation] : []);
            }
            if (command === args.runner && argv[0] === 'run') {
                const worker = path.join(root, 'worker');
                fs.cpSync(stage, worker, { recursive: true });
                const old = process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR;
                process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR = path.join(worker, '.builder-cache', 'native');
                try {
                    gate.runWorker(scope, worker);
                } finally {
                    if (old === undefined) delete process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR;
                    else process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR = old;
                }
                const product = path.join(argv[argv.indexOf('--output-root') + 1], gate.BUNDLE);
                fs.copyFileSync(path.join(worker, gate.BUNDLE), product);
                const record = argv[argv.indexOf('--state') + 1];
                if (delegated) localWrite(record, policyFile, 'SIMPLE-LINUX-DELEGATED-RUN-2\n'
                    + gitGate.sha256File(argv[2]) + '\n' + delegation.replace('%', '%25') + '\n');
                localWrite(record, 'receipts/queue.sdn', 'SIMPLE-BUILD-RESULT-1\nqueue\n1\nidentity\nlocal\nOK\n0\n0\n0\n0\n1\n'
                    + gate.BUNDLE + '\n' + gitGate.sha256File(product) + '\n');
                stagedCommands.push('run');
                return { status: 0 };
            }
            if (command === args.runner) {
                assert.equal(argv[0], 'verify');
                stagedCommands.push('verify');
                return { status: 0, stdout: 'builder: verified tasks=1\n' };
            }
            if (command.startsWith(path.join(root, 'worker') + path.sep)
                && [gate.CLI, ...gate.FOCUS[scope].map(name => name + '.exe')].includes(path.basename(command))) {
                return compileSimulator(scope, [command, ...argv], options, compiled);
            }
            return realSpawn(command, argv, options);
        });
        process.chdir(root);
        try {
            gate.managed(args);
            if (scope === 'focused-local' && !delegated) {
                // A replacement between the two matrices must fail before
                // another manifest writer or runner can see the new inputs.
                const api = { ...args, case: 'focused-api' };
                const refused = /focused queue manager inputs changed/;
                for (const name of ['runner', 'writer', 'template', 'runtime/core.a']) {
                    localWrite(root, name, 'replacement');
                    assert.throws(() => gate.managed(api), refused);
                    localWrite(root, name);
                }
                const extra = localWrite(root, 'runtime/extra.o');
                assert.throws(() => gate.managed(api), refused);
                fs.unlinkSync(extra);
                assert.throws(() => gate.managed({ ...api, memoryBytes: '2048' }), refused);
                assert.throws(() => gate.managed({ ...api, managerPin: '' }), refused);
                assert.equal(fs.readdirSync(results).length, 1);
                assert.equal(gate.focusedManagerPin(api), args.managerPin);
            }
        } finally {
            mock.mock.restore();
        }
        assert.deepEqual(compiled, gate.FOCUS[scope]);
        assert.deepEqual(stagedCommands, ['writer', 'run', 'verify']);
        const [evidence] = fs.readdirSync(results).map(folder => path.join(results, folder));
        const identity = fs.readFileSync(path.join(evidence, 'identity.sdn'), 'utf8');
        assert.ok(identity.includes('manager_inputs_sha256: "' + args.managerPin.split(' ').at(-1) + '"'));
        if (delegated) {
            assert.ok(identity.includes('linux_delegated_capacity_sha256: "' + gitGate.sha256File(path.join(evidence, policyFile)) + '"'));
            assert.ok(identity.includes('capacity_helper_sha256: "' + gitGate.sha256File(capacityHelper) + '"'));
        } else {
            assert.ok(!fs.existsSync(path.join(evidence, policyFile)) && !identity.includes('capacity_'));
        }
        assert.ok(identity.includes('case: "' + scope + '"'));
        assert.ok(identity.includes('mode: "file-to-object"'));
        assert.ok(identity.includes('executed_count: ' + compiled.length));
        for (const name of ['job.sdn', 'queue.sdn', gate.BUNDLE]) assert.equal(fs.statSync(path.join(evidence, name)).isFile(), true);
        if (scope === 'focused-local') return;

        const expected = gate.focusedFiles(scope);
        const good = 'queue_exports_valid.compile.log';
        const direct = 'nvme_queue_config_valid.compile.log';
        const exportedLog = fs.readFileSync(path.join(evidence, good), 'utf8');
        const generic = 'queue_generic_valid.compile.log';
        const genericLog = fs.readFileSync(path.join(evidence, generic), 'utf8');
        const bad = 'sibling_qdepth.compile.log';
        const badLog = fs.readFileSync(path.join(evidence, bad), 'utf8');
        const expectedRejection = /expected one native module rejection with no infrastructure blocker/;
        const reExport = 'queue_exports_qdepth.compile.log';
        const mutations = [
            ['sibling_qid.exe', ''], ['sibling_qdepth.entered', 'entered'],
            ['queue_exports_qid.entered', 'entered'],
            [reExport, fs.readFileSync(path.join(evidence, reExport), 'utf8').replace('20:53', '20:34')],
            [good, exportedLog.replace('worker-unit-reuse', 'other')],
            [direct, fs.readFileSync(path.join(evidence, direct), 'utf8')
                .split('\n').filter(line => !line.includes('/nvme_queue_config.spl')).join('\n'), /expected queue source receipt/],
            [good, exportedLog.replace('c'.repeat(64) + '/queue/queue_exports_valid/nvme_queue_config.spl',
                'd'.repeat(64) + '/queue/queue_exports_valid/nvme_queue_config.spl'), /providers came from different snapshots/],
            [bad, badLog.replace('link blocked', 'linked'), expectedRejection],
            [bad, badLog.replace('failed_modules=1', 'failed_modules=0'), expectedRejection],
            [bad, badLog.replace('blocked=;',
                'blocked=incomplete worker or ledger publication: owner=w exit=1 claimed=1 sealed=1 finished=false;'),
            expectedRejection],
            [bad, badLog.replace('aggregate failure exit=1', 'aggregate failure exit=2'), expectedRejection],
            [bad, badLog + badLog, expectedRejection],
            [bad, badLog.replace('20:53', '20:34')],
            ['status.log', fs.readFileSync(path.join(evidence, 'status.log'), 'utf8').replace('exit=1', 'exit=0')],
            ['queue_scope_valid.compile.log', fs.readFileSync(path.join(evidence, 'queue_scope_valid.compile.log'), 'utf8')
                .split('\n').filter(line => !line.includes('queue_scope_completion.spl')).join('\n')],
            ['queue_scope_swapped.check.log', fs.readFileSync(path.join(evidence, 'queue_scope_swapped.check.log'), 'utf8')
                .replace('15:21', '15:22')],
            ['queue_scope_swapped.entered', 'entered'],
            [generic, genericLog.split('\n').filter(line => !line.includes('nvme_queue_config.spl')).join('\n'),
                /expected queue source receipt/],
            [generic, genericLog.replace('c'.repeat(64) + '/queue/queue_generic_valid/nvme_queue_config.spl',
                'd'.repeat(64) + '/queue/queue_generic_valid/nvme_queue_config.spl'), /providers came from different snapshots/],
            ['queue_generic_swapped.check.log', fs.readFileSync(path.join(evidence, 'queue_generic_swapped.check.log'), 'utf8')
                .replace('13:34', '13:41')],
            ['queue_generic_swapped.compile.log', fs.readFileSync(path.join(evidence, 'queue_generic_swapped.compile.log'), 'utf8')
                .replace('13:34', '13:41')],
            ['queue_generic_raw.compile.log', fs.readFileSync(path.join(evidence, 'queue_generic_raw.compile.log'), 'utf8')
                .replace('found i64', 'found QueueDepth')],
            ['queue_generic_swapped.entered', 'entered'], ['queue_generic_raw.exe', 'stale'],
        ];
        mutations.forEach(([name, value, error], index) => {
            const contents = path.join(root, 'contents-' + index);
            const destination = path.join(root, 'rejected-' + index);
            fs.mkdirSync(contents);
            fs.mkdirSync(destination);
            for (const filename of expected) fs.copyFileSync(path.join(evidence, filename), path.join(contents, filename));
            fs.writeFileSync(path.join(contents, name), value);
            const bundle = path.join(root, 'bad-' + index + '.zip');
            gate.createArchive(bundle, [...new Set([...expected, name])], contents);
            assert.throws(() => gate.verifyFocused(bundle, scope, stage, destination), error);
        });
    });
}

test('exact managed local queue with simulated executor', t => focused(t, 'focused-local'));
test('exact managed API queue with simulated executor and corrupt artifact controls', t => focused(t, 'focused-api'));
test('delegated options reach the simulated Linux manager and its independent verifier', { skip: process.platform !== 'linux' },
    t => focused(t, 'focused-local', true));

test('explicit delegation rejects unsupported hosts, invalid roots and mismatched manager policies', t => {
    const { delegatedCapacity } = require('./linux-delegated-capacity.cjs');
    if (process.platform !== 'linux') {
        assert.throws(() => delegatedCapacity(['/tmp']), /requires Linux/);
        return;
    }
    sandbox(t, root => {
        const alias = path.join(root, 'alias');
        fs.symlinkSync(root, alias);
        for (const invalid of ['', '/', '/sys/fs/cgroup', 'relative', root + '/', root + '/.', root + '/../else',
            root + '//a', root + '\\b', root + '\n', '/' + 'a'.repeat(4095), alias]) {
            assert.throws(() => delegatedCapacity([invalid]), /delegated cgroup/);
        }
        assert.throws(() => delegatedCapacity([root, root]), /exactly one/);
        const capacity = delegatedCapacity([root]);
        const digest = '1'.repeat(64);
        const wire = 'SIMPLE-LINUX-DELEGATED-RUN-2\n' + digest + '\n' + root + '\n';
        const check = () => capacity.receipt(root, digest);
        assert.throws(check, /ENOENT/);
        for (const payload of [wire.replace(digest, '2'.repeat(64)), wire.replace(root, '/stale'),
            wire.slice(0, -1), wire + 'extra\n', wire.replace('RUN-2', 'RUN-1')]) {
            localWrite(root, policyFile, payload);
            assert.throws(check, /policy differs/);
        }
        fs.unlinkSync(path.join(root, policyFile));
        fs.symlinkSync(localWrite(root, 'elsewhere', wire), path.join(root, policyFile));
        assert.throws(check, /regular delegated capacity policy/);
    });
});
test('Git helper ignores replacement objects and inherited Git paths', t => {
    sandbox(t, root => {
        gitFixture(root, 'init', '-q', '--object-format=sha1');
        localWrite(root, 'entry.spl', 'original\n');
        const original = commit(root);
        localWrite(root, 'entry.spl', 'replacement\n');
        const replacement = commit(root);
        gitFixture(root, 'replace', original, replacement);
        const verify = (revision, requireHead = false, inventory = ['entry.spl']) => gitGate.verifyGitInputs({
            checkout: root, revision, inventory, git, gitSha256: gitGate.sha256File(git), requireHead,
        });
        const previous = process.env.GIT_DIR;
        process.env.GIT_DIR = path.join(root, 'absent');
        try {
            verify(replacement, true);
        } finally {
            if (previous === undefined) delete process.env.GIT_DIR;
            else process.env.GIT_DIR = previous;
        }
        assert.throws(() => verify(original, true), /checkout differs/);
        assert.throws(() => verify(original), /staged source differs/);
        assert.throws(() => verify(replacement, false, ['untracked.spl']), /no tracked source/);
    });
});

const ERROR = '[typecheck] queue.typed_queue: 13:21: type mismatch: expected QueueId, found QueueDepth';
const API_ERROR = '[typecheck] queue.typed_queue: 4:21: type mismatch: expected QueueDepth, found QueueId';

function simulatedReceipt(unit, warm, imported = false, key = 'a', revision = 'c') {
    const snapshot = path.join(path.dirname(path.dirname(unit)), 'build', 'scv', 'snapshots',
        'scv-revision-v2-' + revision.repeat(64), 'queue');
    const units = [path.basename(unit), ...(imported ? ['queue_api.spl'] : [])];
    const count = units.length;
    const rows = ['[file-workers] ' + (warm ? count + ' reused / 0 rebuilt / link=reused' : '0 reused / ' + count + ' rebuilt / link=relinked')];
    units.forEach((name, index) => rows.push('[file-worker-unit-reuse] unit='
        + path.join(snapshot, name).split(path.sep).join('/') + ' action=' + (warm ? 'reused' : 'recompiled')
        + ' cache_key=' + (index === 0 ? key : 'b').repeat(64)));
    return rows.join('\n') + '\n';
}

test('snapshot and cache identities reject near-miss provenance rows', () => {
    const unit = path.join(process.cwd(), 'queue', 'typed_queue.spl');
    const warm = simulatedReceipt(unit, true);
    const identity = gate.receipt(warm, unit, true);
    assert.deepEqual(gate.receipt(simulatedReceipt(unit, false), unit, false), identity);
    assert.notDeepEqual(gate.receipt(simulatedReceipt(unit, true, false, 'a', 'd'), unit, true), identity);
    assert.notDeepEqual(gate.receipt(simulatedReceipt(unit, true, false, 'f'), unit, true), identity);
    for (const text of ['', warm + simulatedReceipt(unit, true).split('\n')[1], simulatedReceipt(unit, false),
        simulatedReceipt(path.join(path.dirname(unit), 'other.spl'), true),
        warm.replace(identity[0], unit.split(path.sep).join('/')), warm.replace('/queue/', '/other/queue/'),
        warm.replace('/build/', '/different/build/'), warm.replace('v2-', 'v2-bad-'),
        warm.replace('action=reused', 'action=recompiled'), warm.replace('1 reused', '0 reused')]) {
        assert.throws(() => gate.receipt(text, unit, true));
    }
});

test('compile-time rejection fails closed for wrong cause or a stale executable or marker', t => {
    sandbox(t, root => {
        const exe = path.join(root, 'queue.exe');
        const marker = path.join(root, 'typed_queue.entered');
        gate.checkRejection(1, ERROR, '13:21', exe, marker, 'local');
        for (const [code, log] of [[0, ERROR], [2, ERROR], [1, ERROR.replace('13:21', '13:28')],
            [1, ERROR.replace('QueueDepth', 'i64')], [1, ERROR + 'Extra'],
            [1, ERROR.replace('typed_queue', 'other')], [1, ERROR + '\n[file-workers]']]) {
            assert.throws(() => gate.checkRejection(code, log, '13:21', exe, marker, 'local'));
        }
        for (const stale of [exe, marker]) {
            fs.writeFileSync(stale, '');
            assert.throws(() => gate.checkRejection(1, ERROR, '13:21', exe, marker, 'local'));
            fs.unlinkSync(stale);
        }
    });
});

for (const scope of ['local', 'imported-api']) {
    test('incremental worker proves all mutations and restores for ' + scope, t => {
        sandbox(t, root => {
            const imported = scope === 'imported-api';
            const fixture = fs.readFileSync(path.join(source, gate.FIXTURE), 'utf8');
            localWrite(root, gate.FIXTURE, fixture);
            localWrite(root, gate.CLI, 'synthetic compiler');
            const native = path.join(root, '.builder-cache', 'native');
            fs.mkdirSync(native, { recursive: true });
            const sourceFile = path.join(root, 'queue', 'typed_queue.spl');
            const provider = imported ? path.join(root, 'queue', 'queue_api.spl') : sourceFile;
            const { original, edited, importer } = gate.workload(fixture, scope);
            const phases = [original, original, edited, original];
            let builds = 0;
            let runs = 0;
            const old = process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR;
            process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR = native;
            const stub = t.mock.method(child, 'spawnSync', (command, argv, options) => {
                if (![gate.CLI, 'queue.exe'].includes(path.basename(command))) return realSpawn(command, argv, options);
                assert.equal(options.env.SIMPLE_NO_STUB_FALLBACK, '1');
                assert.equal(options.env.SIMPLE_NO_BOOTSTRAP_DELEGATE, '1');
                assert.equal(options.env.SIMPLE_FILE_WORKERS, '1');
                const output = options.stdio[1];
                if (argv.length === 0) {
                    runs += 1;
                    localWrite(root, 'typed_queue.entered', 'entered');
                    fs.writeSync(output, 'queue 7 64\n');
                    return { status: 0 };
                }
                assert.equal(options.env.SIMPLE_SCV_MODE, 'native');
                assert.ok(argv.includes('--refresh-source-authority'));
                assert.equal(fs.readFileSync(provider, 'utf8'), phases[builds]);
                if (importer) assert.equal(fs.readFileSync(sourceFile, 'utf8'), importer);
                if (builds === 0) fs.mkdirSync(path.join(native, 'warm-artifact-v2'));
                if (builds === 1) assert.equal(fs.existsSync(path.join(native, 'warm-artifact-v2')), false);
                builds += 1;
                if (builds === 3) {
                    fs.writeSync(output, (imported ? API_ERROR : ERROR) + '\n');
                    return { status: 1 };
                }
                localWrite(root, 'queue.exe', 'synthetic executable');
                fs.writeSync(output, simulatedReceipt(sourceFile, builds === 2, imported));
                return { status: 0 };
            });
            try {
                gate.runWorker(scope, root);
            } finally {
                stub.mock.restore();
                if (old === undefined) delete process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR;
                else process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR = old;
            }
            assert.equal(builds, 4);
            assert.equal(runs, 3);
            gate.verifyBundle(path.join(root, gate.BUNDLE), fixture, scope);
            assert.throws(() => gate.verifyBundle(path.join(root, gate.BUNDLE), fixture, imported ? 'local' : 'imported-api'));
        });
    });
}

test('managed incremental routes bind admitted inputs before invoking the mock runner', t => {
    sandbox(t, root => {
        const requiredInputs = ['src/lib/fixture_selected.spl', 'src/runtime/fixture_selected.c'];
        for (const name of [gate.SCRIPT, gate.FIXTURE, 'scripts/check/git-input-verifier.cjs']) copySource(root, name);
        for (const name of ['examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry_impl.h',
            'examples/09_embedded/simple_os/arch/common/simpleos_reclaim_heap.h',
            'src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h',
            'src/compiler/70.backend/backend_plugin/abi/simple_llvm_ir_object_v1.h',
            'tools/counterpart/sdk/c/simple_counterpart_abi.h', 'src/lib/io_runtime.spl', 'src/runtime/core.c',
            ...requiredInputs, 'compiler.bin', 'runner', 'writer', 'template', 'runtime/core.a',
            'runtime/libsimple_native_all.a']) localWrite(root, name);
        const hosted = localWrite(root, 'runtime/deps/libspl_hosted_runtime.rlib', 'runtime');
        const runtimeReceipt = localWrite(root, 'runtime/hosted-runtime.env',
            'schema=simple-bootstrap-hosted-runtime-authority-v1\nstatus=frozen\n'
            + 'relative_path=deps/libspl_hosted_runtime.rlib\nsha256=' + gitGate.sha256File(hosted) + '\n');
        gitFixture(root, 'init', '-q', '--object-format=sha1');
        const revision = commit(root);
        const args = { case: 'local', compiler: path.join(root, 'compiler.bin'), runner: path.join(root, 'runner'),
            writer: path.join(root, 'writer'), template: path.join(root, 'template'), runtime: path.join(root, 'runtime'),
            memoryBytes: '1024', sourceCommit: revision };
        args.compilerSha256 = gitGate.sha256File(args.compiler);
        const steps = [];
        const fixture = fs.readFileSync(path.join(root, gate.FIXTURE), 'utf8');
        let changeRunner = false;
        const stub = t.mock.method(child, 'spawnSync', (command, argv, options) => {
            if (![args.writer, args.runner].includes(command)) return realSpawn(command, argv, options);
            steps.push(argv[0]);
            if (argv[0] === '--job-from-inventory') {
                const expected = [gate.SCRIPT, '--worker', ...(args.case === 'local' ? [] : ['--case', args.case])];
                assert.deepEqual(argv.slice(argv.indexOf('--') + 1), expected);
                const paths = fs.readFileSync(path.join(argv[3], 'inputs.txt'), 'utf8').trim().split('\n');
                assert.deepEqual(paths, [...paths].sort((a, b) => a.toLowerCase() < b.toLowerCase() ? -1 : 1));
                assert.ok(paths.includes('runtime/core.a') && paths.includes(gate.CLI));
                assert.ok(paths.includes('runtime/deps/libspl_hosted_runtime.rlib'));
                assert.ok(!paths.includes('runtime/libsimple_native_all.a'));
                fs.writeFileSync(argv[argv.indexOf('--manifest') + 1], 'job');
            } else if (argv[0] === 'run') {
                const directory = fs.mkdtempSync(path.join(root, 'legacy'));
                function keep(name, text) {
                    localWrite(directory, name, text);
                    return name;
                }
                const unit = path.join(root, 'queue', 'typed_queue.spl');
                const { original, edited } = gate.workload(fixture, 'local');
                const evidence = [
                    keep('source.path', unit.split(path.sep).join('/')), keep('original.spl', original), keep('edited.spl', edited),
                    keep('edited.log', ERROR), keep('status.log', 'cold 0\ncold-run 0\nwarm 0\nwarm-run 0\nedited 1\nrestored 0\nrestored-run 0\n'),
                ];
                for (const phase of ['cold', 'warm', 'restored']) {
                    evidence.push(keep(phase + '.log', simulatedReceipt(unit, phase === 'warm')),
                        keep(phase + '-run.log', 'queue 7 64\n'), keep(phase + '.entered', 'entered'));
                }
                const archive = path.join(argv[argv.indexOf('--output-root') + 1], gate.BUNDLE);
                gate.createArchive(archive, evidence, directory);
                localWrite(argv[argv.indexOf('--state') + 1], 'receipts/queue.sdn',
                    'SIMPLE-BUILD-RESULT-1\nqueue\n1\nidentity\nlocal\nOK\n0\n-\n-\n-\n1\n'
                    + gate.BUNDLE + '\n' + gitGate.sha256File(archive) + '\n');
            } else {
                assert.equal(argv[0], 'verify');
                if (changeRunner) fs.writeFileSync(args.runner, 'changed');
            }
            return { status: 0, stdout: 'builder: verified tasks=1\n' };
        });
        process.chdir(root);
        try {
            const invalidCompiler = realSpawn(process.execPath, [gate.SCRIPT, '--case', 'local',
                '--compiler', args.compiler, '--runner', args.runner, '--writer', args.writer,
                '--template', args.template, '--runtime', args.runtime, '--memory-bytes', args.memoryBytes,
                '--source-commit', args.sourceCommit, '--compiler-sha256', '0'.repeat(64)], { encoding: 'utf8' });
            assert.equal(invalidCompiler.status, 1);
            assert.match(invalidCompiler.stderr, /wrong admitted compiler/);
            for (const scope of ['local', 'imported-api']) {
                const current = { ...args, case: scope };
                assert.throws(() => gate.managed({ ...current, sourceCommit: undefined }), /admitted source or compiler identity/);
                assert.throws(() => gate.managed({ ...current, compilerSha256: '0'.repeat(64) }), /wrong admitted compiler/);
                localWrite(root, 'runtime/deps/libspl_hosted_runtime.rlib', 'stale runtime');
                assert.throws(() => gate.managed(current), /hosted runtime library mismatch/);
                localWrite(root, 'runtime/deps/libspl_hosted_runtime.rlib', 'runtime');
                localWrite(root, 'src/lib/io_runtime.spl', 'changed checkout input');
                assert.throws(() => gate.managed(current), /staged source differs.*src\/lib\/io_runtime\.spl/);
                localWrite(root, 'src/lib/io_runtime.spl');
                for (const name of requiredInputs) {
                    fs.unlinkSync(path.join(root, name));
                    assert.throws(() => gate.managed(current), { message: 'required Git input missing from staged inventory: ' + name });
                    localWrite(root, name);
                }
            }
            assert.deepEqual(steps, []);
            gate.managed(args);
            const build = path.join(root, 'build');
            const qualifiedRuns = () => fs.readdirSync(build).filter(name => fs.existsSync(path.join(build, name, 'identity.sdn')));
            const first = qualifiedRuns();
            assert.equal(first.length, 1);
            const identity = fs.readFileSync(path.join(build, first[0], 'identity.sdn'), 'utf8');
            assert.ok(identity.includes('source_commit: "' + revision + '"'));
            assert.ok(identity.includes('compiler_sha256: "' + args.compilerSha256 + '"'));
            assert.ok(identity.includes('hosted_receipt_sha256: "' + gitGate.sha256File(runtimeReceipt) + '"'));
            for (const name of ['node', 'runner', 'manifest_writer', 'template', 'fixture', 'script', 'manifest']) {
                assert.match(identity, new RegExp(name + '_sha256: "[a-f0-9]{64}"'));
            }
            changeRunner = true;
            assert.throws(() => gate.managed(args), /runner changed during execution/);
            changeRunner = false;
            args.case = 'imported-api';
            assert.throws(() => gate.managed(args), /inventory/);
            assert.deepEqual(qualifiedRuns(), first);
        } finally {
            stub.mock.restore();
        }
        assert.deepEqual(steps, Array.from({ length: 3 }, () => ['--job-from-inventory', 'run', 'verify']).flat());
    });
});

test('published queue projection must match the pinned archive bytes and inventory', t => {
    sandbox(t, root => {
        const scope = 'focused-local';
        const files = gate.focusedFiles(scope);
        for (const name of files) localWrite(root, name, 'raw ' + name + '\n');
        const job = localWrite(root, 'job.sdn', 'manifest\n');
        const receipt = localWrite(root, 'queue.sdn', 'runner receipt\n');
        const bundle = path.join(root, gate.BUNDLE);
        gate.createArchive(bundle, files, root);
        const hashes = [job, receipt, bundle].map(gitGate.sha256File);
        const argv = [path.join(source, gate.SCRIPT), '--verify-projection', scope, root];
        const execute = () => realSpawn(process.execPath, argv, {
            encoding: 'utf8',
            env: { ...process.env, _host_dry: '1', TAR_OPTIONS: '--invalid-fixture-option' },
        });
        const accepted = execute();
        assert.equal(accepted.status, 0, accepted.stderr);
        assert.deepEqual(accepted.stdout.trim().split(' '), [...hashes, '-']);
        const policy = localWrite(root, 'linux-delegated-capacity.sdn', 'fixture policy');
        const delegated = execute();
        assert.equal(delegated.status, 0, delegated.stderr);
        assert.deepEqual(delegated.stdout.trim().split(' '), [...hashes, gitGate.sha256File(policy)]);
        fs.unlinkSync(policy);
        for (const name of ['swapped.check.log', 'suffix.exe', 'status.log', 'constructors.spl']) {
            const file = path.join(root, name);
            const original = fs.readFileSync(file);
            fs.writeFileSync(file, Buffer.alloc(original.length, 0x2a));
            const rejected = execute();
            assert.equal(rejected.status, 1);
            assert.ok(rejected.stderr.includes('published queue evidence differs from archive: ' + name));
            assert.equal(rejected.stdout, '');
            assert.equal(gitGate.sha256File(bundle), hashes[2]);
            fs.writeFileSync(file, original);
        }
        const unexpected = localWrite(root, 'swapped.exe', 'rejected executable');
        const rejected = execute();
        assert.equal(rejected.status, 1);
        assert.match(rejected.stderr, /unexpected published queue projection inventory/);
        fs.unlinkSync(unexpected);
    });
});
