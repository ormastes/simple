'use strict';

// Observe an ordinary local Windows P4 producer. This owner never admits or packages a CLI.
const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { spawnSync } = require('node:child_process');
const { parseArgs } = require('node:util');
const gitInput = require('./git-input-verifier.cjs');

const script = 'scripts/bootstrap/build-phase3-phase4.shs';
const linkHook = 'scripts/check/lib/windows-p4-link-capture.shs';
const facade = 'scripts/check/lib/bootstrap-stage3-provenance.shs';
const target = 'x86_64-pc-windows-msvc';
const productRoot = 'p4-from-p3b';
const sha = gitInput.sha256File;
const toolNames = ['git', 'bash', 'clang', 'linker', 'producer', 'powershell'];
const products = {
    cli: 'bin/simple.exe',
    test_runner: 'essentials/simple_test_runner.exe',
    portable_build_runner: 'essentials/simple_build_runner.exe',
};
const sourceScopes = ['src', 'scripts', 'config', 'examples/10_tooling', 'test/04_smoke', 'tools/counterpart'];
const productLogs = ['p4-cli-release.log', 'p4-simple_test_runner.log', 'p4-simple_build_runner.log'];

function demand(ok, reason) {
    if (!ok) throw new Error(reason);
}

function digest(value) {
    return createHash('sha256').update(value).digest('hex');
}

function physical(input, directory = false) {
    const isAbsolute = process.platform === 'win32'
        ? /^[a-z]:[\\/]/i.test(input)
        : path.isAbsolute(input);
    demand(isAbsolute, process.platform === 'win32'
        ? 'expected a drive-absolute Windows path: ' + input
        : 'expected an absolute path: ' + input);
    const file = fs.realpathSync(input);
    const stat = fs.lstatSync(input);
    const matches = process.platform === 'win32'
        ? path.resolve(input).toLowerCase() === file.toLowerCase()
        : path.resolve(input) === file;
    demand(!stat.isSymbolicLink() && (directory ? stat.isDirectory() : stat.isFile())
        && matches, 'unusable or aliased input: ' + input);
    return file;
}

function pin(file, expected) {
    demand(/^[0-9a-f]{64}$/.test(expected) && sha(physical(file)) === expected, 'byte identity changed: ' + file);
}

function posix(file) {
    return '/' + file[0].toLowerCase() + file.slice(2).replaceAll('\\', '/');
}

function nativeSlashes(file) {
    return file.replaceAll('\\', '/');
}

function privateSibling(parent, roots) {
    for (const root of roots) {
        const rel = path.relative(root, parent);
        demand(rel === '..' || rel.startsWith('..' + path.sep) || path.isAbsolute(rel),
            'witness output overlaps a build input root');
    }
    return fs.mkdtempSync(path.join(parent, 'windows-p4-producer.'));
}

function processEnvironment(sourceEnv = process.env) {
    const env = {};
    for (const [name, value] of Object.entries(sourceEnv)) {
        const key = name.toUpperCase();
        if (!/^(SIMPLE_|BOOTSTRAP_|NODE_|STAGE3_|LLVM_|DOTNET_|CORECLR_|COMPLUS_|COR_|PSMODULEPATH$|POWERSHELL_|PSEXECUTIONPOLICYPREFERENCE$|BASH_ENV$|BASH_FUNC_|ENV$|BASHOPTS$|SHELLOPTS$|PERL5OPT$|PERL5LIB$|PERLLIB$|CDPATH$|CLANG_CONFIG_|CPATH$|C_INCLUDE_PATH$|CPLUS_INCLUDE_PATH$|OBJC_INCLUDE_PATH$|COMPILER_PATH$|GCC_EXEC_PREFIX$|SDKROOT$|LIBRARY_PATH$|CFLAGS$|CPPFLAGS$|LDFLAGS$|LLD_REPRODUCE$|MSYS2_ARG_CONV_EXCL$|MSYS2_ENV_CONV_EXCL$|CL$|_CL_$|CC$|CXX$|LINK$|_LINK_$)/.test(key)
            && !/^(GIT_|GIT$)/.test(key)) env[key] = value;
    }
    return env;
}

function run(program, args, options = {}) {
    const result = spawnSync(program, args,
        { windowsHide: true, encoding: 'utf8', maxBuffer: 32 * 1024 * 1024, ...options });
    if (result.error) throw result.error;
    demand(result.status === 0, 'producer process failed: ' + program + ' (' + result.status + ')');
    return result.stdout;
}

function inventory(root, under = '') {
    const rows = [];
    const folded = new Set();
    function visit(relative) {
        const directory = physical(path.join(root, relative), true);
        for (const entry of fs.readdirSync(directory, { withFileTypes: true })) {
            demand(!/[\r\n]/.test(entry.name), 'invalid runtime inventory name');
            const member = relative ? relative + '/' + entry.name : entry.name;
            if (entry.isDirectory()) {
                visit(member);
            } else {
                const key = member.toLowerCase();
                demand(!folded.has(key), 'ambiguous runtime inventory path: ' + member);
                folded.add(key);
                rows.push([member, sha(physical(path.join(root, member)))]);
            }
        }
    }
    visit(under);
    return rows.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
        .map(([member, hash]) => hash + '  ' + member + '\n').join('');
}

function verifyInputIndex(gitRun, scope = sourceScopes) {
    const tracked = gitRun(['ls-files', '-v', '-z', '--', ...scope]).split('\0').filter(Boolean);
    const bad = tracked.find(entry => !/^H /.test(entry));
    demand(tracked.length > 0 && !bad, 'missing, skipped, uncached or assumed-unchanged build input: ' + (bad ?? 'empty index'));
    const ignored = gitRun(['ls-files', '--others', '--ignored', '--exclude-standard', '-z', '--',
        ...scope]).split('\0').filter(Boolean).find(entry =>
            /^(?:scripts|config|test\/04_smoke)\//.test(entry)
            || /\.(?:spl|c|cc|cpp|cxx|h|hh|hpp|sdn|shs|sh|pl|cjs|js|mjs|smf|o|obj|lib|a|dll|exe|pdb)$/i.test(entry));
    demand(!ignored, 'ignored source or build input outside the reviewed checkout: ' + ignored);
}

function verifyExpectedSnapshot(observed, expected) {
    demand(/^[0-9a-f]{64}$/.test(expected) && observed === expected,
        'stock source snapshot differs from the independently pinned input inventory');
}

function phase3Origin(content, expected) {
    const fields = new Map();
    for (const row of content.split(/\r?\n/)) {
        const match = /^  ([a-z0-9_]+): (\S+)$/.exec(row);
        if (!match) continue;
        demand(!fields.has(match[1]), 'duplicate Windows producer provenance field');
        fields.set(match[1], match[2]);
    }
    const required = { schema: 'simple-win-stage-provenance/1', stage: 'stage3', phase: '3',
        cli_role: 'bootstrap_only', target, abi: 'msvc', asset_sha256: expected,
        phase3_bootstrap_sha256: expected };
    demand(Object.entries(required).every(([key, value]) => fields.get(key) === value)
        && /^[0-9a-f]{40}$/.test(fields.get('source_commit')), 'wrong Windows Phase 3 producer provenance');
    return fields.get('source_commit');
}

function verifyTerminalTrace(log) {
    const lines = log.trimEnd().split(/\r?\n/);
    const stages = [
        '[P4a] PASS (G-P4A-DYN-SPY-SANITY)',
        '[P4b:cli-release] Building Stage 4 Release CLI (',
        '[P4b:simple_test_runner] Building Stage 5 tool (',
        '[P4b:simple_build_runner] Building Stage 5 tool (',
        '[P4b] PASS',
        '[P4] PASS',
    ];
    let previous = -1;
    for (const stage of stages) {
        const matching = [];
        lines.forEach((line, index) => {
            const matched = stage.endsWith('(')
                ? line.startsWith('=== ' + stage) && line.endsWith(') ===')
                : line === '=== ' + stage + ' ===';
            if (matched) matching.push(index);
        });
        demand(matching.length === 1 && matching[0] > previous, 'missing ordered terminal producer evidence: ' + stage);
        previous = matching[0];
    }
    demand(previous === lines.length - 1 && lines.some(line =>
        line.startsWith('[build-phase3-phase4] build-mode=file ')), 'producer did not finish ordinary file mode');
}

function verifyX64Pe(file) {
    const fd = fs.openSync(file, 'r');
    try {
        const size = fs.fstatSync(fd).size;
        const dos = Buffer.alloc(64);
        demand(size > 1024 && fs.readSync(fd, dos, 0, dos.length, 0) === dos.length
            && dos.readUInt16LE(0) === 0x5a4d, 'missing Windows PE executable: ' + file);
        const offset = dos.readUInt32LE(60);
        const pe = Buffer.alloc(26);
        demand(offset >= dos.length && offset <= size - pe.length
            && fs.readSync(fd, pe, 0, pe.length, offset) === pe.length
            && pe.readUInt32LE(0) === 0x4550 && pe.readUInt16LE(4) === 0x8664
            && pe.readUInt16LE(6) > 0 && pe.readUInt16LE(20) >= 2
            && (pe.readUInt16LE(22) & 0x2002) === 0x0002 && pe.readUInt16LE(24) === 0x20b,
        'not a Windows x64 PE executable: ' + file);
    } finally {
        fs.closeSync(fd);
    }
}

function productRuntime(root) {
    const roots = ['bin/lib', 'lib'].filter(subdir =>
        fs.lstatSync(path.join(root, subdir), { throwIfNoEntry: false }));
    return { roots, assets: roots.map(subdir => inventory(root, subdir)).join('') };
}

function writeTerminal(file, fields) {
    const temporary = file + '.new';
    const fd = fs.openSync(temporary, 'wx');
    try {
        try {
            fs.writeFileSync(fd, Object.entries(fields).map(([key, value]) =>
                key + ': ' + JSON.stringify(value)).join('\n') + '\n');
            fs.fsyncSync(fd);
        } finally {
            fs.closeSync(fd);
        }
        fs.linkSync(temporary, file);
    } finally {
        try {
            fs.unlinkSync(temporary);
        } catch (error) {
            if (error.code !== 'ENOENT') throw error;
        }
    }
}

function verifyProductLinkEvidence(root, role, output, outputSha, linkerSha) {
    demand(['simple', 'simple_test_runner', 'simple_build_runner'].includes(role), 'unknown Windows link evidence role');
    demand(/^[0-9a-f]{64}$/.test(linkerSha), 'invalid linker SHA-256: ' + role);
    const archive = physical(path.join(root, role + '.tar'));
    const map = physical(archive + '.map');
    const receipt = physical(archive + '.receipt');
    const outputFile = physical(output);
    const normalize = value => (process.platform === 'win32' ? value.toLowerCase() : value);
    demand(![archive, map, receipt].some(file => normalize(file) === normalize(outputFile)),
        'Windows link capsule output overlaps capsule file: ' + role);
    for (const file of [archive, map]) {
        demand(fs.statSync(file).size > 0, 'empty Windows link capsule: ' + file);
    }
    demand(fs.statSync(receipt).size <= 1024, 'oversized Windows link capsule receipt: ' + role);
    pin(outputFile, outputSha);
    const archiveSha = sha(archive);
    const mapSha = sha(map);
    const raw = fs.readFileSync(receipt);
    const expected = ['simple-native-link-reproduce-v1', 'archive_sha256=' + archiveSha,
        'output_sha256=' + outputSha, 'linker_sha256=' + linkerSha, 'map_sha256=' + mapSha, ''].join('\n');
    demand(raw.toString('utf8').replace(/\r\n/g, '\n') === expected,
        'Windows link capsule does not bind the archive/map/PE/linker: ' + role);
    return {
        archive: path.basename(archive), archive_sha256: archiveSha,
        map: path.basename(map), map_sha256: mapSha,
        receipt: path.basename(receipt), receipt_sha256: digest(raw),
        output_sha256: outputSha, linker_sha256: linkerSha,
    };
}

function witness(config) {
    for (const name of ['source', 'tree', 'spipe']) {
        demand(/^[0-9a-f]{40}$/.test(config[name]), 'expected pinned Git ' + name);
    }
    demand(/^[1-9][0-9]*$/.test(config.threads) && Number(config.threads) <= 80, 'threads must be 1..80');
    const tools = {};
    for (const name of toolNames) tools[name] = physical(config[name]);
    const node = physical(process.execPath);
    const origin = physical(config['producer-provenance']);
    const expectedSource = physical(config['source-snapshot']);
    const installedObservation = physical(config['installed-observation']);
    const installedVerifier = physical(path.join(__dirname, 'verify-windows-p4-installed-inputs.ps1'));
    const sourceSnapshotSha = config['source-snapshot-sha256'];
    const checkout = physical(config.checkout, true);
    const runtime = physical(config.runtime, true);

    function checkTools() {
        for (const [name, file] of Object.entries(tools)) pin(file, config[name + '-sha256']);
        pin(node, config['node-sha256']);
        pin(origin, config['producer-provenance-sha256']);
        pin(expectedSource, sourceSnapshotSha);
        pin(installedObservation, config['installed-observation-sha256']);
        pin(installedVerifier, config['installed-verifier-sha256']);
    }
    checkTools();
    const producerSource = phase3Origin(fs.readFileSync(origin, 'utf8'), config['producer-sha256']);
    demand(path.basename(tools.clang).toLowerCase() === 'clang-cl.exe'
        && path.basename(tools.linker).toLowerCase() === 'lld-link.exe'
        && path.dirname(tools.clang).toLowerCase() === path.dirname(tools.linker).toLowerCase(),
    'expected matching pinned clang-cl.exe and lld-link.exe directory');
    const env = processEnvironment();
    demand(env.VSCMD_ARG_TGT_ARCH?.toLowerCase() === 'x64'
        && /^[0-9]+\.[0-9]+\.[0-9]+(?:\\)?$/.test(env.VCTOOLSVERSION ?? '')
        && /^[0-9]+\.[0-9]+\.[0-9]+\.[0-9]+(?:\\)?$/.test(env.WINDOWSSDKVERSION ?? '')
        && env.VCTOOLSINSTALLDIR && env.WINDOWSSDKDIR && env.INCLUDE && env.LIB,
    'use the initialized Windows x64 MSVC developer environment');
    const toolchainEnv = Object.fromEntries(['VSCMD_ARG_TGT_ARCH', 'VCTOOLSVERSION', 'VCTOOLSINSTALLDIR',
        'WINDOWSSDKVERSION', 'WINDOWSSDKDIR', 'INCLUDE', 'LIB', 'LIBPATH']
        .map(name => [name, env[name] ?? '']));
    env.PATH = [path.dirname(tools.git), path.dirname(tools.clang), env.PATH].filter(Boolean).join(path.delimiter);
    env.OS = 'Windows_NT';
    env.GIT_NO_REPLACE_OBJECTS = '1';
    env.SIMPLE_CC = tools.clang.replaceAll('\\', '/');
    env.SIMPLE_NO_STUB_FALLBACK = '1';

    function verifyBashTools() {
        pin(tools.bash, config['bash-sha256']);
        const query = 'set -eu\nfor program in git lld-link; do cygpath -am "$(command -v "$program")"; done';
        const selected = run(tools.bash, ['--noprofile', '--norc', '-c', query],
            { cwd: checkout, env }).trimEnd().split(/\r?\n/);
        demand(selected.length === 2, 'could not identify stock Git Bash tools');
        for (const [index, role] of ['git', 'linker'].entries()) {
            const executable = /\.exe$/i.test(selected[index]) ? selected[index] : selected[index] + '.exe';
            demand(physical(executable).toLowerCase() === tools[role].toLowerCase(),
                'Git Bash resolves another ' + role);
            pin(tools[role], config[role + '-sha256']);
        }
    }
    verifyBashTools();

    const gitSha256 = config['git-sha256'];
    const git = tools.git;
    function gitRun(root, args) {
        pin(git, gitSha256);
        return run(git, ['--no-replace-objects', '-c', 'core.fsmonitor=false', '-c', 'core.untrackedCache=false',
            '-C', root, ...args], { env: gitInput.gitEnvironment() });
    }
    const captureLinks = config['capture-link-evidence'];
    if (captureLinks) {
        for (const [file, expected] of [
            ['native_linking.spl', '0f527b9ae8f830817f1d286ad7c4738aec8540c8'],
            ['native_link_reproduce_v1.spl', 'ad4e3cd78db68e80da8c43d48c23f79875a91627'],
        ]) {
            const treePath = 'src/compiler/70.backend/linker/_LinkerWrapper/' + file;
            demand(gitRun(checkout, ['rev-parse', '--verify', producerSource + ':' + treePath]).trim() === expected,
                'producer source lacks the reviewed Windows lld archive/map receipt implementation: ' + file);
        }
    }
    function verifyCheckout() {
        const spipe = physical(path.join(checkout, '.spipe/spipe'), true);
        const top = root => gitRun(root, ['rev-parse', '--show-toplevel']).trim();
        demand(physical(top(checkout), true) === checkout && physical(top(spipe), true) === spipe
            && gitRun(checkout, ['rev-parse', 'HEAD']).trim() === config.source
            && gitRun(checkout, ['rev-parse', 'HEAD^{tree}']).trim() === config.tree
            && gitRun(checkout, ['rev-parse', 'HEAD:.spipe/spipe']).trim() === config.spipe
            && gitRun(spipe, ['rev-parse', 'HEAD']).trim() === config.spipe,
        'producer checkout or SPipe identity differs');
        for (const root of [checkout, spipe]) {
            demand(gitRun(root, ['status', '--porcelain', '--untracked-files=normal', '--ignore-submodules=none']) === '',
                'producer source checkout is dirty: ' + root);
        }
        verifyInputIndex(args => gitRun(checkout, args));
        verifyInputIndex(args => gitRun(spipe, args), ['.']);
        gitInput.verifyGitInputs({ checkout, revision: config.source, git, gitSha256, requireHead: true,
            inventory: [
                script,
                ...(captureLinks ? [linkHook] : []),
                facade,
                'scripts/check/lib/bootstrap-stage3/authority.shs',
                'scripts/check/lib/bootstrap-stage3/command-snapshot.shs',
                'scripts/check/lib/bootstrap-stage3/sanity.shs',
                'scripts/check/lib/bootstrap-stage3/manifest-write.shs',
                'scripts/check/lib/bootstrap-stage3/manifest-verify.shs',
                'scripts/check/lib/bootstrap-stage3/self-test.shs',
                'scripts/bootstrap/stage3-native-host-link-policy.shs',
                'scripts/bootstrap/stage3-native-host-link-policy.sdn',
                'scripts/bootstrap/lib/run-timeout.shs',
                'scripts/check/check-slim-core-acceptance.shs',
                'scripts/lib/host.shs',
                'test/04_smoke/bootstrap_hello_world.spl',
                'src/app/cli/main.spl',
                'src/app/test_runner_new/main.spl',
                'src/app/buildrunner/main.spl',
            ] });
    }
    verifyCheckout();
    const runtimeInputs = inventory(runtime);
    demand(runtimeInputs.length > 0 && digest(runtimeInputs) === config['runtime-sha256'],
        'wrong admitted build runtime input inventory');
    const output = privateSibling(physical(config.output, true), [checkout, runtime]);
    const build = path.join(output, 'build');
    const temp = path.join(output, 'temp');
    const store = path.join(output, 'storage');
    fs.mkdirSync(temp);
    fs.mkdirSync(store);
    Object.assign(env, { TEMP: temp, TMP: temp, TMPDIR: posix(temp),
        SIMPLE_USER_STORAGE_ROOT: posix(store), SIMPLE_CACHE: posix(path.join(output, 'cache')) });
    console.log('Windows P4 producer evidence: ' + output);
    const bootstrapArgs = ['--phase=p4', '--compile-mode=file', '--win-config=msvc', '--target=' + target,
        '--backend=llvm', '--threads=' + config.threads, '--source-root=' + posix(checkout),
        '--build-root=' + posix(build), '--p3b-bin=' + posix(tools.producer),
        '--runtime-path=' + posix(runtime), '--p4-stage5-tools=all', '--non-interactive'];
    const linkEvidenceRoot = captureLinks ? path.join(output, 'link-evidence') : '';
    const buildEnv = { ...env };
    if (linkEvidenceRoot) {
        demand(!Object.entries(process.env).some(([name, value]) => value &&
            ['SIMPLE_MEM_GUARD_SCRIPT', 'SIMPLE_NATIVE_LINK_REPRODUCE_PATH'].includes(name.toUpperCase())),
        'link capture requires an unused bootstrap guard slot and no global link reproduce path');
        fs.mkdirSync(linkEvidenceRoot);
        buildEnv.SIMPLE_P4_LINK_CAPTURE_ROOT = nativeSlashes(physical(linkEvidenceRoot, true));
        bootstrapArgs.push('--mem-guard=' + posix(physical(path.join(checkout, linkHook))));
    }
    const scriptPath = posix(path.join(checkout, script));
    const runtimeInventory = path.join(output, 'input-runtime.sha256');
    fs.writeFileSync(runtimeInventory, runtimeInputs, { flag: 'wx' });

    const snapshotCommand = [
        'set -eu',
        'BOOTSTRAP_STAGE3_FACADE_PATH="$1/' + facade + '"',
        'export BOOTSTRAP_STAGE3_FACADE_PATH',
        '. "$BOOTSTRAP_STAGE3_FACADE_PATH"',
        'bootstrap_stage3_source_snapshot "$2" "$1"',
    ].join('\n');
    function sourceSnapshot(name) {
        const dest = path.join(output, name);
        pin(tools.bash, config['bash-sha256']);
        run(tools.bash, ['--noprofile', '--norc', '-c', snapshotCommand, 'source-snapshot',
            posix(checkout), posix(dest)], { cwd: checkout, env });
        const sourceSha = sha(physical(dest));
        demand(fs.statSync(dest).size > 0, 'empty stock source input snapshot');
        return sourceSha;
    }
    const retainedExpectedSource = path.join(output, 'source.expected');
    fs.copyFileSync(expectedSource, retainedExpectedSource, fs.constants.COPYFILE_EXCL);
    pin(retainedExpectedSource, sourceSnapshotSha);
    verifyExpectedSnapshot(sourceSnapshot('source.before'), sourceSnapshotSha);
    function installedInputs(position, previous) {
        pin(tools.powershell, config['powershell-sha256']);
        pin(installedVerifier, config['installed-verifier-sha256']);
        pin(installedObservation, config['installed-observation-sha256']);
        const receipt = path.join(output, 'installed-inputs.' + position + '.sdn');
        const args = ['-NoProfile', '-NonInteractive', '-ExecutionPolicy', 'Bypass', '-File', installedVerifier,
            '-ExpectedObservation', installedObservation, '-ExpectedObservationSha256', config['installed-observation-sha256'],
            '-Clang', tools.clang, '-Linker', tools.linker, '-Position', position, '-Receipt', receipt];
        if (previous) {
            pin(previous.receipt, previous.sha256);
            args.push('-BeforeReceipt', previous.receipt, '-BeforeReceiptSha256', previous.sha256);
        }
        const log = path.join(output, 'installed-inputs.' + position + '.log');
        const logFd = fs.openSync(log, 'wx');
        try {
            run(tools.powershell, args, { cwd: checkout, env, stdio: ['ignore', logFd, logFd] });
        } catch (cause) {
            throw new Error('installed input replay failed: ' + log, { cause });
        } finally {
            fs.closeSync(logFd);
        }
        return { receipt, sha256: sha(physical(receipt)) };
    }
    const installedBefore = installedInputs('before');
    const started = new Date().toISOString();
    const buildLog = path.join(output, 'stock-p4.log');
    const fd = fs.openSync(buildLog, 'wx');
    try {
        run(tools.bash, ['--noprofile', '--norc', scriptPath, ...bootstrapArgs],
            { cwd: checkout, env: buildEnv, stdio: ['ignore', fd, fd] });
    } finally {
        fs.closeSync(fd);
    }
    const log = fs.readFileSync(physical(buildLog));
    verifyTerminalTrace(log.toString('utf8'));
    const buildLogSha = digest(log);
    const installedAfter = installedInputs('after', installedBefore);
    verifyCheckout();
    checkTools();
    verifyBashTools();
    verifyExpectedSnapshot(sourceSnapshot('source.after'), sourceSnapshotSha);
    demand(digest(inventory(runtime)) === config['runtime-sha256'], 'build runtime inputs changed');
    const root = physical(path.join(build, productRoot), true);
    const productPins = {};
    for (const [name, relative] of Object.entries(products)) {
        const file = physical(path.join(root, relative));
        verifyX64Pe(file);
        productPins[name] = sha(file);
    }
    demand(new Set([...Object.values(productPins), config['producer-sha256']]).size === 4,
        'stock producer and product roles must be distinct');
    const stageLogs = {};
    for (const name of productLogs) {
        const file = physical(path.join(build, 'logs', name));
        demand(fs.statSync(file).size > 0, 'missing stock Stage 4/5 command log: ' + name);
        stageLogs[name] = sha(file);
    }
    const { roots: assetRoots, assets: productAssets } = productRuntime(root);
    const runtimeOutputInventory = path.join(output, 'product-runtime.sha256');
    const productRuntimeSha = digest(productAssets);
    fs.writeFileSync(runtimeOutputInventory, productAssets, { flag: 'wx' });
    checkTools();
    pin(buildLog, buildLogSha);
    pin(installedBefore.receipt, installedBefore.sha256);
    pin(installedAfter.receipt, installedAfter.sha256);
    pin(runtimeInventory, config['runtime-sha256']);
    pin(retainedExpectedSource, sourceSnapshotSha);
    pin(path.join(output, 'source.before'), sourceSnapshotSha);
    pin(path.join(output, 'source.after'), sourceSnapshotSha);
    for (const [name, relative] of Object.entries(products)) pin(path.join(root, relative), productPins[name]);
    for (const [name, hash] of Object.entries(stageLogs)) pin(path.join(build, 'logs', name), hash);
    const recheckedRuntime = productRuntime(root);
    demand(recheckedRuntime.roots.join('\0') === assetRoots.join('\0')
        && digest(recheckedRuntime.assets) === productRuntimeSha, 'stock product runtime inventory changed');
    pin(runtimeOutputInventory, productRuntimeSha);

    const fields = {
        schema: 'simple-windows-local-p4-producer-witness-v1',
        status: 'observed-terminal-success', admission: 'pending-independent-admission',
        source_commit: config.source, source_tree: config.tree, spipe_commit: config.spipe,
        stock_source_snapshot_sha256: sourceSnapshotSha, producer_source_commit: producerSource,
        producer_provenance_sha256: config['producer-provenance-sha256'],
        target, backend: 'llvm', compile_mode: 'file', build_exit: 0, started_utc: started,
        completed_utc: new Date().toISOString(), checkout, runtime, product_root: root,
        runtime_input_inventory_sha256: config['runtime-sha256'],
        produced_runtime_inventory_sha256: productRuntimeSha,
        produced_runtime_roots: assetRoots, stock_p4_log_sha256: buildLogSha,
        stock_product_log_sha256: stageLogs, stock_arguments: bootstrapArgs,
        vc_sdk_authority: 'matched-installed-input-observation-not-admitted',
        installed_observation_sha256: config['installed-observation-sha256'],
        installed_verifier_sha256: config['installed-verifier-sha256'],
        installed_inputs_before_sha256: installedBefore.sha256,
        installed_inputs_after_sha256: installedAfter.sha256,
        implicit_clang_runtime: linkEvidenceRoot
            ? 'unverified-capsules-pending-review'
            : 'unverified-missing-per-product-link-reproduce',
        toolchain_environment: toolchainEnv, tool_paths: tools, node_sha256: config['node-sha256'],
        product_paths: products, product_sha256: productPins,
    };
    for (const name of toolNames) fields[name + '_sha256'] = config[name + '-sha256'];
    if (linkEvidenceRoot) {
        fields.link_evidence_root = physical(linkEvidenceRoot, true);
        fields.link_evidence = {
            cli: verifyProductLinkEvidence(linkEvidenceRoot, 'simple', path.join(root, products.cli),
                productPins.cli, config['linker-sha256']),
            test_runner: verifyProductLinkEvidence(linkEvidenceRoot, 'simple_test_runner', path.join(root, products.test_runner),
                productPins.test_runner, config['linker-sha256']),
            portable_build_runner: verifyProductLinkEvidence(linkEvidenceRoot, 'simple_build_runner',
                path.join(root, products.portable_build_runner), productPins.portable_build_runner, config['linker-sha256']),
        };
        fields.implicit_runtime_input_authority = 'not-admitted-captured-link-capsules';
    }
    writeTerminal(path.join(output, 'terminal-producer.sdn'), fields);
}

function main(argv) {
    const keys = ['checkout', 'source', 'tree', 'spipe', 'runtime', 'runtime-sha256', 'output',
        'threads', 'node-sha256', 'producer-provenance', 'producer-provenance-sha256',
        'source-snapshot', 'source-snapshot-sha256', 'installed-observation',
        'installed-observation-sha256', 'installed-verifier-sha256'];
    for (const name of toolNames) keys.push(name, name + '-sha256');
    if (argv.length === 1 && argv[0] === '--help') {
        console.log('Usage: node scripts/check/run-windows-p4-producer-witness.cjs\n  '
            + keys.map(key => '--' + key + ' VALUE').join('\n  '));
        console.log('Use a clean Windows x64 MSVC shell and independently pinned tools and runtime inputs.');
        console.log('Supply the independent stock bootstrap_stage3_source_snapshot output and its expected SHA-256.');
        console.log('The independently pinned VC/SDK observation is replayed before and after the stock build.');
        console.log('Use --capture-link-evidence to retain separate MSVC P4b CLI, test runner and portable build runner link capsules.');
        console.log('A consumer must separately admit implicit Clang runtime input identities.');
        console.log('Runtime inventory is ordinal relative paths with one line per file: SHA-256, two spaces, path, LF.');
        return;
    }
    demand(process.platform === 'win32' && process.execArgv.length === 0 && !Object.keys(process.env)
        .some(name => /^(NODE_OPTIONS|NODE_PATH)$/i.test(name)), 'use clean native Windows Node without preload hooks');
    const options = Object.fromEntries(keys.map(key => [key, { type: 'string' }]));
    options['capture-link-evidence'] = { type: 'boolean' };
    const { values } = parseArgs({ args: argv, options });
    for (const key of keys) demand(values[key], 'missing --' + key);
    witness(values);
}

module.exports = { phase3Origin, verifyTerminalTrace, writeTerminal, verifyExpectedSnapshot, verifyInputIndex, verifyX64Pe, processEnvironment, verifyProductLinkEvidence, nativeSlashes };

if (require.main === module) {
    try {
        main(process.argv.slice(2));
    } catch (error) {
        console.error(error.message);
        process.exitCode = 1;
    }
}
