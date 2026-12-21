'use strict';

const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const { parseArgs } = require('node:util');
const { gitEnvironment, resolveExecutable, sha256File, verifyGitInputs } = require('./git-input-verifier.cjs');

const SCRIPT = 'scripts/check/check-nvme-rv32-managed.cjs';
const GIT_VERIFIER = 'scripts/check/git-input-verifier.cjs';
const CAPACITY_HELPER = 'scripts/check/linux-delegated-capacity.cjs';
const GENERATOR = 'scripts/check/check-nvme-rv32-minimal-live.shs';
const FIRMWARE = 'examples/09_embedded/simpleos_nvme_fw/fw_rv32';
const TARGET = 'riscv32-unknown-none';
const TASK = 'nvme-rv32';
const BUNDLE = 'firmware.zip';
const ARCHIVE = 'firmware.a';
const OBJECT = 'firmware.o';
const LOG = 'compiler.log';
const FIRMWARE_STAGE = 'src/firmware';
const ENTRY = `${FIRMWARE_STAGE}/nvme_fw_minimal_root.spl`;
const WINDOWS = process.platform === 'win32';
const COMPILER = WINDOWS ? 'simple.exe' : 'simple';
const EXECUTION_PINS = ['compiler', 'tools', 'snapshot', 'ar', 'linker'];
const QUALIFICATION_PINS = [...EXECUTION_PINS, 'runner', 'writer', 'template'];

function requireThat(condition, message) {
    if (!condition) throw new Error(message);
}

function portable(filename) {
    return filename.replaceAll('\\', '/');
}

function statIfPresent(filename) {
    try {
        return fs.lstatSync(filename);
    } catch (error) {
        if (error.code !== 'ENOENT') throw error;
        return null;
    }
}

function regular(filename) {
    requireThat(statIfPresent(filename)?.isFile(), `expected a regular file: ${filename}`);
    return fs.realpathSync(filename);
}

function pinned(filename, digest) {
    requireThat(/^[0-9a-f]{64}$/.test(digest) && sha256File(regular(filename)) === digest,
        `admitted SHA-256 does not match ${filename}`);
    return fs.realpathSync(filename);
}

function execute(argv, options = {}) {
    const result = spawnSync(argv[0], argv.slice(1), { maxBuffer: 64 * 1024 * 1024, windowsHide: true, ...options });
    if (result.error) throw result.error;
    return result;
}

function checked(argv, options = {}) {
    const result = execute(argv, options);
    requireThat(result.status === 0, `command failed (${result.status ?? result.signal}): ${argv[0]}`);
    return result.stdout;
}

function lines(data) {
    const rows = data.toString('utf8').replace(/\r\n/g, '\n').split('\n');
    if (rows.at(-1) === '') rows.pop();
    return rows;
}

function compilerReceipt(log, root) {
    const records = lines(log).map(line => line.replaceAll('\\', '/'));
    requireThat(records.some(line => /^\[file-worker\] workers=[1-9][0-9]* /.test(line)),
        'compiler did not report a file-to-object worker pool');
    const entries = records.filter(line => {
        const match = /^\[file-worker-unit-reuse\] unit=(.+)\/build\/scv\/snapshots\/scv-revision-v[12]-[0-9a-f]{64}\/src\/firmware\/nvme_fw_minimal_root\.spl action=recompiled cache_key=[0-9a-f]{64}$/.exec(line);
        return match && (!root || match[1] === root.replaceAll('\\', '/'));
    });
    requireThat(entries.length === 1, 'missing fresh file-to-object entry receipt');
}

function verifyElf(data, expectedKind = 1) {
    requireThat(data.length >= 52 && data.subarray(0, 7).equals(Buffer.from([0x7f, 0x45, 0x4c, 0x46, 1, 1, 1])),
        'expected a little-endian ELF32 object');
    requireThat(data.readUInt16LE(16) === expectedKind && data.readUInt16LE(18) === 243 && data.readUInt32LE(20) === 1,
        'unexpected RISC-V ELF type, machine or version');
    requireThat((data.readUInt32LE(36) & 0xE) === 0,
        'RISC-V object must use the soft-float, full-register ilp32 ABI');
    const sectionOffset = data.readUInt32LE(32);
    const sectionSize = data.readUInt16LE(46);
    const sectionCount = data.readUInt16LE(48);
    requireThat(data.readUInt16LE(40) === 52 && sectionSize === 40 && sectionCount > 1 &&
        sectionOffset >= 52 && sectionOffset <= data.length - sectionSize * sectionCount,
    'ELF section table is missing or truncated');
}

function verifyReceipt(filename, bundle) {
    const rows = lines(fs.readFileSync(regular(filename)));
    requireThat(rows.length === 13 && rows[0] === 'SIMPLE-BUILD-RESULT-1' && rows[1] === TASK &&
        /^[1-9][0-9]*$/.test(rows[2]) && /^[0-9a-f]{64}$/.test(rows[3]) && rows[4] &&
        rows[5] === 'OK' && rows[6] === '0' && rows[10] === '1' && rows[11] === BUNDLE &&
        rows[12] === sha256File(regular(bundle)), 'managed output does not match a successful BuildRunner receipt');
}

function checkEnvironment() {
    const unsafe = ['LD_PRELOAD', 'LD_LIBRARY_PATH', 'LD_AUDIT', 'DYLD_INSERT_LIBRARIES',
        'CPATH', 'C_INCLUDE_PATH', 'CPLUS_INCLUDE_PATH', 'LIBRARY_PATH',
        'NODE_OPTIONS', 'NODE_PATH', 'NODE_COMPILE_CACHE'];
    requireThat(!unsafe.some(name => process.env[name]), 'compiler and loader search overrides are forbidden');
}

function archiveEnvironment() {
    return Object.fromEntries(Object.entries(process.env).filter(([name]) =>
        !/^(?:ZIP|ZIPOPT|UNZIP|UNZIPOPT|TAR_OPTIONS)$/i.test(name)));
}

function archiveTools() {
    const tar = WINDOWS ? resolveExecutable(path.join(process.env.SystemRoot || 'C:/Windows', 'System32', 'tar.exe')) : '';
    return { archiver: tar || resolveExecutable('zip'), extractor: tar || resolveExecutable('unzip') };
}

function createArchive(root, archiver) {
    requireThat(!statIfPresent(path.join(root, BUNDLE)), 'stale firmware evidence archive');
    const flags = WINDOWS ? ['-a', '-cf'] : ['-q'];
    checked([archiver, ...flags, BUNDLE, ARCHIVE, OBJECT, LOG], { cwd: root, env: archiveEnvironment(), stdio: 'inherit' });
}

function readArchive(bundle, extractor) {
    const env = archiveEnvironment();
    const listFlags = WINDOWS ? ['-tf'] : ['-Z1'];
    const extractFlags = WINDOWS ? ['-xOf'] : ['-p'];
    const names = lines(checked([extractor, ...listFlags, bundle], { env })).sort();
    requireThat(names.length === 3 && names[0] === LOG && names[1] === ARCHIVE && names[2] === OBJECT,
        'unexpected compiled bundle layout');
    return [ARCHIVE, OBJECT, LOG].map(name => checked([extractor, ...extractFlags, bundle, name], { env }));
}

function verifyNativeArchive(archive) {
    requireThat(archive.length > 8 && archive.subarray(0, 8).equals(Buffer.from('!<arch>\n')),
        'expected a nonempty self-contained firmware archive');
}

function combineArchive(linker, archive, output, log) {
    verifyNativeArchive(fs.readFileSync(regular(archive)));
    requireThat(!statIfPresent(output), 'relocatable firmware output already exists');
    const argv = [linker, '-flavor', 'gnu', '-m', 'elf32lriscv', '-r',
        '--whole-archive', archive, '--no-whole-archive', '-o', output];
    const fd = fs.openSync(log, 'a');
    try {
        fs.writeSync(fd, `\nRV32 relocatable linkage: ${argv.slice(1).map(arg => JSON.stringify(arg)).join(' ')}\n`);
        checked(argv, { stdio: ['ignore', fd, fd] });
    } finally {
        fs.closeSync(fd);
    }
    verifyElf(fs.readFileSync(regular(output)));
}

function runWorker(args) {
    checkEnvironment();
    const root = fs.realpathSync(process.cwd());
    const caches = path.join(root, '.builder-cache');
    const cache = path.join(caches, 'native');
    requireThat(path.resolve(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR ?? '') === cache,
        'worker must receive the private BuildRunner cache');
    requireThat(args.compiler === COMPILER, 'compiler must be staged inside the worker');
    const paths = Object.fromEntries([...EXECUTION_PINS, 'archiver'].map(key => [key, pinned(args[key], args[`${key}-sha`])]));
    const runtime = args.runtime;
    requireThat(path.isAbsolute(runtime) && statIfPresent(runtime)?.isDirectory(),
        'runtime authority must be an absolute directory');
    const env = Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^SIMPLE_/i.test(name)));
    Object.assign(env, {
        SIMPLE_MANAGED_NATIVE_TOOLS: '1',
        SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_PATH: paths.tools,
        SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_SHA256: args['tools-sha'],
        SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH: runtime,
        SIMPLE_MANAGED_RUNTIME_SNAPSHOT_PATH: paths.snapshot,
        SIMPLE_MANAGED_RUNTIME_SNAPSHOT_SHA256: args['snapshot-sha'],
        SIMPLE_RUNTIME_PATH: runtime, SIMPLE_AR: paths.ar,
        SIMPLE_NO_STUB_FALLBACK: '1', SIMPLE_NO_BOOTSTRAP_DELEGATE: '1',
        SIMPLE_DIRECT_FAST_PATH: '0', SIMPLE_SCV_MODE: 'native', SIMPLE_FILE_WORKERS: '1',
        SIMPLE_NATIVE_BUILD_CACHE_DIR: cache, SIMPLE_RT_OBJ_CACHE_DIR: path.join(caches, 'rt-obj'),
        SIMPLE_HIR_CACHE_DIR: path.join(caches, 'hir'), SIMPLE_FRONTEND_CACHE_DIR: path.join(caches, 'frontend'),
        SIMPLE_CACHE: path.join(caches, 'machine'), SIMPLE_BINARY: paths.compiler,
    });
    if (!WINDOWS) fs.chmodSync(paths.compiler, 0o500);
    const output = path.join(root, OBJECT);
    const nativeArchive = path.join(root, ARCHIVE);
    requireThat(!statIfPresent(nativeArchive) && !statIfPresent(output), 'compiler output already exists');
    const argv = [paths.compiler, 'native-build', '--refresh-source-authority', '--backend', 'llvm', '--file-workers',
        '--source', path.dirname(path.join(root, ENTRY)), '--entry', path.join(root, ENTRY), '--entry-closure',
        '--target', TARGET, '--emit-archive', '--cache-dir', cache, '-o', nativeArchive];
    const fd = fs.openSync(path.join(root, LOG), 'wx');
    let result;
    try {
        result = execute(argv, { env, stdio: ['ignore', fd, fd] });
    } finally {
        fs.closeSync(fd);
    }
    const report = fs.readFileSync(path.join(root, LOG));
    if (result.status !== 0) process.stderr.write(report.subarray(Math.max(0, report.length - 8192)));
    requireThat(result.status === 0, `compiler failed (${result.status ?? result.signal})`);
    compilerReceipt(report, root);
    combineArchive(paths.linker, nativeArchive, output, path.join(root, LOG));
    for (const [key, filename] of Object.entries(paths)) pinned(filename, args[`${key}-sha`]);
    createArchive(root, paths.archiver);
}

function generatedSources(source) {
    return fs.readdirSync(source).filter(name => name.endsWith('.spl')).sort().map(name => {
        requireThat(/^(?:nvme_fw_minimal_root|logic[A-Za-z0-9_]*)\.spl$/.test(name),
            `unexpected generated firmware source: ${name}`);
        return [name, sha256File(regular(path.join(source, name)))];
    });
}

function sourceAuthority(checkout, delegated = false) {
    const git = resolveExecutable('git');
    const gitSha256 = sha256File(git);
    const query = (...args) => checked([git, '--no-replace-objects', '-C', checkout, ...args], { env: gitEnvironment() });
    const revision = query('rev-parse', '--verify', 'HEAD').toString('ascii').trim();
    const firmware = query('ls-tree', '-rz', '--name-only', revision, '--', FIRMWARE).toString('utf8').split('\0')
        .filter(name => name.startsWith(`${FIRMWARE}/`) && /^logic[A-Za-z0-9_]*\.spl$/.test(name.slice(FIRMWARE.length + 1))).sort();
    const actual = fs.readdirSync(path.join(checkout, FIRMWARE)).filter(name => /^logic.*\.spl$/.test(name))
        .map(name => `${FIRMWARE}/${name}`).sort();
    requireThat(firmware.length > 0 && JSON.stringify(actual) === JSON.stringify(firmware),
        'missing or untracked logic inputs could alter the firmware generator');
    const inventory = [SCRIPT, GIT_VERIFIER, GENERATOR, 'scripts/check/lib/require-self-hosted.shs',
        'src/os/kernel/arch/riscv32/linker.ld', ...firmware];
    if (delegated) inventory.push(CAPACITY_HELPER);
    verifyGitInputs({ checkout, revision, inventory, git, gitSha256, requireHead: true });
    return { checkout, revision, inventory, git, gitSha256, requireHead: true };
}

function qualify(args) {
    checkEnvironment();
    const roots = args['linux-delegated-cgroup'];
    const authority = sourceAuthority(fs.realpathSync(process.cwd()), roots !== undefined);
    const helper = path.join(authority.checkout, CAPACITY_HELPER);
    const helperDigest = roots === undefined ? undefined : sha256File(helper);
    const capacity = roots === undefined ? undefined : require(helper).delegatedCapacity(roots);
    const local = Object.fromEntries(QUALIFICATION_PINS.map(key => [key, pinned(args[key], args[`${key}-sha`])]));
    requireThat(path.isAbsolute(args.ar) && path.isAbsolute(args.linker),
        'llvm-ar and LLD authorities must use absolute paths to the resolved regular binaries');
    requireThat(/\bLLVM version\b/.test(checked([local.ar, '--version']).toString('utf8')),
        'admitted archive tool must identify as LLVM');
    const archive = archiveTools();
    const node = regular(process.execPath);
    const hostPins = Object.entries({ node, ...archive }).map(([name, filename]) => [name, filename, sha256File(filename)]);
    const source = fs.realpathSync(args.source);
    const work = args.work;
    requireThat(path.isAbsolute(work) && !statIfPresent(work), 'managed work root must be fresh and absolute');
    if (capacity) requireThat(path.join(fs.realpathSync(path.dirname(work)), path.basename(work)) === work,
        'delegated manager work root must be canonical');
    requireThat(!statIfPresent(args.output), 'object destination already exists');
    fs.mkdirSync(work);
    const stage = path.join(work, 'source');
    // Full-CLI native admission always selects src as well as the explicit source root.
    const outputRoot = path.join(stage, FIRMWARE_STAGE);
    fs.mkdirSync(outputRoot, { recursive: true });
    const generated = generatedSources(source);
    requireThat(generated.some(([name]) => name === path.basename(ENTRY)), 'generated firmware entry is missing');
    for (const [name, digest] of generated) {
        const destination = path.join(outputRoot, name);
        fs.copyFileSync(path.join(source, name), destination, fs.constants.COPYFILE_EXCL);
        pinned(destination, digest);
    }
    fs.mkdirSync(path.join(stage, 'scripts/check'), { recursive: true });
    for (const name of [SCRIPT, GIT_VERIFIER]) fs.copyFileSync(path.join(authority.checkout, name), path.join(stage, name));
    verifyGitInputs({ ...authority, stage, inventory: [SCRIPT, GIT_VERIFIER] });
    fs.copyFileSync(local.compiler, path.join(stage, COMPILER));
    const inventory = [SCRIPT, GIT_VERIFIER, COMPILER, ...generated.map(([name]) => `${FIRMWARE_STAGE}/${name}`)].sort();
    fs.writeFileSync(path.join(stage, 'inputs.txt'), `${inventory.join('\n')}\n`, { flag: 'wx' });
    fs.writeFileSync(path.join(stage, 'links.txt'), '', { flag: 'wx' });
    const manifest = path.join(work, 'job.sdn');
    const state = path.join(work, 'state');
    const published = path.join(work, 'published');
    fs.mkdirSync(state);
    fs.mkdirSync(published);
    const workerArgs = [SCRIPT, 'worker', '--compiler', COMPILER, '--compiler-sha', args['compiler-sha'],
        '--runtime', path.resolve(args.runtime), '--archiver', archive.archiver, '--archiver-sha', sha256File(archive.archiver)];
    for (const key of ['tools', 'snapshot', 'ar', 'linker']) workerArgs.push(`--${key}`, local[key], `--${key}-sha`, args[`${key}-sha`]);
    checked([local.writer, '--job-from-inventory', portable(local.template), portable(node), portable(stage), TASK, 'native', BUNDLE, 'inputs.txt',
        '--memory-limit-bytes', args['memory-bytes'], '--links-inventory', 'links.txt', '--work-timeout-ms',
        String(Number(args['timeout-seconds']) * 1000), '--manifest', portable(manifest), '--', ...workerArgs], { stdio: 'inherit' });
    const options = ['--manifest', portable(manifest), '--state', portable(state), '--source-root', portable(stage), '--output-root', portable(published)];
    const manifestDigest = sha256File(regular(manifest));
    if (capacity) options.push(...capacity.options);
    checked([local.runner, 'run', ...options], { stdio: 'inherit' });
    const verification = checked([local.runner, 'verify', ...options], { stdio: ['ignore', 'pipe', 'inherit'] });
    fs.writeFileSync(path.join(work, 'verify.log'), verification, { flag: 'wx' });
    requireThat(lines(verification).filter(line => line === 'builder: verified tasks=1').length === 1,
        'BuildRunner did not verify the one-task manifest');
    const bundle = regular(path.join(published, BUNDLE));
    const receipt = path.join(state, 'receipts', `${TASK}.sdn`);
    verifyReceipt(receipt, bundle);
    const [nativeArchive, obj, log] = readArchive(bundle, archive.extractor);
    verifyNativeArchive(nativeArchive);
    verifyElf(obj);
    compilerReceipt(log);
    fs.writeFileSync(path.join(work, LOG), log, { flag: 'wx' });
    for (const [key, filename] of Object.entries(local)) pinned(filename, args[`${key}-sha`]);
    for (const [, filename, digest] of hostPins) pinned(filename, digest);
    const current = sourceAuthority(authority.checkout, !!capacity);
    requireThat(current.revision === authority.revision && current.gitSha256 === authority.gitSha256 && current.git === authority.git,
        'recipe source or Git authority changed while the managed task ran');
    requireThat(JSON.stringify(generated) === JSON.stringify(generatedSources(source)),
        'generated source changed while the managed task ran');
    pinned(manifest, manifestDigest);
    const capacityFields = [];
    if (capacity) {
        pinned(helper, helperDigest);
        const policy = capacity.receipt(state, manifestDigest);
        capacityFields.push(`capacity_helper_sha256: "${helperDigest}"`,
            `linux_delegated_capacity_sha256: "${policy.linux_delegated_capacity_sha256}"`);
    }
    const fields = [
        `recipe_source_sha: "${authority.revision}"`, `target: "${TARGET}"`, 'backend: "llvm"',
        `section_limit: "${args['section-limit']}"`, `real_sections: ${args['real-sections']}`,
        ...QUALIFICATION_PINS.map(key => `${key}_sha256: "${args[`${key}-sha`]}"`),
        ...hostPins.concat([['git', authority.git, authority.gitSha256]]).map(([name, , digest]) => `${name}_sha256: "${digest}"`),
        `manifest_sha256: "${manifestDigest}"`, `receipt_sha256: "${sha256File(receipt)}"`, ...capacityFields,
        `archive_sha256: "${createHash('sha256').update(nativeArchive).digest('hex')}"`,
        `object_sha256: "${createHash('sha256').update(obj).digest('hex')}"`, 'generated_sources:',
        ...generated.map(([name, digest]) => `  "${FIRMWARE_STAGE}/${name}": "${digest}"`),
    ];
    fs.writeFileSync(path.join(work, 'qualification.sdn'), `${fields.join('\n')}\n`, { flag: 'wx' });
    fs.writeFileSync(args.output, obj, { flag: 'wx' });
    console.log(`managed RV32 object verified: ${work}`);
}

function main([mode, ...argv]) {
    if (mode === 'verify-linked') {
        requireThat(argv.length === 2, 'verify-linked requires ELF and evidence paths');
        const elf = regular(argv[0]);
        verifyElf(fs.readFileSync(elf), 2);
        fs.writeFileSync(argv[1], `linked_elf_sha256: "${sha256File(elf)}"\n`, { flag: 'wx' });
        return;
    }
    requireThat(mode === 'worker' || mode === 'qualify', 'usage: check-nvme-rv32-managed.cjs qualify|worker|verify-linked');
    const pins = mode === 'worker' ? [...EXECUTION_PINS, 'archiver'] : QUALIFICATION_PINS;
    const names = [...pins.flatMap(key => [key, `${key}-sha`]), 'runtime'];
    if (mode === 'qualify') names.push('source', 'work', 'output', 'timeout-seconds', 'memory-bytes', 'section-limit', 'real-sections');
    const options = Object.fromEntries(names.map(name => [name, { type: 'string' }]));
    if (mode === 'qualify') options['linux-delegated-cgroup'] = { type: 'string', multiple: true };
    const { values } = parseArgs({ args: argv, options });
    requireThat(names.every(name => name === 'section-limit' ? values[name] !== undefined : values[name]), 'missing required option');
    if (mode === 'worker') {
        runWorker(values);
        return;
    }
    const timeout = Number(values['timeout-seconds']);
    requireThat(/^[0-9]+$/.test(values['timeout-seconds']) && timeout >= 1 && timeout <= 3600 &&
        /^[0-9]+$/.test(values['memory-bytes']) && BigInt(values['memory-bytes']) > 0,
    'positive memory and 1–3600 s work budgets are required');
    requireThat(/^[0-9]*$/.test(values['section-limit']) && /^[01]$/.test(values['real-sections']), 'invalid firmware sections');
    qualify(values);
}

module.exports = { compilerReceipt, verifyElf, verifyReceipt, sourceAuthority, createArchive, readArchive, combineArchive };

if (require.main === module) {
    try {
        main(process.argv.slice(2));
    } catch (error) {
        console.error(`managed RV32 firmware: ${error.message}`);
        process.exitCode = 1;
    }
}
