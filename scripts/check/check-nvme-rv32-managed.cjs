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
const DIRECT_PROFILES = {
    nand: { name: 'nand-direct', task: 'nvme-rv32-nand-direct', worker: 'worker-nand', defines: [] },
    service: { name: 'resident-service', task: 'nvme-rv32-resident-service', worker: 'worker-service',
        defines: ['-DNVME_RV32_SERVICE=1'] },
    'qemu-host': { name: 'qemu-host', task: 'nvme-rv32-qemu-host', worker: 'worker-qemu-host',
        defines: ['-DNVME_RV32_SERVICE=1', '-DNVME_RV32_QEMU_HOST=1'] },
};
const DIRECT_GENERATOR = FIRMWARE + '/build.shs';
const DIRECT_START = FIRMWARE + '/direct_start.S';
const DIRECT_LINKER = 'examples/09_embedded/fpga_riscv/rtl/nvme_fw_rv32_bram.ld';
const DIRECT_ENTRY = FIRMWARE_STAGE + '/nvme_fw_direct_entry.spl';
const START_OBJECT = 'firmware-start.o';
const EXECUTABLE = 'firmware.elf';
const DIRECT_EXECUTION_PINS = ['clang', 'objcopy', 'nm', 'builtins'];
const DIRECT_GENERATION_PINS = ['shell', 'sed'];
const GHDL_SIMULATION_PINS = ['ghdl', 'readobj', 'awk', 'timeout-tool'];
const GHDL_SIMULATION = 'scripts/check/rv32-nand-simulation.cjs';
const QEMU_SIMULATION = 'scripts/check/rv32-qemu-host-simulation.cjs';
const QEMU_SIMULATION_PINS = ['qemu', 'gdb', 'readobj', 'awk', 'timeout-tool', 'unshare', 'ip', 'ss', 'ldd'];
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

function compilerReceipt(log, root, entry = ENTRY) {
    requireThat(entry === ENTRY || entry === DIRECT_ENTRY, 'unknown managed RV32 entry');
    const records = lines(log).map(line => line.replaceAll('\\', '/'));
    requireThat(records.some(line => /^\[file-worker\] workers=[1-9][0-9]* /.test(line)),
        'compiler did not report a file-to-object worker pool');
    const entries = records.flatMap(line => {
        const match = /^\[file-worker-unit-reuse\] unit=(.+)\/build\/scv\/snapshots\/scv-revision-v[12]-[0-9a-f]{64}\/(src\/firmware\/(?:nvme_fw_minimal_root|nvme_fw_direct_entry)\.spl) action=recompiled cache_key=[0-9a-f]{64}$/.exec(line);
        return match && (!root || match[1] === root.replaceAll('\\', '/')) ? [match[2]] : [];
    });
    requireThat(entries.length === 1 && entries[0] === entry, 'missing fresh file-to-object entry receipt');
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

function verifyNandElf(data, symbols, requireService = false) {
    verifyElf(data, 2);
    const base = 0x80000000;
    const limit = 0x80010000;
    requireThat(data.readUInt32LE(24) === base, 'NAND ELF reset address must be 0x80000000');
    const phoff = data.readUInt32LE(28);
    const phsize = data.readUInt16LE(42);
    const phcount = data.readUInt16LE(44);
    requireThat(phoff >= 52 && phsize === 32 && phcount > 0 &&
        phoff <= data.length - phsize * phcount, 'NAND ELF program header is missing or truncated');
    let entryLoaded = false;
    const loadRanges = [];
    for (let i = 0; i < phcount; i++) {
        const offset = phoff + i * phsize;
        if (data.readUInt32LE(offset) !== 1) continue;
        const fileOffset = data.readUInt32LE(offset + 4);
        const address = data.readUInt32LE(offset + 8);
        const physical = data.readUInt32LE(offset + 12);
        const fileBytes = data.readUInt32LE(offset + 16);
        const memoryBytes = data.readUInt32LE(offset + 20);
        requireThat(memoryBytes > 0 && address === physical && address >= base &&
            address + memoryBytes <= limit && fileBytes <= memoryBytes &&
            fileOffset <= data.length - fileBytes, 'NAND ELF load segment is outside its BRAM image');
        const flags = data.readUInt32LE(offset + 24);
        if ((flags & 1) && address === base && fileBytes > 0) entryLoaded = true;
        if (requireService) loadRanges.push({ address, fileBytes, memoryBytes, flags });
    }
    requireThat(entryLoaded, 'NAND ELF reset entry is not in executable file-backed BRAM');
    const symbol = (name, kind) => {
        const matches = lines(symbols).map(row => row.split(/\s+/)).filter(fields => fields[0] === name);
        requireThat(matches.length === 1 && (!kind || matches[0][1] === kind) && /^[0-9a-fA-F]{8}$/.test(matches[0][2] ?? ''),
            'missing, duplicate or malformed NAND ELF symbol: ' + name);
        return Number.parseInt(matches[0][2], 16);
    };
    requireThat(symbol('_start') === base, 'NAND ELF reset entry does not match _start');
    const nandStart = symbol('_nandram_start');
    const nandEnd = symbol('_nandram_end');
    const stackBottom = symbol('_stack_bottom');
    const stackTop = symbol('_stack_top');
    requireThat(nandStart >= base && nandStart % 16 === 0 && nandEnd - nandStart === 256 &&
        nandEnd <= stackBottom && stackBottom % 16 === 0 && stackTop - stackBottom === 8192 &&
        stackTop <= limit, 'NAND RAM or stack is outside the expected BRAM layout');
    if (requireService) {
        const service = symbol('nvme_fw_rv32_service_once', 'T');
        requireThat(service < nandStart &&
            loadRanges.some(load => (load.flags & 1) && load.address <= service && service + 2 <= load.address + load.fileBytes),
        'RV32 service entry is not in file-backed executable memory');
        requireThat(loadRanges.some(load => (load.flags & 2) && load.address <= nandStart && nandEnd <= load.address + load.memoryBytes),
            'RV32 service NAND RAM is not in writable mapped memory');
    }
    return { nandRamStart: nandStart };
}

function firmwareMembers(direct) {
    return direct ? [ARCHIVE, OBJECT, LOG, START_OBJECT, EXECUTABLE] : [ARCHIVE, OBJECT, LOG];
}

function directStartupArgs(profile, start, output) {
    return ['--no-default-config', '--target=riscv32-unknown-elf', '-march=rv32imac', '-mabi=ilp32',
        ...profile.defines, '-c', start, '-o', output];
}

function verifyDirectStartupReceipt(log, profile, compiler) {
    const label = '[rv32-direct-startup] ';
    const rows = lines(log).filter(line => line.startsWith(label));
    requireThat(rows.length === 1, 'missing or duplicate RV32 startup command receipt');
    const command = JSON.parse(rows[0].slice(label.length));
    requireThat(Array.isArray(command) && command.length >= 7 && command.every(argument => typeof argument === 'string'),
        'invalid RV32 startup command receipt');
    const start = command.at(-3);
    const output = command.at(-1);
    requireThat((!compiler || command[0] === compiler) && portable(start).endsWith('/' + DIRECT_START) && portable(output).endsWith('/' + START_OBJECT) &&
        JSON.stringify(command.slice(1)) === JSON.stringify(directStartupArgs(profile, start, output)),
    'RV32 startup receipt does not match the selected profile or canonical assembly');
}

function linkDirectFirmware(root, paths, args, profile) {
    const start = pinned(path.join(root, DIRECT_START), args['startup-sha']);
    const script = pinned(path.join(root, DIRECT_LINKER), args['script-sha']);
    const startObject = path.join(root, START_OBJECT);
    const linkObject = path.join(root, 'firmware-link.o');
    const final = path.join(root, EXECUTABLE);
    for (const output of [startObject, linkObject, final]) {
        requireThat(!statIfPresent(output), 'RV32 startup or link result already exists');
    }
    verifyNativeArchive(fs.readFileSync(paths.builtins));
    const compile = [paths.clang, ...directStartupArgs(profile, start, startObject)];
    const rename = [paths.objcopy, '--redefine-sym', '_start=__simple_unused_start', path.join(root, OBJECT), linkObject];
    const link = [paths.linker, '-flavor', 'gnu', '-m', 'elf32lriscv', '-T', script, '--no-relax',
        '--gc-sections', '-o', final, startObject, linkObject, paths.builtins];
    const temporary = path.join(root, '.builder-cache', 'temp');
    fs.mkdirSync(temporary, { recursive: true });
    requireThat(statIfPresent(temporary)?.isDirectory() && fs.realpathSync(temporary) === temporary,
        'RV32 link tools require an attempt-private temporary directory');
    const env = { LC_ALL: 'C', TMPDIR: temporary, TEMP: temporary, TMP: temporary };
    if (WINDOWS) env.SystemRoot = process.env.SystemRoot || 'C:/Windows';
    const fd = fs.openSync(path.join(root, LOG), 'a');
    try {
        for (const argv of [compile, rename, link]) {
            const label = argv === compile ? '[rv32-direct-startup] ' : '[rv32-direct-link] ';
            fs.writeSync(fd, label + JSON.stringify(argv) + '\n');
            checked(argv, { env, stdio: ['ignore', fd, fd] });
        }
    } finally {
        fs.closeSync(fd);
    }
    verifyElf(fs.readFileSync(regular(startObject)));
    verifyElf(fs.readFileSync(regular(linkObject)));
    verifyNandElf(fs.readFileSync(regular(final)), checked([paths.nm, '--defined-only', '--format=posix', final]),
        profile !== DIRECT_PROFILES.nand);
    pinned(start, args['startup-sha']);
    pinned(script, args['script-sha']);
}

function verifyReceipt(filename, bundle, task = TASK) {
    const rows = lines(fs.readFileSync(regular(filename)));
    requireThat(rows.length === 13 && rows[0] === 'SIMPLE-BUILD-RESULT-1' && rows[1] === task &&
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

function createArchive(root, archiver, direct = false) {
    requireThat(!statIfPresent(path.join(root, BUNDLE)), 'stale firmware evidence archive');
    const flags = WINDOWS ? ['-a', '-cf'] : ['-q'];
    checked([archiver, ...flags, BUNDLE, ...firmwareMembers(direct)], { cwd: root, env: archiveEnvironment(), stdio: 'inherit' });
}

function readArchive(bundle, extractor, direct = false) {
    const env = archiveEnvironment();
    const listFlags = WINDOWS ? ['-tf'] : ['-Z1'];
    const extractFlags = WINDOWS ? ['-xOf'] : ['-p'];
    const names = lines(checked([extractor, ...listFlags, bundle], { env })).sort();
    const expected = firmwareMembers(direct);
    requireThat(JSON.stringify(names) === JSON.stringify([...expected].sort()),
        'unexpected compiled bundle layout');
    return expected.map(name => checked([extractor, ...extractFlags, bundle, name], { env }));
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

function runWorker(args, profile) {
    const direct = profile !== undefined;
    checkEnvironment();
    const root = fs.realpathSync(process.cwd());
    const caches = path.join(root, '.builder-cache');
    const cache = path.join(caches, 'native');
    requireThat(path.resolve(process.env.SIMPLE_NATIVE_BUILD_CACHE_DIR ?? '') === cache,
        'worker must receive the private BuildRunner cache');
    requireThat(args.compiler === COMPILER, 'compiler must be staged inside the worker');
    const paths = Object.fromEntries([...EXECUTION_PINS, 'archiver', ...(direct ? DIRECT_EXECUTION_PINS : [])].map(key => [key, pinned(args[key], args[`${key}-sha`])]));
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
    const entry = path.join(root, direct ? DIRECT_ENTRY : ENTRY);
    if (direct) {
        requireThat(/^[0-9a-f]{40}$/.test(args['source-revision']) && /^[0-9a-f]{40}$/.test(args['source-tree']),
            'managed firmware source revision and tree identities are required');
        pinned(entry, args['entry-sha']);
    }
    const argv = [paths.compiler, 'native-build', '--refresh-source-authority', '--backend', 'llvm', '--file-workers',
        '--source', path.dirname(entry), '--entry', entry, '--entry-closure',
        '--target', TARGET, '--emit-archive', '--cache-dir', cache, '-o', nativeArchive];
    if (direct) argv.push('--linker-script', pinned(path.join(root, DIRECT_LINKER), args['script-sha']));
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
    compilerReceipt(report, root, direct ? DIRECT_ENTRY : ENTRY);
    combineArchive(paths.linker, nativeArchive, output, path.join(root, LOG));
    if (direct) {
        linkDirectFirmware(root, paths, args, profile);
        verifyDirectStartupReceipt(fs.readFileSync(path.join(root, LOG)), profile, paths.clang);
        pinned(entry, args['entry-sha']);
    }
    for (const [key, filename] of Object.entries(paths)) pinned(filename, args[`${key}-sha`]);
    createArchive(root, paths.archiver, direct);
}

function generatedSources(source, direct = false) {
    const entry = path.basename(direct ? DIRECT_ENTRY : ENTRY);
    return fs.readdirSync(source).filter(name => name.endsWith('.spl')).sort().map(name => {
        requireThat(name === entry || /^logic[A-Za-z0-9_]*\.spl$/.test(name),
            `unexpected generated firmware source: ${name}`);
        return [name, sha256File(regular(path.join(source, name)))];
    });
}

function sourceAuthority(checkout, delegated = false, direct = false) {
    const git = resolveExecutable('git');
    const gitSha256 = sha256File(git);
    const query = (...args) => checked([git, '--no-replace-objects', '-C', checkout, ...args], { env: gitEnvironment() });
    const revision = query('rev-parse', '--verify', 'HEAD').toString('ascii').trim();
    const tree = query('rev-parse', '--verify', revision + '^{tree}').toString('ascii').trim();
    requireThat(/^[0-9a-f]{40}$/.test(revision) && /^[0-9a-f]{40}$/.test(tree), 'invalid recipe revision or tree identity');
    const firmware = query('ls-tree', '-rz', '--name-only', revision, '--', FIRMWARE).toString('utf8').split('\0')
        .filter(name => name.startsWith(`${FIRMWARE}/`) && /^logic[A-Za-z0-9_]*\.spl$/.test(name.slice(FIRMWARE.length + 1))).sort();
    const actual = fs.readdirSync(path.join(checkout, FIRMWARE)).filter(name => /^logic.*\.spl$/.test(name))
        .map(name => `${FIRMWARE}/${name}`).sort();
    requireThat(firmware.length > 0 && JSON.stringify(actual) === JSON.stringify(firmware),
        'missing or untracked logic inputs could alter the firmware generator');
    const inventory = [SCRIPT, GIT_VERIFIER, GENERATOR, 'scripts/check/lib/require-self-hosted.shs',
        'src/os/kernel/arch/riscv32/linker.ld', ...firmware];
    if (delegated) inventory.push(CAPACITY_HELPER);
    if (direct) inventory.push(DIRECT_GENERATOR, DIRECT_START, DIRECT_LINKER, FIRMWARE + '/entry.spl');
    verifyGitInputs({ checkout, revision, inventory, git, gitSha256, requireHead: true });
    return { checkout, revision, tree, inventory, git, gitSha256, requireHead: true };
}

function qualify(args, profile) {
    const direct = profile !== undefined;
    checkEnvironment();
    const roots = args['linux-delegated-cgroup'];
    const authority = sourceAuthority(fs.realpathSync(process.cwd()), roots !== undefined, direct);
    const simulateService = profile === DIRECT_PROFILES.service && args['simulate-service'];
    const simulateQemu = profile === DIRECT_PROFILES['qemu-host'] && args['simulate-qemu-host'];
    const simulate = (profile === DIRECT_PROFILES.nand && args.simulate) || simulateService || simulateQemu;
    const simulationPins = simulateQemu ? QEMU_SIMULATION_PINS : GHDL_SIMULATION_PINS;
    let simulation;
    let simulationInputs;
    if (simulate) {
        requireThat(process.platform === 'linux',
            `managed ${profile === DIRECT_PROFILES.nand ? 'NAND' : profile.name} simulation requires Linux`);
        const source = simulateQemu ? QEMU_SIMULATION : GHDL_SIMULATION;
        verifyGitInputs({ ...authority, inventory: simulateQemu ? [GHDL_SIMULATION, source] : [source] });
        simulation = require(path.join(authority.checkout, source));
        simulationInputs = simulateService ? simulation.residentServiceInputs() : simulation.simulationInputs();
        verifyGitInputs({ ...authority, inventory: simulationInputs });
    }
    const task = profile?.task ?? TASK;
    const entry = direct ? DIRECT_ENTRY : ENTRY;
    const qualificationPins = direct ? [...QUALIFICATION_PINS, ...DIRECT_EXECUTION_PINS, ...DIRECT_GENERATION_PINS] : QUALIFICATION_PINS;
    const helper = path.join(authority.checkout, CAPACITY_HELPER);
    const helperDigest = roots === undefined ? undefined : sha256File(helper);
    const capacity = roots === undefined ? undefined : require(helper).delegatedCapacity(roots);
    const selectedPins = simulate ? [...qualificationPins, ...simulationPins] : qualificationPins;
    const local = Object.fromEntries(selectedPins.map(key => [key, pinned(args[key], args[`${key}-sha`])]));
    const nativeTools = ['ar', 'linker', ...(direct ? [...DIRECT_EXECUTION_PINS, ...DIRECT_GENERATION_PINS] : []),
        ...(simulate ? simulationPins : [])];
    requireThat(nativeTools.every(key => path.isAbsolute(args[key])),
        'native tool authorities must use absolute paths to the resolved regular binaries');
    requireThat(/\bLLVM version\b/.test(checked([local.ar, '--version']).toString('utf8')),
        'admitted archive tool must identify as LLVM');
    const simulationTools = simulate ? Object.fromEntries(
        [...simulationPins, ...(simulateQemu ? ['shell', 'nm'] : ['shell', 'sed', 'nm', 'objcopy', 'linker'])]
            .map(key => [key, { path: local[key], digest: args[key + '-sha'] }])) : undefined;
    const ghdlRuntime = simulate && !simulateQemu ? { path: args['ghdl-runtime'], digest: args['ghdl-runtime-sha'] } : undefined;
    const qemuRuntime = simulateQemu ? {
        gdbLib: args['gdb-lib'], gdbData: args['gdb-data'], gdbDataSha256: args['gdb-data-sha'],
        dependencySha256: args['qemu-dependencies-sha'],
    } : undefined;
    if (simulate && !simulateQemu) {
        simulation.pinSimulationTools(simulationTools);
        simulation.pinGhdlRuntime(ghdlRuntime.path, ghdlRuntime.digest);
    }
    const archive = archiveTools();
    const node = regular(process.execPath);
    const hostPins = Object.entries({ node, ...archive }).map(([name, filename]) => [name, filename, sha256File(filename)]);
    const work = args.work;
    requireThat(path.isAbsolute(work) && !statIfPresent(work), 'managed work root must be fresh and absolute');
    if (capacity || simulate) requireThat(path.join(fs.realpathSync(path.dirname(work)), path.basename(work)) === work,
        'delegated or simulation work root must be canonical');
    requireThat(!statIfPresent(args.output), 'firmware destination already exists');
    fs.mkdirSync(work, { mode: 0o700 });
    const stage = path.join(work, 'source');
    // Full-CLI native admission always selects src as well as the explicit source root.
    const outputRoot = path.join(stage, FIRMWARE_STAGE);
    const source = direct ? path.join(work, 'generated') : fs.realpathSync(args.source);
    const directLogic = direct ? authority.inventory.filter(name => name.startsWith(FIRMWARE + '/logic')) : [];
    if (direct) {
        const prepared = path.join(work, 'generator-source');
        const inputs = [DIRECT_GENERATOR, FIRMWARE + '/entry.spl', ...directLogic];
        for (const name of inputs) {
            const destination = path.join(prepared, name);
            fs.mkdirSync(path.dirname(destination), { recursive: true });
            fs.copyFileSync(path.join(authority.checkout, name), destination, fs.constants.COPYFILE_EXCL);
        }
        verifyGitInputs({ ...authority, stage: prepared, inventory: inputs });
        const shellEnv = {
            PATH: [path.dirname(local.shell), path.dirname(local.sed)].join(path.delimiter),
            LC_ALL: 'C',
            NVME_RV32_STAGE_SED: portable(local.sed),
        };
        if (WINDOWS) shellEnv.SystemRoot = process.env.SystemRoot || 'C:/Windows';
        checked([local.shell, DIRECT_GENERATOR, '--managed-direct-inputs', portable(source), profile.name],
            { cwd: prepared, env: shellEnv, stdio: 'inherit' });
        verifyGitInputs({ ...authority, stage: prepared, inventory: inputs });
    }
    fs.mkdirSync(outputRoot, { recursive: true });
    const generated = generatedSources(source, direct);
    if (direct) {
        const expected = directLogic.filter(name => !name.endsWith('/logic_check.spl')).map(name => path.basename(name));
        expected.push(path.basename(entry));
        requireThat(JSON.stringify(generated.map(([name]) => name)) === JSON.stringify(expected.sort()),
            'generated direct firmware source inventory does not match the admitted source revision');
    }
    requireThat(generated.some(([name]) => name === path.basename(entry)), 'generated firmware entry is missing');
    for (const [name, digest] of generated) {
        const destination = path.join(outputRoot, name);
        fs.copyFileSync(path.join(source, name), destination, fs.constants.COPYFILE_EXCL);
        pinned(destination, digest);
    }
    const directLinkInputs = [];
    if (direct) {
        for (const name of [DIRECT_START, DIRECT_LINKER]) {
            const filename = path.join(stage, name);
            fs.mkdirSync(path.dirname(filename), { recursive: true });
            fs.copyFileSync(path.join(authority.checkout, name), filename, fs.constants.COPYFILE_EXCL);
            directLinkInputs.push([name, sha256File(regular(filename))]);
        }
    }
    fs.mkdirSync(path.join(stage, 'scripts/check'), { recursive: true });
    for (const name of [SCRIPT, GIT_VERIFIER]) fs.copyFileSync(path.join(authority.checkout, name), path.join(stage, name));
    verifyGitInputs({ ...authority, stage, inventory: [SCRIPT, GIT_VERIFIER, ...directLinkInputs.map(([name]) => name)] });
    fs.copyFileSync(local.compiler, path.join(stage, COMPILER));
    const inventory = [SCRIPT, GIT_VERIFIER, COMPILER, ...generated.map(([name]) => `${FIRMWARE_STAGE}/${name}`),
        ...directLinkInputs.map(([name]) => name)].sort();
    fs.writeFileSync(path.join(stage, 'inputs.txt'), `${inventory.join('\n')}\n`, { flag: 'wx' });
    fs.writeFileSync(path.join(stage, 'links.txt'), '', { flag: 'wx' });
    const manifest = path.join(work, 'job.sdn');
    const state = path.join(work, 'state');
    const published = path.join(work, 'published');
    fs.mkdirSync(state);
    fs.mkdirSync(published);
    const workerArgs = [SCRIPT, profile?.worker ?? 'worker', '--compiler', COMPILER, '--compiler-sha', args['compiler-sha'],
        '--runtime', path.resolve(args.runtime), '--archiver', archive.archiver, '--archiver-sha', sha256File(archive.archiver)];
    const workerTools = ['tools', 'snapshot', 'ar', 'linker', ...(direct ? DIRECT_EXECUTION_PINS : [])];
    for (const key of workerTools) workerArgs.push(`--${key}`, local[key], `--${key}-sha`, args[`${key}-sha`]);
    if (direct) {
        const entryDigest = generated.find(([name]) => name === path.basename(entry))[1];
        workerArgs.push('--startup-sha', directLinkInputs[0][1], '--script-sha', directLinkInputs[1][1],
            '--source-revision', authority.revision, '--source-tree', authority.tree, '--entry-sha', entryDigest);
    }
    checked([local.writer, '--job-from-inventory', portable(local.template), portable(node), portable(stage), task, 'native', BUNDLE, 'inputs.txt',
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
    const receipt = path.join(state, 'receipts', `${task}.sdn`);
    verifyReceipt(receipt, bundle, task);
    const [nativeArchive, obj, log, ...directArtifacts] = readArchive(bundle, archive.extractor, direct);
    let firmwareLayout;
    if (direct) {
        const [startupObject, executable] = directArtifacts;
        verifyElf(startupObject);
        const retained = path.join(work, profile === DIRECT_PROFILES.nand ? 'verified-nand.elf' : 'verified-' + profile.name + '.elf');
        fs.writeFileSync(retained, executable, { flag: 'wx' });
        firmwareLayout = verifyNandElf(executable, checked([local.nm, '--defined-only', '--format=posix', retained]),
            profile !== DIRECT_PROFILES.nand);
        verifyDirectStartupReceipt(log, profile, local.clang);
    }
    verifyNativeArchive(nativeArchive);
    verifyElf(obj);
    compilerReceipt(log, undefined, entry);
    fs.writeFileSync(path.join(work, LOG), log, { flag: 'wx' });
    for (const [key, filename] of Object.entries(local)) pinned(filename, args[`${key}-sha`]);
    for (const [, filename, digest] of hostPins) pinned(filename, digest);
    const current = sourceAuthority(authority.checkout, !!capacity, direct);
    requireThat(current.revision === authority.revision && current.tree === authority.tree &&
        current.gitSha256 === authority.gitSha256 && current.git === authority.git,
        'recipe source or Git authority changed while the managed task ran');
    requireThat(JSON.stringify(generated) === JSON.stringify(generatedSources(source, direct)),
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
        ...(direct ? [
            `profile: "${profile.name}"`, `entry: "${entry}"`, `recipe_tree_sha: "${authority.tree}"`,
            `startup_defines: "${profile.defines.join(' ')}"`,
            `startup_asm_sha256: "${directLinkInputs[0][1]}"`, `linker_script_sha256: "${directLinkInputs[1][1]}"`,
            `startup_object_sha256: "${createHash('sha256').update(directArtifacts[0]).digest('hex')}"`,
            `linked_elf_sha256: "${createHash('sha256').update(directArtifacts[1]).digest('hex')}"`,
        ] : [`section_limit: "${args['section-limit']}"`, `real_sections: ${args['real-sections']}`]),
        ...qualificationPins.map(key => `${key}_sha256: "${args[`${key}-sha`]}"`),
        ...hostPins.concat([['git', authority.git, authority.gitSha256]]).map(([name, , digest]) => `${name}_sha256: "${digest}"`),
        `manifest_sha256: "${manifestDigest}"`, `receipt_sha256: "${sha256File(receipt)}"`, ...capacityFields,
        `archive_sha256: "${createHash('sha256').update(nativeArchive).digest('hex')}"`,
        `object_sha256: "${createHash('sha256').update(obj).digest('hex')}"`, 'generated_sources:',
        ...generated.map(([name, digest]) => `  "${FIRMWARE_STAGE}/${name}": "${digest}"`),
    ];
    const qualification = path.join(work, 'qualification.sdn');
    fs.writeFileSync(qualification, `${fields.join('\n')}\n`, { flag: 'wx' });
    fs.writeFileSync(args.output, direct ? directArtifacts[1] : obj, { flag: 'wx' });
    console.log(`managed RV32 ${profile ? profile.name + " ELF" : "object"} verified: ${work}`);
    if (simulate) {
        const approved = {
            qualification: qualification,
            manifest: manifest,
            task_receipt: receipt,
            bundle: bundle,
            verification: path.join(work, 'verify.log'),
            compiler_log: path.join(work, LOG),
        };
        const approvedDigests = Object.fromEntries(Object.entries(approved).map(([key, file]) => [key, sha256File(regular(file))]));
        const executable = directArtifacts[1];
        const expectedElfSha256 = createHash('sha256').update(executable).digest('hex');
        const inputs = { authority, work, executable, expectedElfSha256, toolAuthority: simulationTools, ghdlRuntime };
        if (simulateQemu) {
            const result = simulation.runQemuHostSimulation({
                ...inputs, qualification, qualificationSha256: approvedDigests.qualification, runtime: qemuRuntime,
            });
            for (const [key, file] of Object.entries(approved)) pinned(file, approvedDigests[key]);
            verifyGitInputs({ ...authority, inventory: simulationInputs });
            const simulationReceipt = simulation.encodeQemuHostReceipt(
                authority, expectedElfSha256, simulationTools, qemuRuntime, approvedDigests, result);
            fs.writeFileSync(path.join(work, 'qemu-host-simulation', 'receipt.sdn'), simulationReceipt, { flag: 'wx' });
            console.log('STATUS: PASS RV32 managed QEMU-host qualification (simulation only)');
            return;
        }
        const result = simulateService
            ? simulation.runResidentServiceSimulation({
                ...inputs, qualification, qualificationSha256: approvedDigests.qualification,
            })
            : simulation.runNandSimulations({
                ...inputs, expectedAxiTraceBase: 0x10000000 + (firmwareLayout.nandRamStart - 0x80000000),
            });
        for (const [key, file] of Object.entries(approved)) pinned(file, approvedDigests[key]);
        verifyGitInputs({ ...authority, inventory: simulationInputs });
        const encodeReceipt = simulateService ? simulation.encodeResidentServiceReceipt : simulation.encodeSimulationReceipt;
        const simulationReceipt = encodeReceipt(
            authority.revision, expectedElfSha256, simulationTools, approvedDigests, result);
        fs.writeFileSync(path.join(work, 'simulation', 'receipt.sdn'), simulationReceipt, { flag: 'wx' });
        console.log(simulateService
            ? 'STATUS: PASS RV32 resident-service GHDL qualification (simulation only)'
            : 'STATUS: PASS RV32 NAND four-lane GHDL qualification (simulation only)');
    }
}

function main([mode, ...argv]) {
    if (mode === 'verify-linked') {
        requireThat(argv.length === 2, 'verify-linked requires ELF and evidence paths');
        const elf = regular(argv[0]);
        verifyElf(fs.readFileSync(elf), 2);
        fs.writeFileSync(argv[1], `linked_elf_sha256: "${sha256File(elf)}"\n`, { flag: 'wx' });
        return;
    }
    const match = /^(qualify|worker)-(nand|service|qemu-host)$/.exec(mode ?? '');
    const profile = match ? DIRECT_PROFILES[match[2]] : undefined;
    const direct = profile !== undefined;
    const worker = mode === 'worker' || match?.[1] === 'worker';
    const simulationOption = worker ? undefined
        : profile === DIRECT_PROFILES.nand ? 'simulate'
        : profile === DIRECT_PROFILES.service ? 'simulate-service'
        : profile === DIRECT_PROFILES['qemu-host'] ? 'simulate-qemu-host' : undefined;
    requireThat(direct || worker || mode === 'qualify',
        'usage: check-nvme-rv32-managed.cjs qualify|worker|qualify-nand|worker-nand|qualify-service|worker-service|qualify-qemu-host|worker-qemu-host|verify-linked');
    const pins = worker ? [...EXECUTION_PINS, 'archiver'] : [...QUALIFICATION_PINS];
    if (direct) pins.push(...DIRECT_EXECUTION_PINS, ...(worker ? [] : DIRECT_GENERATION_PINS));
    const names = [...pins.flatMap(key => [key, key + '-sha']), 'runtime'];
    if (!worker) {
        names.push('work', 'output', 'timeout-seconds', 'memory-bytes', ...(direct ? [] : ['source', 'section-limit', 'real-sections']));
    } else if (direct) {
        names.push('startup-sha', 'script-sha', 'source-revision', 'source-tree', 'entry-sha');
    }
    const options = Object.fromEntries(names.map(name => [name, { type: 'string' }]));
    if (!worker) options['linux-delegated-cgroup'] = { type: 'string', multiple: true };
    const simulationNames = simulationOption === 'simulate-qemu-host'
        ? [...QEMU_SIMULATION_PINS.flatMap(key => [key, key + '-sha']), 'gdb-lib', 'gdb-data', 'gdb-data-sha', 'qemu-dependencies-sha']
        : [...GHDL_SIMULATION_PINS, 'ghdl-runtime'].flatMap(key => [key, key + '-sha']);
    if (simulationOption) {
        options[simulationOption] = { type: 'boolean' };
        for (const key of simulationNames) options[key] = { type: 'string' };
    }
    const { values } = parseArgs({ args: argv, options });
    if (simulationOption) {
        if (values[simulationOption]) names.push(...simulationNames);
        else requireThat(simulationNames.every(name => values[name] === undefined), 'simulation tools require --' + simulationOption);
    }
    const missing = names.find(name => name === 'section-limit' ? values[name] === undefined : !values[name]);
    requireThat(missing === undefined, 'missing required option --' + missing);
    if (worker) {
        runWorker(values, profile);
        return;
    }
    const timeout = Number(values['timeout-seconds']);
    requireThat(/^[0-9]+$/.test(values['timeout-seconds']) && timeout >= 1 && timeout <= 3600 &&
        /^[0-9]+$/.test(values['memory-bytes']) && BigInt(values['memory-bytes']) > 0,
    'positive memory and 1–3600 s work budgets are required');
    if (!direct) requireThat(/^[0-9]*$/.test(values['section-limit']) && /^[01]$/.test(values['real-sections']),
        'invalid firmware sections');
    qualify(values, profile);
}

module.exports = { compilerReceipt, verifyElf, verifyReceipt, sourceAuthority, createArchive, readArchive, combineArchive, verifyNandElf,
    DIRECT_PROFILES, directStartupArgs, verifyDirectStartupReceipt };

if (require.main === module) {
    try {
        main(process.argv.slice(2));
    } catch (error) {
        console.error(`managed RV32 firmware: ${error.message}`);
        process.exitCode = 1;
    }
}
