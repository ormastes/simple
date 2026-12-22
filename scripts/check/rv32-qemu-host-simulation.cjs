'use strict';

const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const { sha256File, verifyGitInputs } = require('./git-input-verifier.cjs');
const { pinSimulationElf: pin, ghdlRuntimeInventory, verifyManagedDirectHandoff } = require('./rv32-nand-simulation.cjs');

const SCRIPT = 'scripts/check/rv32-qemu-host-simulation.cjs';
const RUNNER = 'scripts/qemu/qemu_rv32_nvme_fw_in_loop.shs';
const SOURCES = [RUNNER, 'scripts/qemu/rv32-nvme-gdb-probe.shs', 'scripts/fpga/rv32-bram-elf.shs'];
const PROFILE = 'qemu-host';
const DEFINES = '-DNVME_RV32_SERVICE=1 -DNVME_RV32_QEMU_HOST=1';
const WORK = 'build/qemu/rv32_nvme_fw_in_loop';
const PASS = 'STATUS: PASS rv32-nvme-qemu-host-parity firmware=real transport=qemu-gdb-mailbox';
const COMMANDS = [
    ['create-cq', '0001'], ['create-sq', '0002'], ['identify', '0003'], ['write', '0010'], ['flush', '0011'],
    ['recovery-read', '0012'], ['prevent-read-1', '0013'], ['prevent-read-2', '0014'], ['prevent-read-3', '0015'],
    ['prevent-read-4', '0016'],
].map(([label, cid]) => `QEMU_NVME_CMD_PASS label=${label} cid=0x${cid}`);
const TERMINAL = 'RV32_NVME_QEMU_HOST_PASS write=erase+program recovery=1 refresh=2 remap=1 reads=4';
const TOOL_KEYS = ['qemu', 'gdb', 'readobj', 'awk', 'timeout-tool', 'unshare', 'ip', 'ss', 'ldd'];
const HOST_PATH = '/usr/sbin:/usr/bin:/bin';

function requireThat(condition, message) {
    if (!condition) throw new Error(message);
}

function digest(data) {
    return createHash('sha256').update(data).digest('hex');
}

function text(filename) {
    requireThat(fs.lstatSync(filename).isFile() && fs.realpathSync(filename) === filename,
        'QEMU evidence is not a canonical regular file: ' + filename);
    return fs.readFileSync(filename, 'utf8');
}

function simulationInputs() {
    return [SCRIPT, 'scripts/check/rv32-nand-simulation.cjs', ...SOURCES];
}

function verifyQemuHostHandoff(args) {
    verifyManagedDirectHandoff(args, PROFILE, DEFINES);
    return RUNNER;
}

function pinTools(authority) {
    const tools = {};
    for (const key of [...TOOL_KEYS, 'shell', 'nm']) {
        const entry = authority[key];
        requireThat(entry && path.isAbsolute(entry.path), 'missing absolute QEMU tool authority: ' + key);
        tools[key] = pin(entry.path, entry.digest);
        fs.accessSync(tools[key], fs.constants.X_OK);
    }
    requireThat(path.basename(tools.qemu) === 'qemu-system-riscv32' &&
        ['gdb', 'gdb-multiarch'].includes(path.basename(tools.gdb)), 'expected platform RV32 QEMU and GNU GDB binaries');
    return tools;
}

function commandOutput(tools, binary, args, extraEnv = {}) {
    const result = spawnSync(tools['timeout-tool'], ['-k', '5s', '15s', binary, ...args], {
        env: { PATH: HOST_PATH, LC_ALL: 'C', ...extraEnv }, encoding: 'utf8', maxBuffer: 1024 * 1024,
    });
    requireThat(result.status === 0, 'pinned QEMU host tool failed: ' + binary);
    return result.stdout;
}

function dependencyRows(output, name) {
    const rows = [];
    for (const line of output.trim().split('\n')) {
        if (/^\s*linux-vdso\.so\.1\s+\(0x[0-9a-f]+\)\s*$/.test(line)) continue;
        const match = /^\s*(?:([^\s]+) => )?(\/[^\s]+)\s+\(0x[0-9a-f]+\)\s*$/.exec(line);
        requireThat(match, 'unresolved or malformed linked dependency: ' + name);
        const file = fs.realpathSync(match[2]);
        requireThat(fs.lstatSync(file).isFile(), 'linked dependency is not a file: ' + file);
        rows.push([name, match[1] || match[2], match[2], file, sha256File(file)].join('\t'));
    }
    requireThat(rows.length > 0, 'empty linked dependencies: ' + name);
    return rows.sort();
}

function pinRuntime(tools, runtime) {
    requireThat(path.isAbsolute(runtime.gdbLib) && !/[\s:]/.test(runtime.gdbLib) &&
        fs.lstatSync(runtime.gdbLib).isDirectory() && fs.realpathSync(runtime.gdbLib) === runtime.gdbLib,
    'GDB library search must be one canonical private directory');
    const data = ghdlRuntimeInventory(runtime.gdbData);
    requireThat(digest(data) === runtime.gdbDataSha256, 'GDB data inventory SHA-256 mismatch');
    const records = [];
    for (const name of ['qemu', 'gdb']) {
        // Inspect already-pinned host tools only. Never invoke ldd on a candidate ELF.
        const header = commandOutput(tools, tools.readobj, ['--elf-output-style=GNU', '-h', '-l', tools[name]]);
        requireThat(/Class:\s+ELF64\b/.test(header) && /Machine:\s+Advanced Micro Devices X86-64\b/.test(header) &&
            header.includes('[Requesting program interpreter: /lib64/ld-linux-x86-64.so.2]'),
        'unexpected host tool ELF loader: ' + name);
        const env = name === 'gdb' ? { LD_LIBRARY_PATH: runtime.gdbLib } : {};
        records.push(...dependencyRows(commandOutput(tools, tools.ldd, [tools[name]], env), name));
    }
    const dependencies = records.sort().join('\n') + '\n';
    requireThat(digest(dependencies) === runtime.dependencySha256, 'QEMU/GDB linked dependency SHA-256 mismatch');
    return { data, dependencies };
}

const NAMESPACE = [
    'set -eu',
    '"$1" link set dev lo up',
    '"$1" -brief address > namespace.address',
    'test "$(awk \'END { print NR }\' namespace.address)" -eq 1',
    'grep -Eq \'^lo[[:space:]]+UNKNOWN[[:space:]]+127[.]0[.]0[.]1/8\' namespace.address',
    '"$2" -H -lnt > listeners-before.log',
    'test ! -s listeners-before.log',
    'rc=0',
    '"$3" "$4" || rc=$?',
    '"$2" -H -lnt > listeners-after.log',
    'test ! -s listeners-after.log || exit 1',
    'exit "$rc"',
].join('\n');

function verifyQemuHostEvidence(directory, elfSha256, exitCode) {
    const work = path.join(directory, WORK);
    const wrapperPath = path.join(directory, 'wrapper.log');
    const exitPath = path.join(directory, 'wrapper.exit');
    requireThat(exitCode === 0 && text(exitPath) === '0\n', 'QEMU host wrapper failed');
    const wrapper = text(wrapperPath);
    const records = wrapper.split('\n').filter(line =>
        /^(?:QEMU_NVME_CMD_PASS|RV32_NVME_QEMU_HOST_PASS|STATUS: PASS)/.test(line));
    requireThat(JSON.stringify(records) === JSON.stringify([...COMMANDS, TERMINAL, PASS]) &&
        !/^STATUS: FAIL/m.test(wrapper), 'missing, contradictory or unordered QEMU host results');
    const stopped = path.join(work, 'qemu-teardown.txt');
    const qemuLog = path.join(work, 'qemu.log');
    requireThat(text(stopped) === 'term_requested=1\nwait_status=0\n' &&
        /^qemu-system-riscv32: terminating on signal 15 from pid [1-9][0-9]*\b/m.test(text(qemuLog)),
    'missing intentional QEMU stop and successful reap');
    const before = path.join(directory, 'listeners-before.log');
    const after = path.join(directory, 'listeners-after.log');
    requireThat(text(before) === '' && text(after) === '', 'private QEMU namespace had an unexpected listener');
    const firmware = pin(path.join(work, 'firmware.elf'), elfSha256);
    const sha = path.join(work, 'firmware.sha256');
    requireThat(text(sha) === elfSha256 + '  ' + firmware + '\n', 'QEMU wrapper did not bind the staged firmware');
    const readRoots = fs.readdirSync(work).filter(name => /^gdb-reads\.[A-Za-z0-9]+$/.test(name));
    requireThat(readRoots.length === 1, 'missing or repeated QEMU GDB read directory');
    const reads = path.join(work, readRoots[0]);
    const probes = fs.readdirSync(reads).sort();
    // Two reads per command (ready + status), plus 13 identification, data and NAND counters.
    requireThat(probes.length >= COMMANDS.length * 2 + 13, 'missing QEMU GDB reads');
    const artifacts = [wrapperPath, exitPath, stopped, qemuLog, before, after, sha, path.join(directory, 'namespace.address')];
    for (const probe of probes) {
        requireThat(/^read\.[A-Za-z0-9]+$/.test(probe), 'invalid QEMU GDB probe directory');
        const folder = path.join(reads, probe);
        const raw = path.join(folder, 'gdb.status');
        const stdout = path.join(folder, 'gdb.stdout');
        requireThat(text(raw) === '0\n' && text(stdout).split('\n')
            .filter(line => line === 'RV32_NVME_GDB_DETACHED').length === 1, 'failed or incomplete QEMU GDB probe');
        artifacts.push(raw, stdout, path.join(folder, 'gdb.stderr'), path.join(folder, 'request.gdb'));
    }
    return { reads: probes.length, artifacts: Object.fromEntries(artifacts.map(file => {
        text(file);
        return [path.relative(directory, file), sha256File(file)];
    })) };
}

function shellQuote(value) {
    return "'" + value.replaceAll("'", "'\\''") + "'";
}

function runQemuHostSimulation(args) {
    requireThat(process.platform === 'linux' && process.arch === 'x64', 'managed QEMU-host simulation needs Linux x86-64');
    const runner = verifyQemuHostHandoff(args);
    const { authority, work, executable, expectedElfSha256, toolAuthority, runtime } = args;
    verifyGitInputs({ ...authority, inventory: simulationInputs() });
    const tools = pinTools(toolAuthority);
    const directory = path.join(work, 'qemu-host-simulation');
    fs.mkdirSync(directory, { mode: 0o700 });
    for (const name of SOURCES) {
        const file = path.join(directory, name);
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.copyFileSync(path.join(authority.checkout, name), file, fs.constants.COPYFILE_EXCL);
    }
    verifyGitInputs({ ...authority, stage: directory, inventory: SOURCES });
    const firmware = path.join(directory, 'verified-qemu-host.elf');
    fs.writeFileSync(firmware, executable, { mode: 0o400, flag: 'wx' });
    const search = path.join(directory, 'tools');
    fs.mkdirSync(search, { mode: 0o700 });
    const aliases = { 'qemu-system-riscv32': tools.qemu, 'llvm-readobj': tools.readobj, awk: tools.awk };
    for (const [name, destination] of Object.entries(aliases)) fs.symlinkSync(destination, path.join(search, name));
    requireThat(!/\s/.test(tools.shell), 'pinned shell path is not usable by the GDB launcher');
    const gdb = path.join(directory, 'gdb-rv32');
    fs.writeFileSync(gdb, '#!' + tools.shell + '\nLD_LIBRARY_PATH=' + shellQuote(runtime.gdbLib) +
        ' DEBUGINFOD_URLS= exec ' + shellQuote(tools.gdb) + ' --data-directory=' + shellQuote(runtime.gdbData) +
        ' -iex \'set auto-load off\' "$@"\n',
    { mode: 0o500, flag: 'wx' });
    const gdbLauncherSha256 = sha256File(gdb);
    const tmp = path.join(directory, 'tmp');
    fs.mkdirSync(tmp, { mode: 0o700 });
    const command = [tools['timeout-tool'], '-k', '5s', '180s', tools.unshare, '--user', '--map-root-user',
        '--net', '--pid', '--fork', '--mount-proc', '--kill-child=SIGKILL',
        tools.shell, '-c', NAMESPACE, 'managed-qemu-host', tools.ip, tools.ss, tools.shell, runner];
    const env = { PATH: search + ':' + HOST_PATH, LC_ALL: 'C', TMPDIR: tmp,
        FW_ELF: firmware, GDB: gdb, NM: tools.nm, QEMU_MANAGED_RECEIPT: '1' };
    const wrapperLog = fs.openSync(path.join(directory, 'wrapper.log'), 'wx');
    let result;
    let provenance;
    function verifyInputs() {
        pin(firmware, expectedElfSha256);
        pin(gdb, gdbLauncherSha256);
        for (const [name, destination] of Object.entries(aliases)) {
            requireThat(fs.readlinkSync(path.join(search, name)) === destination, 'changed pinned QEMU alias: ' + name);
        }
        verifyGitInputs({ ...authority, stage: directory, inventory: SOURCES });
        verifyQemuHostHandoff(args);
    }
    try {
        verifyInputs();
        provenance = pinRuntime(pinTools(toolAuthority), runtime);
        result = spawnSync(command[0], command.slice(1), {
            cwd: directory, env, stdio: ['ignore', wrapperLog, wrapperLog],
        });
        fs.writeFileSync(path.join(directory, 'wrapper.exit'),
            (result.status === null ? 'signal=' + (result.signal || 'unavailable') : String(result.status)) + '\n',
        { flag: 'wx' });
    } finally {
        fs.closeSync(wrapperLog);
        verifyInputs();
        if (provenance) pinRuntime(pinTools(toolAuthority), runtime);
    }
    if (result.error) throw result.error;
    const checked = verifyQemuHostEvidence(directory, expectedElfSha256, result.status);
    fs.writeFileSync(path.join(directory, 'linked-dependencies.tsv'), provenance.dependencies, { flag: 'wx' });
    fs.writeFileSync(path.join(directory, 'gdb-data.tsv'), provenance.data, { flag: 'wx' });
    return { ...checked, command, gdbLauncherSha256 };
}

function encodeQemuHostReceipt(authority, elf, tools, runtime, producer, result) {
    const quote = JSON.stringify;
    return [
        'format: "rv32-qemu-host-simulation-v1"', 'result: "pass"', 'executed_count: 1',
        'source_sha: ' + quote(authority.revision), 'source_tree_sha: ' + quote(authority.tree),
        'profile: "qemu-host"', 'target: "riscv32-unknown-none"', 'transport: "qemu-gdb-mailbox"',
        'linked_elf_sha256: ' + quote(elf), 'gdb_read_count: ' + result.reads,
        'gdb_launcher_sha256: ' + quote(result.gdbLauncherSha256),
        'linked_dependencies_sha256: ' + quote(runtime.dependencySha256), 'gdb_data_sha256: ' + quote(runtime.gdbDataSha256),
        'producer_sha256:', ...Object.entries(producer).map(([name, sha]) => '  ' + name + ': ' + quote(sha)),
        'tools:', ...Object.entries(tools).flatMap(([name, tool]) =>
            ['  ' + quote(name) + ':', '    path: ' + quote(tool.path), '    sha256: ' + quote(tool.digest)]),
        'argv:', ...result.command.map((argument, index) => '  arg_' + index + ': ' + quote(argument)),
        'evidence_sha256:', ...Object.entries(result.artifacts).map(([file, sha]) => '  ' + quote(file) + ': ' + quote(sha)),
    ].join('\n') + '\n';
}

module.exports = { TOOL_KEYS, simulationInputs, verifyQemuHostHandoff, verifyQemuHostEvidence,
    runQemuHostSimulation, encodeQemuHostReceipt, dependencyRows, pinTools };
