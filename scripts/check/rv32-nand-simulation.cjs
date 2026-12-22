'use strict';

const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const { sha256File, verifyGitInputs } = require('./git-input-verifier.cjs');

const SCRIPT = 'scripts/check/rv32-nand-simulation.cjs';
const FPGA = 'scripts/fpga/';
const RTL = 'examples/09_embedded/fpga_riscv/rtl/';
const RUNNER_PINS = ['ghdl', 'readobj', 'awk', 'timeout-tool'];
const PHASES = '-a 0\n-e 0\n-r 0\n';
const TIMEOUT_SECONDS = 180;
const NAND_MARKERS = [
    'NAND STARTUP PASS', 'NAND ADMINQ PASS', 'NAND IOQ PASS', 'NAND ERASE PASS', 'NAND PROGRAM PASS',
    'NAND READ PASS', 'NAND PREVENT PASS', 'NAND EVIDENCE D1 U1 F5 C3 T1 M1 Q3 X2 S1 PASS',
    'NAND RECOVERY PASS', 'ALL RV32 NVME FW CHECKS PASS',
];
const LANES = [
    {
        id: 'exact-bram', script: 'ghdl_rv32_nvme_fw.shs', args: ['--full-nand'], helper: 'rv32-bram-elf.shs',
        rtl: ['rv32_exec_core.vhd', 'tb_rv32_nvme_fw_smoke.vhd', 'nvme_fw_rv32_bram.ld'],
        log: 'build/ghdl/rv32_nvme_fw/sim.log', status: 'build/ghdl/rv32_nvme_fw/sim.status',
        pass: /^STATUS: PASS ghdl-rv32-nvme-fw /m,
    },
    {
        id: 'axi-ram-garbage', script: 'ghdl_rv32_nvme_axi_ram.shs', child: 'ghdl_rv32_k26_ddr_boot.shs',
        rtl: ['rv32_exec_core_axi.vhd', 'rv32_axi4_mem_adapter.vhd', 'rv32_nvme_axi.vhd', 'rv32_ctrl_obs_slave.vhd',
            'soc_top_rv32_k26_ddr.vhd', 'tb_rv32_k26_ddr_boot.vhd'],
        garbage: '1', log: 'build/ghdl/rv32_k26_ddr_boot_garbage/sim.log',
        pass: /^RV32_NVME_AXI_RAM_PASS trace=0x[0-9A-F]{8} bytes=256$/m,
    },
    ...['clean', 'garbage'].map(fill => ({
        id: 'synth-bram-' + fill, script: 'ghdl_rv32_nvme_bram_soc.shs',
        rtl: ['rv32_exec_core_axi.vhd', 'rv32_bram_soc.vhd', 'tb_rv32_nvme_bram_soc.vhd'],
        garbage: fill === 'garbage' ? '1' : '0',
        log: 'build/test-artifacts/nvme_rv32_bram_soc/' + fill + '/sim.log',
        status: 'build/test-artifacts/nvme_rv32_bram_soc/' + fill + '/sim.status',
        pass: /^STATUS: PASS ghdl-rv32-nvme-bram-soc /m,
    })),
];
const SERVICE_LANE = {
    id: 'resident-service', script: 'ghdl_rv32_nvme_fw_in_loop.shs', helper: 'rv32-bram-elf.shs',
    rtl: ['rv32_exec_core_axi.vhd', 'rv32_axi4_mem_adapter.vhd', 'rv32_nvme_axi.vhd', 'tb_rv32_nvme_fw_in_loop.vhd'],
    log: 'build/ghdl/rv32_nvme_fw_in_loop/sim.log', status: 'build/ghdl/rv32_nvme_fw_in_loop/sim.status',
    pass: /^STATUS: PASS rv32-nvme-fw-in-loop firmware=real transport=axi-ram$/m,
};

function requireThat(condition, message) {
    if (!condition) throw new Error(message);
}

function regular(filename) {
    requireThat(fs.lstatSync(filename).isFile() && fs.realpathSync(filename) === filename,
        'simulation input or evidence must be a canonical regular file: ' + filename);
    return filename;
}

function pin(filename, digest) {
    requireThat(/^[a-f0-9]{64}$/.test(digest || '') && sha256File(regular(filename)) === digest,
        'simulation SHA-256 mismatch: ' + filename);
    return filename;
}

function lines(text) {
    return text.replace(/\r\n/g, '\n').split('\n');
}

function inventory(lane) {
    return [FPGA + lane.script, ...(lane.child ? [FPGA + lane.child] : []),
        ...(lane.helper ? [FPGA + lane.helper] : []), ...lane.rtl.map(name => RTL + name)];
}

function simulationInputs() {
    return [...new Set([SCRIPT, ...LANES.flatMap(inventory)])].sort();
}

function residentServiceInputs() {
    return [SCRIPT, ...inventory(SERVICE_LANE)].sort();
}

function createFreshLane(root, id) {
    const result = path.join(root, id);
    fs.mkdirSync(result, { mode: 0o700 });
    return result;
}

function pinSimulationTools(authority) {
    const tools = {};
    for (const key of [...RUNNER_PINS, 'shell', 'sed', 'objcopy', 'nm', 'linker']) {
        const tool = authority[key];
        requireThat(tool && path.isAbsolute(tool.path), 'missing absolutely pinned simulation tool: ' + key);
        tools[key] = pin(tool.path, tool.digest);
    }
    return tools;
}

function ghdlRuntimeInventory(directory) {
    requireThat(path.isAbsolute(directory) && fs.lstatSync(directory).isDirectory() &&
        fs.realpathSync(directory) === directory, 'GHDL runtime must be a canonical directory');
    const files = [];
    function collect(folder, prefix) {
        for (const entry of fs.readdirSync(folder, { withFileTypes: true })) {
            requireThat(!/[\t\r\n]/.test(entry.name), 'invalid GHDL runtime inventory path');
            const filename = path.join(folder, entry.name);
            const name = prefix + entry.name;
            if (entry.isDirectory()) collect(filename, name + '/');
            else files.push(name + '\t' + sha256File(regular(filename)));
        }
    }
    collect(directory, '');
    requireThat(files.length > 0, 'GHDL runtime inventory is empty');
    return files.sort().join('\n') + '\n';
}

function pinGhdlRuntime(directory, expected) {
    const inventory = ghdlRuntimeInventory(directory);
    requireThat(createHash('sha256').update(inventory).digest('hex') === expected,
        'GHDL runtime inventory SHA-256 mismatch');
    return inventory;
}

function shellQuote(value) {
    return "'" + value.replaceAll("'", "'\\''") + "'";
}

function prepareToolSearch(directory, tools, phaseVariable) {
    requireThat(!/\s/.test(tools.shell) && tools.shell.length < 120, 'pinned shell path is not usable as a launcher interpreter');
    fs.mkdirSync(directory, { mode: 0o700 });
    const aliases = { sh: 'shell', sed: 'sed', awk: 'awk', 'llvm-readobj': 'readobj', 'llvm-objcopy': 'objcopy',
        'llvm-nm': 'nm', 'ld.lld': 'linker' };
    for (const [name, key] of Object.entries(aliases)) fs.symlinkSync(tools[key], path.join(directory, name));
    const launcher = path.join(directory, 'ghdl');
    fs.writeFileSync(launcher, [
        '#!' + tools.shell,
        'case "$1" in -a|-e|-r) ;; *) exit 125 ;; esac',
        'rc=0',
        shellQuote(tools.ghdl) + ' "$@" || rc=$?',
        'printf "%s %s\\n" "$1" "$rc" >> "$' + phaseVariable + '" || exit 125',
        'exit "$rc"',
        '',
    ].join('\n'), { mode: 0o500, flag: 'wx' });
    return { launcher, digest: sha256File(launcher), aliases, directory };
}

function verifyToolSearch(search, tools) {
    pin(search.launcher, search.digest);
    for (const [name, key] of Object.entries(search.aliases)) {
        const filename = path.join(search.directory, name);
        requireThat(fs.lstatSync(filename).isSymbolicLink() && fs.readlinkSync(filename) === tools[key],
            'simulation tool alias changed: ' + name);
    }
}

function readEvidence(filename) {
    return fs.readFileSync(regular(filename), 'utf8');
}

function verifyAxiCheckpoints(log) {
    const records = lines(log);
    function one(prefix) {
        const matches = records.flatMap((line, index) => line.startsWith(prefix) ? [[line, index]] : []);
        requireThat(matches.length === 1, 'missing or repeated AXI checkpoint: ' + prefix);
        return matches[0];
    }
    const [fill, fillIndex] = one('K26_GARBAGE_FILL=');
    const [marker, markerIndex] = one('K26_MARKER_SEEN');
    const [reads, readIndex] = one('K26_TRACE_READS=');
    const [writes, writeIndex] = one('K26_TRACE_WRITES=');
    const [done, doneIndex] = one('K26_DDR_TB_DONE');
    requireThat(fill === 'K26_GARBAGE_FILL=1' && marker === 'K26_MARKER_SEEN' && done === 'K26_DDR_TB_DONE' &&
        !records.includes('K26_MARKER_NOT_SEEN') && fillIndex < markerIndex &&
        markerIndex < readIndex && readIndex < writeIndex && writeIndex < doneIndex,
    'AXI garbage-fill or terminal checkpoints contradict the trusted K26 testbench order');
    const readCount = reads.slice('K26_TRACE_READS='.length);
    const writeCount = writes.slice('K26_TRACE_WRITES='.length);
    requireThat(/^[1-9][0-9]*$/.test(readCount), 'missing or invalid AXI counter: K26_TRACE_READS');
    requireThat(/^[1-9][0-9]*$/.test(writeCount), 'missing or invalid AXI counter: K26_TRACE_WRITES');
    return { reads: readCount, writes: writeCount };
}

function verifyLaneEvidence(lane, directory, wrapperExit, expectedAxiTraceBase, expectedElfSha256) {
    requireThat(wrapperExit === 0, 'GHDL simulation wrapper returned nonzero: ' + lane.id);
    const wrapperPath = path.join(directory, 'wrapper.log');
    const phasesPath = path.join(directory, 'ghdl-phases.txt');
    const logPath = path.join(directory, lane.log);
    requireThat(readEvidence(path.join(directory, 'wrapper.exit')) === '0\n',
        'missing or contradictory wrapper exit: ' + lane.id);
    const wrapper = readEvidence(wrapperPath);
    const log = readEvidence(logPath);
    requireThat(readEvidence(phasesPath) === PHASES, 'missing or nonzero GHDL phases: ' + lane.id);
    const diagnostics = /(?:\(assertion (?:error|failure)\)|(?:^|\s)(?:ghdl:\s*)?(?:error|fatal):|simulation failed|STATUS: (?:FAIL|DIVERGENCE)|RESULT: FAIL|RV32_NVME_FW_(?:FAIL_MARKER|STUCK|TIMEOUT)|\bNAND [^\n]*\bFAIL(?:\b|$))/im;
    requireThat(lane.pass.test(wrapper) && !diagnostics.test(wrapper) && !diagnostics.test(log),
        'missing pass or conflicting simulator diagnostics: ' + lane.id);
    const files = [wrapperPath, phasesPath, logPath, path.join(directory, 'wrapper.exit')];
    if (lane.status) {
        const status = path.join(directory, lane.status);
        requireThat(readEvidence(status) === '0\n', 'nonzero or malformed simulator status: ' + lane.id);
        files.push(status);
    }
    if (lane.id === SERVICE_LANE.id) {
        requireThat(lines(wrapper).filter(line => lane.pass.test(line)).length === 1,
            'missing or repeated resident-service wrapper result');
        const location = path.dirname(logPath);
        const staged = pinSimulationElf(path.join(location, 'firmware.elf'), expectedElfSha256);
        const digestPath = path.join(location, 'firmware.sha256');
        requireThat(readEvidence(digestPath) === expectedElfSha256 + '  ' + staged + '\n',
            'resident-service wrapper did not bind the staged firmware');
        files.push(digestPath);
    }
    if (lane.id === 'exact-bram') {
        requireThat(lines(wrapper).filter(line => line.trim() === 'Full NAND testbench watchdog: 15 ms').length === 1,
            'exact BRAM wrapper did not select the full NAND watchdog');
        requireThat(lines(log).filter(line => /\bRV32_NVME_FW_PASS\b/.test(line)).length === 1,
            'missing or repeated exact BRAM terminal marker');
    }
    let axiTrace;
    if (lane.id === 'axi-ram-garbage') {
        requireThat(log.includes('ALL RV32 NVME FW CHECKS PASS'), 'missing AXI RAM firmware marker');
        const checkpoints = verifyAxiCheckpoints(log);
        const pass = [...wrapper.matchAll(/^RV32_NVME_AXI_RAM_PASS trace=(0x[0-9A-F]{8}) bytes=256$/gm)];
        requireThat(pass.length === 1 && Number.parseInt(pass[0][1], 16) === expectedAxiTraceBase,
            'AXI trace window is not the verified ELF NAND RAM range');
        axiTrace = { base: pass[0][1], bytes: 256, ...checkpoints };
    }
    if (lane.id.startsWith('synth-bram-')) {
        const records = lines(log);
        let previous = -1;
        for (const marker of NAND_MARKERS) {
            const positions = records.flatMap((line, index) => line.includes(marker) ? [index] : []);
            requireThat(positions.length === 1 && positions[0] > previous, 'missing, duplicate or unordered NAND marker: ' + marker);
            previous = positions[0];
        }
    }
    const evidence = files.map(filename => ({
        file: path.relative(directory, filename), sha256: sha256File(regular(filename)),
    }));
    return axiTrace ? { evidence, axi_trace: axiTrace } : { evidence };
}

function pinSimulationElf(filename, expected) {
    return pin(filename, expected);
}

function verifyManagedDirectHandoff({ authority, qualification, qualificationSha256, executable, expectedElfSha256 },
    profile, startupDefines) {
    requireThat(/^[a-f0-9]{40}$/.test(authority.revision) && /^[a-f0-9]{40}$/.test(authority.tree),
        profile + ' source identity is invalid');
    const records = lines(fs.readFileSync(pin(qualification, qualificationSha256), 'utf8'));
    const fields = {
        recipe_source_sha: authority.revision, recipe_tree_sha: authority.tree,
        profile, entry: 'src/firmware/nvme_fw_direct_entry.spl',
        target: 'riscv32-unknown-none', backend: 'llvm', startup_defines: startupDefines,
        linked_elf_sha256: expectedElfSha256,
    };
    for (const [name, value] of Object.entries(fields)) {
        const matching = records.filter(line => line.startsWith(name + ':'));
        requireThat(matching.length === 1 && matching[0] === name + ': ' + JSON.stringify(value),
            profile + ' qualification mismatch: ' + name);
    }
    requireThat(createHash('sha256').update(executable).digest('hex') === expectedElfSha256,
        profile + ' simulation ELF differs from the verified BuildRunner result');
}

function verifyResidentServiceHandoff(args) {
    verifyManagedDirectHandoff(args, SERVICE_LANE.id, '-DNVME_RV32_SERVICE=1');
    return SERVICE_LANE;
}

function runNandSimulations(args) {
    requireThat(process.platform === 'linux', 'managed NAND simulation requires Linux');
    requireThat(createHash('sha256').update(args.executable).digest('hex') === args.expectedElfSha256,
        'NAND simulation ELF differs from the verified BuildRunner result');
    return runGhdlLanes(args, LANES, 'NAND_GHDL_PHASES');
}

function runResidentServiceSimulation(args) {
    requireThat(process.platform === 'linux', 'managed resident-service simulation requires Linux');
    const lane = verifyResidentServiceHandoff(args);
    return runGhdlLanes(args, [lane], 'RV32_SERVICE_GHDL_PHASES');
}

function runGhdlLanes({ authority, work, executable, expectedElfSha256, expectedAxiTraceBase, toolAuthority, ghdlRuntime },
    lanes, phaseVariable) {
    const tools = pinSimulationTools(toolAuthority);
    const root = path.join(work, 'simulation');
    fs.mkdirSync(root, { mode: 0o700 });
    const firmware = path.join(root, 'verified-firmware.elf');
    fs.writeFileSync(firmware, executable, { mode: 0o400, flag: 'wx' });
    pinSimulationElf(firmware, expectedElfSha256);
    const search = path.join(root, 'tools');
    const launcher = prepareToolSearch(search, tools, phaseVariable);
    const env = { PATH: search + ':/usr/bin:/bin', LC_ALL: 'C' };
    const version = spawnSync(tools['timeout-tool'], ['-k', '5s', '10s', tools.ghdl, '--version'],
        { env, encoding: 'utf8', maxBuffer: 1024 * 1024 });
    requireThat(version.status === 0 && /^GHDL\b/.test(version.stdout || ''), 'unable to identify pinned GHDL backend');
    const versionPath = path.join(root, 'ghdl-version.txt');
    fs.writeFileSync(versionPath, version.stdout, { flag: 'wx' });
    const config = spawnSync(tools['timeout-tool'], ['-k', '5s', '10s', tools.ghdl, '--disp-config'],
        { env, encoding: 'utf8', maxBuffer: 1024 * 1024 });
    requireThat(config.status === 0 && lines(config.stdout || '').filter(line => line.startsWith('library directory: ')).join('') ===
        'library directory: ' + ghdlRuntime.path, 'GHDL resolved a different runtime library directory');
    const configPath = path.join(root, 'ghdl-config.txt');
    fs.writeFileSync(configPath, config.stdout, { flag: 'wx' });
    fs.writeFileSync(path.join(root, 'ghdl-runtime.tsv'), pinGhdlRuntime(ghdlRuntime.path, ghdlRuntime.digest), { flag: 'wx' });
    const rows = [];
    for (const lane of lanes) {
        const directory = createFreshLane(root, lane.id);
        const sources = inventory(lane);
        for (const name of sources) {
            const destination = path.join(directory, name);
            fs.mkdirSync(path.dirname(destination), { recursive: true });
            fs.copyFileSync(path.join(authority.checkout, name), destination, fs.constants.COPYFILE_EXCL);
        }
        verifyGitInputs({ ...authority, stage: directory, inventory: sources });
        const sourcePins = sources.map(name => ({ file: name, sha256: sha256File(path.join(directory, name)) }));
        const phasePath = path.join(directory, 'ghdl-phases.txt');
        const tmp = path.join(directory, 'tmp');
        fs.mkdirSync(tmp, { mode: 0o700 });
        fs.writeFileSync(phasePath, '', { flag: 'wx' });
        const controls = { FW_ELF: firmware,
            ...(lane.id === SERVICE_LANE.id ? {} : { GARBAGE_FILL: lane.garbage || '0' }),
            NM: tools.nm, OBJCOPY: tools.objcopy, TMPDIR: tmp, [phaseVariable]: phasePath };
        const command = [tools['timeout-tool'], '-k', '5s', String(TIMEOUT_SECONDS) + 's',
            tools.shell, FPGA + lane.script, ...(lane.args || [])];
        const output = fs.openSync(path.join(directory, 'wrapper.log'), 'wx');
        let result;
        try {
            pinSimulationElf(firmware, expectedElfSha256);
            pinSimulationTools(toolAuthority);
            pinGhdlRuntime(ghdlRuntime.path, ghdlRuntime.digest);
            verifyToolSearch(launcher, tools);
            result = spawnSync(command[0], command.slice(1), {
                cwd: directory, env: { ...env, ...controls }, stdio: ['ignore', output, output],
            });
            fs.writeFileSync(path.join(directory, 'wrapper.exit'),
                (result.status === null ? 'signal=' + (result.signal || 'unavailable') : String(result.status)) + '\n',
                { flag: 'wx' });
        } finally {
            fs.closeSync(output);
            pinSimulationElf(firmware, expectedElfSha256);
            pinSimulationTools(toolAuthority);
            pinGhdlRuntime(ghdlRuntime.path, ghdlRuntime.digest);
            verifyToolSearch(launcher, tools);
            verifyGitInputs({ ...authority, stage: directory, inventory: sources });
        }
        if (result.error) throw result.error;
        const checkedLane = verifyLaneEvidence(lane, directory, result.status, expectedAxiTraceBase, expectedElfSha256);
        if (lane.id === 'exact-bram') {
            pinSimulationElf(path.join(directory, 'build/ghdl/rv32_nvme_fw/nvme_fw_rv32_bram.elf'), expectedElfSha256);
        }
        rows.push({ lane: lane.id, argv: command, settings: controls, wrapper_exit: result.status,
            elf_sha256: expectedElfSha256, inputs: sourcePins, ...checkedLane });
    }
    return { backend: 'GHDL', version_sha256: sha256File(versionPath), config_sha256: sha256File(configPath),
        runtime: ghdlRuntime, launcher_sha256: launcher.digest,
        timeout_seconds_per_lane: TIMEOUT_SECONDS, rows };
}

function encodeSimulationReceipt(revision, elfSha256, tools, producer, result) {
    requireThat(result.rows.length === LANES.length && result.rows.every((lane, index) =>
        lane.lane === LANES[index].id && lane.wrapper_exit === 0 && lane.elf_sha256 === elfSha256),
    'simulation receipt requires all four verified NAND lanes');
    return encodeGhdlReceipt(revision, elfSha256, tools, producer, result, 'rv32-nand-ghdl-simulation-v1', 'nand-direct');
}

function encodeResidentServiceReceipt(revision, elfSha256, tools, producer, result) {
    requireThat(result.rows.length === 1 && result.rows[0].lane === SERVICE_LANE.id &&
        result.rows[0].wrapper_exit === 0 && result.rows[0].elf_sha256 === elfSha256,
    'simulation receipt requires one verified resident-service lane');
    return encodeGhdlReceipt(revision, elfSha256, tools, producer, result,
        'rv32-resident-service-ghdl-simulation-v1', SERVICE_LANE.id);
}

function encodeGhdlReceipt(revision, elfSha256, tools, producer, result, format, profile) {
    const string = JSON.stringify;
    const rows = [
        'format: ' + string(format),
        'result: "pass"',
        'executed_count: ' + result.rows.length,
        'source_sha: ' + string(revision),
        'profile: ' + string(profile),
        'target: "riscv32-unknown-none"',
        'compiler_backend: "llvm"',
        'simulator: ' + string(result.backend),
        'ghdl_version_sha256: ' + string(result.version_sha256),
        'ghdl_config_sha256: ' + string(result.config_sha256),
        'ghdl_runtime_path: ' + string(result.runtime.path),
        'ghdl_runtime_inventory_sha256: ' + string(result.runtime.digest),
        'ghdl_launcher_sha256: ' + string(result.launcher_sha256),
        'timeout_seconds_per_lane: ' + result.timeout_seconds_per_lane,
        'linked_elf_sha256: ' + string(elfSha256),
        'producer_sha256:',
        ...Object.entries(producer).map(([name, sha]) => '  ' + name + ': ' + string(sha)),
        'tools:',
    ];
    for (const [name, tool] of Object.entries(tools)) {
        rows.push('  ' + string(name) + ':', '    path: ' + string(tool.path), '    sha256: ' + string(tool.digest));
    }
    rows.push('lanes:');
    for (const lane of result.rows) {
        rows.push('  ' + string(lane.lane) + ':',
            '    wrapper_exit: ' + lane.wrapper_exit,
            '    firmware_sha256: ' + string(lane.elf_sha256),
            ...(lane.axi_trace ? [
                '    axi_trace_base: ' + string(lane.axi_trace.base),
                '    axi_trace_bytes: ' + lane.axi_trace.bytes,
                '    axi_trace_reads: ' + lane.axi_trace.reads,
                '    axi_trace_writes: ' + lane.axi_trace.writes,
            ] : []),
            '    argv:',
            ...lane.argv.map((arg, index) => '      arg_' + index + ': ' + string(arg)),
            '    settings:',
            ...Object.entries(lane.settings).map(([name, value]) => '      ' + name + ': ' + string(value)),
            '    inputs_sha256:',
            ...lane.inputs.map(input => '      ' + string(input.file) + ': ' + string(input.sha256)),
            '    evidence_sha256:',
            ...lane.evidence.map(log => '      ' + string(log.file) + ': ' + string(log.sha256)));
    }
    return rows.join('\n') + '\n';
}

module.exports = {
    RUNNER_PINS, simulationInputs, pinSimulationTools, pinSimulationElf, createFreshLane, verifyAxiCheckpoints, verifyLaneEvidence, runNandSimulations, encodeSimulationReceipt, ghdlRuntimeInventory, pinGhdlRuntime, LANES,
    SERVICE_LANE, residentServiceInputs, verifyResidentServiceHandoff, runResidentServiceSimulation, encodeResidentServiceReceipt,
    verifyManagedDirectHandoff,
};
