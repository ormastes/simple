'use strict';

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');
const { LANES, SERVICE_LANE, createFreshLane, pinSimulationElf, pinSimulationTools, verifyAxiCheckpoints, verifyLaneEvidence, ghdlRuntimeInventory, pinGhdlRuntime, encodeSimulationReceipt, encodeResidentServiceReceipt } =
    require('../rv32-nand-simulation.cjs');

function scratch(t) {
    const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'rv32-nand-sim-test-')));
    t.after(() => fs.rmSync(root, { recursive: true }));
    return root;
}

function write(root, name, text) {
    const file = path.join(root, name);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, text);
    return file;
}

const EXACT = LANES[0];

test('managed resident-service evidence binds the staged ELF, explicit wrapper success and raw status', t => {
    const root = scratch(t);
    const stagedLocation = path.dirname(SERVICE_LANE.log);
    const elf = write(root, path.join(stagedLocation, 'firmware.elf'), 'unused fixture bytes');
    const digest = createHash('sha256').update(fs.readFileSync(elf)).digest('hex');
    const correct = digest + '  ' + elf + '\n';
    const marker = 'STATUS: PASS rv32-nvme-fw-in-loop firmware=real transport=axi-ram\n';
    write(root, 'wrapper.log', marker);
    write(root, 'wrapper.exit', '0\n');
    write(root, 'ghdl-phases.txt', '-a 0\n-e 0\n-r 0\n');
    write(root, SERVICE_LANE.log, 'text fixture; real service terminal validation belongs to the pinned wrapper\n');
    write(root, SERVICE_LANE.status, '0\n');
    write(root, path.join(stagedLocation, 'firmware.sha256'), correct);
    const verify = () => verifyLaneEvidence(SERVICE_LANE, root, 0, undefined, digest);
    assert.ok(verify().evidence.find(({ file }) => file === SERVICE_LANE.status));
    assert.ok(verify().evidence.find(({ file }) => file === path.join(stagedLocation, 'firmware.sha256')));
    assert.throws(() => verifyLaneEvidence(SERVICE_LANE, root, 37, undefined, digest), /nonzero/);
    write(root, SERVICE_LANE.status, '37\n');
    assert.throws(verify, /simulator status/);
    write(root, SERVICE_LANE.status, '0\n');
    write(root, 'wrapper.log', marker + marker);
    assert.throws(verify, /repeated resident-service/);
    write(root, 'wrapper.log', marker);
    write(root, path.join(stagedLocation, 'firmware.sha256'), correct.replace('firmware.elf', 'different.elf'));
    assert.throws(verify, /staged firmware/);
    write(root, path.join(stagedLocation, 'firmware.sha256'), correct);
    fs.appendFileSync(elf, ' changed');
    assert.throws(verify, /SHA-256 mismatch/);
});

test('managed resident-service receipt describes the one verified service lane only', () => {
    const sha = '1'.repeat(64);
    const result = {
        backend: 'GHDL', version_sha256: sha, config_sha256: sha, runtime: { path: '/runtime', digest: sha },
        launcher_sha256: sha, timeout_seconds_per_lane: 180,
        rows: [{ lane: SERVICE_LANE.id, wrapper_exit: 0, elf_sha256: sha, argv: [], settings: {}, inputs: [], evidence: [] }],
    };
    const output = encodeResidentServiceReceipt('a'.repeat(40), sha, {}, { task_receipt: sha }, result);
    assert.match(output, /^format: "rv32-resident-service-ghdl-simulation-v1"$/m);
    assert.match(output, /^executed_count: 1$/m);
    assert.match(output, /^profile: "resident-service"$/m);
    assert.match(output, new RegExp('task_receipt: "' + sha + '"'));
    result.rows[0].lane = LANES[0].id;
    assert.throws(() => encodeResidentServiceReceipt('a'.repeat(40), sha, {}, {}, result), /one verified resident-service/);
});

function wrapperTextFixture(root) {
    write(root, 'wrapper.log', '  Full NAND testbench watchdog: 15 ms\nSTATUS: PASS ghdl-rv32-nvme-fw (text fixture)\n');
    write(root, 'wrapper.exit', '0\n');
    write(root, 'ghdl-phases.txt', '-a 0\n-e 0\n-r 0\n');
    write(root, EXACT.log, 'RV32_NVME_FW_PASS\n');
    write(root, EXACT.status, '0\n');
}

test('simulation staging refuses a mutated or different verified ELF', t => {
    const root = scratch(t);
    const name = write(root, 'artifact', 'fixture binds exact bytes only');
    const digest = createHash('sha256').update(fs.readFileSync(name)).digest('hex');
    pinSimulationElf(name, digest);
    assert.throws(() => pinSimulationElf(name, '0'.repeat(64)), /SHA-256 mismatch/);
    fs.appendFileSync(name, ' changed');
    assert.throws(() => pinSimulationElf(name, digest), /SHA-256 mismatch/);
});

test('simulation refuses a lane directory carrying stale reports', t => {
    const root = scratch(t);
    const lane = createFreshLane(root, EXACT.id);
    wrapperTextFixture(lane);
    assert.throws(() => createFreshLane(root, EXACT.id), /EEXIST/);
});

test('wrapper PASS text cannot cover missing phases, nonzero exits or error diagnostics', t => {
    const root = scratch(t);
    wrapperTextFixture(root);
    assert.throws(() => verifyLaneEvidence(EXACT, root, 124), /wrapper returned nonzero/);
    write(root, 'wrapper.exit', '3\n');
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /wrapper exit/);
    write(root, 'wrapper.exit', '0\n');
    fs.unlinkSync(path.join(root, 'ghdl-phases.txt'));
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /ENOENT/);
    write(root, 'ghdl-phases.txt', '-a 0\n-e 0\n-r 7\n');
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /nonzero GHDL/);
    write(root, 'ghdl-phases.txt', '-a 0\n-e 0\n-r 0\n');
    write(root, EXACT.log, 'RV32_NVME_FW_PASS\nrtl.vhd:12:@8ns:(assertion failure): conflicting evidence\n');
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /conflicting simulator/);
    write(root, EXACT.log, 'RV32_NVME_FW_PASS\n');
    write(root, EXACT.status, '9\n');
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /simulator status/);
    fs.unlinkSync(path.join(root, EXACT.log));
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /ENOENT/);
});

test('simulation refuses missing or altered tool authority without launching a tool', t => {
    assert.throws(() => pinSimulationTools({ ghdl: { path: './ghdl', digest: '0'.repeat(64) } }), /absolutely pinned/);
    const root = scratch(t);
    const name = write(root, 'tool', 'text fixture, never executed');
    assert.throws(() => pinSimulationTools({ ghdl: { path: name, digest: '0'.repeat(64) } }), /SHA-256 mismatch/);
});

test('simulation is opt-in and cannot be started without exact GHDL and tool pins', () => {
    const script = path.resolve(__dirname, '..', 'check-nvme-rv32-managed.cjs');
    const pins = ['compiler', 'tools', 'snapshot', 'ar', 'linker', 'runner', 'writer', 'template',
        'clang', 'objcopy', 'nm', 'builtins', 'shell', 'sed'].flatMap(key => ['--' + key, 'dummy', '--' + key + '-sha', '0'.repeat(64)]);
    const args = [script, 'qualify-nand', ...pins, '--runtime', 'dummy', '--work', 'dummy',
        '--output', 'dummy', '--timeout-seconds', '30', '--memory-bytes', '1000000'];
    const missing = spawnSync(process.execPath, [...args, '--simulate'], { encoding: 'utf8' });
    assert.equal(missing.status, 1);
    assert.match(missing.stderr, /missing required option --ghdl\b/);
    const unrequested = spawnSync(process.execPath, [...args, '--ghdl', 'dummy'], { encoding: 'utf8' });
    assert.equal(unrequested.status, 1);
    assert.match(unrequested.stderr, /simulation tools require --simulate/);
});

test('simulation binds the actual GHDL runtime library tree', t => {
    const root = scratch(t);
    write(root, 'ieee/v08/library.cf', 'runtime text fixture');
    const list = ghdlRuntimeInventory(root);
    const digest = createHash('sha256').update(list).digest('hex');
    assert.equal(pinGhdlRuntime(root, digest), list);
    fs.appendFileSync(path.join(root, 'ieee/v08/library.cf'), ' changed');
    assert.throws(() => pinGhdlRuntime(root, digest), /runtime inventory SHA-256 mismatch/);
    const script = path.resolve(__dirname, '..', 'check-nvme-rv32-managed.cjs');
    const pins = ['compiler', 'tools', 'snapshot', 'ar', 'linker', 'runner', 'writer', 'template', 'clang', 'objcopy',
        'nm', 'builtins', 'shell', 'sed', 'ghdl', 'readobj', 'awk', 'timeout-tool']
        .flatMap(key => ['--' + key, 'dummy', '--' + key + '-sha', '0'.repeat(64)]);
    const result = spawnSync(process.execPath, [script, 'qualify-nand', ...pins, '--runtime', 'dummy',
        '--work', 'dummy', '--output', 'dummy', '--timeout-seconds', '30', '--memory-bytes', '1000000', '--simulate'],
    { encoding: 'utf8' });
    assert.equal(result.status, 1);
    assert.match(result.stderr, /missing required option --ghdl-runtime\b/);
});

test('AXI and synthesized BRAM evidence reject incomplete or repeated work', t => {
    const root = scratch(t);
    const axi = LANES[1];
    write(root, 'wrapper.log', 'RV32_NVME_AXI_RAM_PASS trace=0x10000490 bytes=256\n');
    write(root, 'wrapper.exit', '0\n');
    write(root, 'ghdl-phases.txt', '-a 0\n-e 0\n-r 0\n');
    write(root, axi.log, 'K26_GARBAGE_FILL=1\nALL RV32 NVME FW CHECKS PASS\nK26_MARKER_SEEN\n' +
        'K26_TRACE_READS=0\nK26_TRACE_WRITES=2\nK26_DDR_TB_DONE\n');
    assert.throws(() => verifyLaneEvidence(axi, root, 0), /AXI counter: K26_TRACE_READS/);
    const synth = LANES[2];
    write(root, 'wrapper.log', 'STATUS: PASS ghdl-rv32-nvme-bram-soc (text fixture)\n');
    write(root, synth.status, '0\n');
    write(root, synth.log, 'NAND STARTUP PASS\nNAND STARTUP PASS\n');
    assert.throws(() => verifyLaneEvidence(synth, root, 0), /duplicate or unordered NAND marker/);
});

test('partial or mixed-firmware lanes cannot encode a simulation pass', () => {
    const elf = '0'.repeat(64);
    const rows = LANES.map(lane => ({ lane: lane.id, wrapper_exit: 0, elf_sha256: elf }));
    assert.throws(() => encodeSimulationReceipt('source', elf, {}, {}, { rows: rows.slice(0, 3) }), /all four/);
    rows[2].elf_sha256 = '1'.repeat(64);
    assert.throws(() => encodeSimulationReceipt('source', elf, {}, {}, { rows }), /all four/);
});

test('only exact BRAM opts into the full NAND watchdog, and its selected limit is evidenced', t => {
    assert.deepEqual(LANES.map(lane => lane.args || []), [['--full-nand'], [], [], []]);
    const root = scratch(t);
    wrapperTextFixture(root);
    assert.equal(verifyLaneEvidence(EXACT, root, 0).evidence.length, 5);
    write(root, 'wrapper.log', 'STATUS: PASS ghdl-rv32-nvme-fw (missing full-NAND option)\n');
    assert.throws(() => verifyLaneEvidence(EXACT, root, 0), /did not select the full NAND watchdog/);
});

test('AXI lane binds restored checkpoints and the exact ELF NAND address', t => {
    const root = scratch(t);
    const axi = LANES[1];
    const trace = 'K26_GARBAGE_FILL=1\nALL RV32 NVME FW CHECKS PASS\nK26_MARKER_SEEN\nK26_FINAL_PC=0x80000000\n' +
        'K26_TRACE_READS=1\nK26_TRACE_WRITES=2\nK26_DDR_TB_DONE\n';
    assert.deepEqual(verifyAxiCheckpoints(trace), { reads: '1', writes: '2' });
    write(root, 'wrapper.log', 'RV32_NVME_AXI_RAM_PASS trace=0x10000490 bytes=256\n');
    write(root, 'wrapper.exit', '0\n');
    write(root, 'ghdl-phases.txt', '-a 0\n-e 0\n-r 0\n');
    write(root, axi.log, trace);
    assert.deepEqual(verifyLaneEvidence(axi, root, 0, 0x10000490).axi_trace,
        { base: '0x10000490', bytes: 256, reads: '1', writes: '2' });
    assert.throws(() => verifyLaneEvidence(axi, root, 0, 0x10000480), /not the verified ELF NAND RAM range/);
    for (const [from, to] of [
        ['K26_GARBAGE_FILL=1', 'K26_GARBAGE_FILL=0'],
        ['K26_MARKER_SEEN', 'K26_MARKER_SEEN\nK26_MARKER_NOT_SEEN'],
        ['K26_TRACE_WRITES=2\nK26_DDR_TB_DONE', 'K26_DDR_TB_DONE\nK26_TRACE_WRITES=2'],
    ]) {
        assert.throws(() => verifyAxiCheckpoints(trace.replace(from, to)), /contradict the trusted/);
    }
    assert.throws(() => verifyAxiCheckpoints(trace.replace('K26_DDR_TB_DONE', '')), /checkpoint: K26_DDR_TB_DONE/);
    assert.throws(() => verifyAxiCheckpoints(trace.replace('K26_TRACE_READS=1', 'K26_TRACE_READS=1\nK26_TRACE_READS=1')),
        /checkpoint: K26_TRACE_READS/);
});
