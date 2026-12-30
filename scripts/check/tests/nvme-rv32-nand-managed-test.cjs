'use strict';

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');
const { compilerReceipt, sourceAuthority, verifyNandElf, verifyReceipt, DIRECT_PROFILES, directStartupArgs, verifyDirectStartupReceipt } = require('../check-nvme-rv32-managed.cjs');
const { residentServiceInputs, verifyResidentServiceHandoff } = require('../rv32-nand-simulation.cjs');
const { verifyQemuHostHandoff, verifyQemuHostEvidence, dependencyRows, pinTools } =
    require('../rv32-qemu-host-simulation.cjs');

const OWNER = 'examples/09_embedded/simpleos_nvme_fw/fw_rv32';
const LINKER = 'examples/09_embedded/fpga_riscv/rtl/nvme_fw_rv32_bram.ld';
const symbols = Buffer.from('_start T 80000000 4\n_nandram_start B 80000100 0\n' +
    '_nandram_end B 80000200 0\n_stack_bottom B 80000200 0\n_stack_top B 80002200 0\n');

function syntheticElfForStructureTest() {
    const data = Buffer.alloc(192);
    Buffer.from([0x7f, 0x45, 0x4c, 0x46, 1, 1, 1]).copy(data);
    data.writeUInt16LE(2, 16);
    data.writeUInt16LE(243, 18);
    data.writeUInt32LE(1, 20);
    data.writeUInt32LE(0x80000000, 24);
    data.writeUInt32LE(52, 28);
    data.writeUInt32LE(112, 32);
    data.writeUInt32LE(1, 36);
    data.writeUInt16LE(52, 40);
    data.writeUInt16LE(32, 42);
    data.writeUInt16LE(1, 44);
    data.writeUInt16LE(40, 46);
    data.writeUInt16LE(2, 48);
    data.writeUInt32LE(1, 52);
    data.writeUInt32LE(0x80000000, 60);
    data.writeUInt32LE(0x80000000, 64);
    data.writeUInt32LE(data.length, 68);
    data.writeUInt32LE(data.length, 72);
    data.writeUInt32LE(5, 76);
    return data;
}

test('NAND ELF rejects artifacts with unrelated or malformed load and reset properties', () => {
    const valid = syntheticElfForStructureTest();
    verifyNandElf(valid, symbols);
    for (const [offset, size, value, failure] of [
        [16, 2, 1, /type, machine/], [18, 2, 62, /type, machine/],
        [24, 4, 0x80000004, /reset address/], [36, 4, 5, /soft-float/],
        [72, 4, 0x10001, /outside its BRAM/], [76, 4, 4, /not in executable/],
    ]) {
        const candidate = Buffer.from(valid);
        if (size === 2) candidate.writeUInt16LE(value, offset);
        else candidate.writeUInt32LE(value, offset);
        assert.throws(() => verifyNandElf(candidate, symbols), failure);
    }
    for (const [oldName, newName, failure] of [
        ['_start T 80000000', '_start T 80000008', /does not match _start/],
        ['_nandram_end B 80000200', '_nandram_end B 800001ff', /RAM or stack/],
        ['_stack_top B 80002200', '_stack_top B 80012200', /RAM or stack/],
    ]) {
        const invalidSymbols = Buffer.from(symbols.toString().replace(oldName, newName));
        assert.throws(() => verifyNandElf(valid, invalidSymbols), failure);
    }
    assert.throws(() => verifyNandElf(valid, Buffer.concat([symbols, symbols])), /duplicate/);
});

function fixture(t) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'nand-managed-fixture-'));
    t.after(() => fs.rmSync(root, { recursive: true }));
    return root;
}

test('NAND task refuses a successful receipt for the minimal firmware', t => {
    const root = fixture(t);
    const archive = path.join(root, 'firmware.zip');
    const receipt = path.join(root, 'receipt.sdn');
    const bytes = 'unusable fixture bytes';
    fs.writeFileSync(archive, bytes);
    fs.writeFileSync(receipt, [
        'SIMPLE-BUILD-RESULT-1', 'nvme-rv32', '1', '0'.repeat(64), 'host',
        'OK', '0', '', '', '', '1', 'firmware.zip', createHash('sha256').update(bytes).digest('hex'),
    ].join('\n') + '\n');
    assert.throws(() => verifyReceipt(receipt, archive, 'nvme-rv32-nand-direct'), /does not match/);
});

test('NAND producer requires an explicit admitted builtins archive even before opening a checkout', () => {
    const command = path.resolve(__dirname, '..', 'check-nvme-rv32-managed.cjs');
    const provided = ['compiler', 'tools', 'snapshot', 'ar', 'linker', 'runner', 'writer', 'template',
        'clang', 'objcopy', 'nm', 'shell', 'sed'].flatMap(key => ['--' + key, 'unused', '--' + key + '-sha', '0'.repeat(64)]);
    const result = spawnSync(process.execPath, [command, 'qualify-nand', ...provided], { encoding: 'utf8' });
    assert.equal(result.status, 1);
    assert.match(result.stderr, /missing required option --builtins\b/);
});

function git(root, ...args) {
    const result = spawnSync('git', ['-C', root, ...args], { encoding: 'utf8' });
    assert.equal(result.status, 0, result.stderr);
}

test('NAND authority rejects checkout bytes altered from tracked entry, startup or linker', t => {
    const root = fixture(t);
    git(root, 'init', '-q');
    const files = ['scripts/check/check-nvme-rv32-managed.cjs', 'scripts/check/git-input-verifier.cjs',
        'scripts/check/check-nvme-rv32-minimal-live.shs', 'scripts/check/lib/require-self-hosted.shs',
        'src/os/kernel/arch/riscv32/linker.ld', OWNER + '/logic.spl',
        OWNER + '/entry.spl', OWNER + '/build.shs', OWNER + '/direct_start.S', LINKER];
    for (const name of files) {
        const file = path.join(root, name);
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.writeFileSync(file, name + '\n');
    }
    git(root, 'add', '--', '.');
    git(root, '-c', 'user.name=NAND fixture', '-c', 'user.email=nand@example.invalid',
        '-c', 'core.hooksPath=' + path.join(root, 'no-hooks'), 'commit', '--quiet', '--no-gpg-sign', '-m', 'fixture');
    const resolved = fs.realpathSync(root);
    for (const name of [OWNER + '/entry.spl', OWNER + '/direct_start.S', LINKER]) {
        const file = path.join(root, name);
        fs.appendFileSync(file, 'changed\n');
        assert.throws(() => sourceAuthority(resolved, false, true), /staged source differs/);
        fs.writeFileSync(file, name + '\n');
    }
});

test('compiler receipts are exclusive to the requested entry and exact worker root', () => {
    const root = '/private/work/root';
    const minimal = 'src/firmware/nvme_fw_minimal_root.spl';
    const direct = 'src/firmware/nvme_fw_direct_entry.spl';
    const digest = '0'.repeat(64);
    const log = (...entries) => Buffer.from('[file-worker] workers=2 units=4\n' +
        entries.map(entry => '[file-worker-unit-reuse] unit=' + root +
            '/build/scv/snapshots/scv-revision-v2-' + digest + '/' + entry +
            ' action=recompiled cache_key=' + digest + '\n').join(''));
    for (const requestRoot of [root, undefined]) {
        compilerReceipt(log(direct), requestRoot, direct);
        compilerReceipt(log(minimal), requestRoot);
        assert.throws(() => compilerReceipt(log(minimal), requestRoot, direct), /missing fresh/);
        assert.throws(() => compilerReceipt(log(direct), requestRoot), /missing fresh/);
        assert.throws(() => compilerReceipt(log(direct, minimal), requestRoot, direct), /missing fresh/);
    }
    assert.throws(() => compilerReceipt(log(direct), '/wrong/work/root', direct), /missing fresh/);
});

test('service profiles select distinct owner tasks and exact startup defines', () => {
    const clang = '/admitted/clang';
    const input = '/private/work/' + OWNER + '/direct_start.S';
    const output = '/private/work/firmware-start.o';
    const { nand, service, 'qemu-host': qemuHost } = DIRECT_PROFILES;
    assert.deepEqual([nand.task, service.task, qemuHost.task], [
        'nvme-rv32-nand-direct', 'nvme-rv32-resident-service', 'nvme-rv32-qemu-host',
    ]);
    assert.deepEqual([nand.worker, service.worker, qemuHost.worker], ['worker-nand', 'worker-service', 'worker-qemu-host']);
    const log = profile => Buffer.from('[rv32-direct-startup] ' + JSON.stringify([clang, ...directStartupArgs(profile, input, output)]) + '\n');
    assert.deepEqual(directStartupArgs(service, input, output).filter(arg => arg.startsWith('-D')), ['-DNVME_RV32_SERVICE=1']);
    assert.deepEqual(directStartupArgs(qemuHost, input, output).filter(arg => arg.startsWith('-D')),
        ['-DNVME_RV32_SERVICE=1', '-DNVME_RV32_QEMU_HOST=1']);
    verifyDirectStartupReceipt(log(service), service, clang);
    verifyDirectStartupReceipt(log(qemuHost), qemuHost, clang);
    assert.throws(() => verifyDirectStartupReceipt(log(nand), service, clang), /does not match/);
    assert.throws(() => verifyDirectStartupReceipt(log(service), qemuHost, clang), /does not match/);
    assert.throws(() => verifyDirectStartupReceipt(log(qemuHost), service, clang), /does not match/);
    assert.throws(() => verifyDirectStartupReceipt(log(qemuHost), qemuHost, '/other/clang'), /does not match/);
    assert.throws(() => verifyDirectStartupReceipt(Buffer.concat([log(service), log(service)]), service, clang), /duplicate/);
    const wrongSource = Buffer.from(log(service).toString().replace('direct_start.S', 'untrusted.S'));
    assert.throws(() => verifyDirectStartupReceipt(wrongSource, service, clang), /does not match/);
});

test('service profile CLI refuses unpinned inputs and self-test simulator switches', () => {
    const script = path.resolve(__dirname, '..', 'check-nvme-rv32-managed.cjs');
    const pins = ['compiler', 'tools', 'snapshot', 'ar', 'linker', 'runner', 'writer', 'template', 'clang', 'objcopy',
        'nm', 'shell', 'sed'].flatMap(key => ['--' + key, 'unused', '--' + key + '-sha', '0'.repeat(64)]);
    for (const mode of ['qualify-service', 'qualify-qemu-host']) {
        const missing = spawnSync(process.execPath, [script, mode, ...pins], { encoding: 'utf8' });
        assert.equal(missing.status, 1);
        assert.match(missing.stderr, /missing required option --builtins\b/);
        const simulate = spawnSync(process.execPath, [script, mode, '--simulate'], { encoding: 'utf8' });
        assert.equal(simulate.status, 1);
        assert.match(simulate.stderr, /unknown option.*--simulate/i);
        const source = spawnSync(process.execPath, [script, mode, '--source', 'caller-provided'], { encoding: 'utf8' });
        assert.equal(source.status, 1);
        assert.match(source.stderr, /unknown option.*--source/i);
    }
    const workerPins = ['compiler', 'tools', 'snapshot', 'ar', 'linker', 'archiver', 'clang', 'objcopy', 'nm', 'builtins']
        .flatMap(key => ['--' + key, 'unused', '--' + key + '-sha', '0'.repeat(64)]);
    const worker = spawnSync(process.execPath, [script, 'worker-qemu-host', ...workerPins, '--runtime', 'unused',
        '--startup-sha', '0'.repeat(64), '--script-sha', '0'.repeat(64), '--source-revision', '0'.repeat(40)],
    { encoding: 'utf8' });
    assert.equal(worker.status, 1);
    assert.match(worker.stderr, /missing required option --source-tree\b/);
});

test('service profile refuses receipts issued for the other transport', t => {
    const root = fixture(t);
    const archive = path.join(root, 'firmware.zip');
    const receipt = path.join(root, 'receipt.sdn');
    const bytes = 'unusable receipt control bytes';
    fs.writeFileSync(archive, bytes);
    const names = [DIRECT_PROFILES.nand.task, DIRECT_PROFILES.service.task, DIRECT_PROFILES['qemu-host'].task];
    for (const name of names) {
        fs.writeFileSync(receipt, [
            'SIMPLE-BUILD-RESULT-1', name, '1', '0'.repeat(64), 'host',
            'OK', '0', '', '', '', '1', 'firmware.zip', createHash('sha256').update(bytes).digest('hex'),
        ].join('\n') + '\n');
        for (const other of names.filter(task => task !== name)) {
            assert.throws(() => verifyReceipt(receipt, archive, other), /does not match/);
        }
    }
});

test('managed resident-service GHDL option is isolated from other profiles', () => {
    const script = path.resolve(__dirname, '..', 'check-nvme-rv32-managed.cjs');
    const cli = (mode, option) => spawnSync(process.execPath, [script, mode, option], { encoding: 'utf8' });
    const service = cli('qualify-service', '--simulate-service');
    assert.equal(service.status, 1);
    assert.match(service.stderr, /missing required option --compiler\b/);
    for (const mode of ['qualify-nand', 'qualify-qemu-host', 'worker-service']) {
        const other = cli(mode, '--simulate-service');
        assert.equal(other.status, 1);
        assert.match(other.stderr, /unknown option.*--simulate-service/i);
    }
    const legacy = cli('qualify-service', '--simulate');
    assert.equal(legacy.status, 1);
    assert.match(legacy.stderr, /unknown option.*--simulate/i);
});

test('managed resident-service handoff binds the reviewed source and exact output before launch', t => {
    const root = fixture(t);
    const sha = data => createHash('sha256').update(data).digest('hex');
    const authority = { revision: 'a'.repeat(40), tree: 'b'.repeat(40) };
    const executable = Buffer.from('handoff fixture only; no executable launched');
    const expectedElfSha256 = sha(executable);
    const qualification = path.join(root, 'qualification.sdn');
    const fields = {
        recipe_source_sha: authority.revision, recipe_tree_sha: authority.tree, profile: 'resident-service',
        entry: 'src/firmware/nvme_fw_direct_entry.spl', target: 'riscv32-unknown-none', backend: 'llvm',
        startup_defines: '-DNVME_RV32_SERVICE=1', linked_elf_sha256: expectedElfSha256,
    };
    function publish(changes = {}) {
        const body = Object.entries({ ...fields, ...changes })
            .map(([name, value]) => name + ': ' + JSON.stringify(value)).join('\n') + '\n';
        fs.writeFileSync(qualification, body);
        return { authority, qualification, qualificationSha256: sha(body), executable, expectedElfSha256 };
    }
    assert.equal(verifyResidentServiceHandoff(publish()).script, 'ghdl_rv32_nvme_fw_in_loop.shs');
    const sources = residentServiceInputs();
    assert.ok(sources.includes('examples/09_embedded/fpga_riscv/rtl/tb_rv32_nvme_fw_in_loop.vhd'));
    assert.ok(!sources.some(file => /k26|qemu|bram_soc/.test(file)));
    for (const profile of ['qemu-host', 'nand-direct']) {
        assert.throws(() => verifyResidentServiceHandoff(publish({ profile })), /mismatch: profile/);
    }
    assert.throws(() => verifyResidentServiceHandoff(publish({ recipe_source_sha: 'c'.repeat(40) })), /mismatch: recipe_source_sha/);
    assert.throws(() => verifyResidentServiceHandoff(publish({ recipe_tree_sha: 'c'.repeat(40) })), /mismatch: recipe_tree_sha/);
    assert.throws(() => verifyResidentServiceHandoff(publish({ startup_defines: '-DNVME_RV32_QEMU_HOST=1' })), /mismatch: startup_defines/);
    assert.throws(() => verifyResidentServiceHandoff(publish({ linked_elf_sha256: '1'.repeat(64) })), /mismatch: linked_elf_sha256/);
    assert.throws(() => verifyResidentServiceHandoff({ ...publish(), executable: Buffer.alloc(0) }), /verified BuildRunner result/);
    const input = publish();
    fs.appendFileSync(qualification, 'profile: "qemu-host"\n');
    assert.throws(() => verifyResidentServiceHandoff(input), /SHA-256 mismatch/);
    assert.throws(() => verifyResidentServiceHandoff({
        ...input, qualificationSha256: sha(fs.readFileSync(qualification)),
    }), /mismatch: profile/);
});

test('managed QEMU-host option never activates another managed profile', () => {
    const script = path.resolve(__dirname, '..', 'check-nvme-rv32-managed.cjs');
    const cli = (mode, args) => spawnSync(process.execPath, [script, mode, ...args], { encoding: 'utf8' });
    const selected = cli('qualify-qemu-host', ['--simulate-qemu-host']);
    assert.equal(selected.status, 1);
    assert.match(selected.stderr, /missing required option --compiler\b/);
    for (const mode of ['qualify-nand', 'qualify-service', 'worker-qemu-host']) {
        const other = cli(mode, ['--simulate-qemu-host']);
        assert.equal(other.status, 1);
        assert.match(other.stderr, /unknown option.*--simulate-qemu-host/i);
    }
    const compileOnly = cli('qualify-qemu-host', ['--qemu', 'unused']);
    assert.equal(compileOnly.status, 1);
    assert.match(compileOnly.stderr, /simulation tools require --simulate-qemu-host/);
});

test('managed QEMU-host handoff selects the stock runner and rejects wrong profile or stale ELF', t => {
    const root = fixture(t);
    const sha = data => createHash('sha256').update(data).digest('hex');
    const authority = { revision: 'a'.repeat(40), tree: 'b'.repeat(40) };
    const executable = Buffer.from('handoff fixture; not used to launch a simulator');
    const expectedElfSha256 = sha(executable);
    const qualification = path.join(root, 'qualification.sdn');
    const fields = {
        recipe_source_sha: authority.revision, recipe_tree_sha: authority.tree, profile: 'qemu-host',
        entry: 'src/firmware/nvme_fw_direct_entry.spl', target: 'riscv32-unknown-none', backend: 'llvm',
        startup_defines: '-DNVME_RV32_SERVICE=1 -DNVME_RV32_QEMU_HOST=1', linked_elf_sha256: expectedElfSha256,
    };
    function publish(changes = {}) {
        const data = Object.entries({ ...fields, ...changes })
            .map(([name, value]) => name + ': ' + JSON.stringify(value)).join('\n') + '\n';
        fs.writeFileSync(qualification, data);
        return { authority, qualification, qualificationSha256: sha(data), executable, expectedElfSha256 };
    }
    assert.equal(verifyQemuHostHandoff(publish()), 'scripts/qemu/qemu_rv32_nvme_fw_in_loop.shs');
    for (const profile of ['nand-direct', 'resident-service']) {
        assert.throws(() => verifyQemuHostHandoff(publish({ profile })), /mismatch: profile/);
    }
    assert.throws(() => verifyQemuHostHandoff(publish({ recipe_tree_sha: 'c'.repeat(40) })), /mismatch: recipe_tree_sha/);
    assert.throws(() => verifyQemuHostHandoff(publish({ startup_defines: '-DNVME_RV32_SERVICE=1' })), /mismatch: startup_defines/);
    assert.throws(() => verifyQemuHostHandoff({ ...publish(), executable: Buffer.alloc(0) }), /verified BuildRunner result/);
    const input = publish();
    fs.appendFileSync(qualification, 'unexpected authority change\n');
    assert.throws(() => verifyQemuHostHandoff(input), /SHA-256 mismatch/);
});

test('managed QEMU-host pins tools before examining their linked dependencies', t => {
    const root = fixture(t);
    const sha = data => createHash('sha256').update(data).digest('hex');
    function standIn(name) {
        const filename = path.join(root, name);
        fs.writeFileSync(filename, 'fixture is never executed', { mode: 0o700 });
        return filename;
    }
    const qemu = standIn('qemu-system-riscv32');
    const gdb = standIn('gdb-multiarch');
    assert.throws(() => pinTools({
        qemu: { path: qemu, digest: sha(fs.readFileSync(qemu)) }, gdb: { path: gdb, digest: '0'.repeat(64) },
    }), /SHA-256 mismatch/);
    assert.throws(() => dependencyRows('libmissing.so.1 => not found\n', 'gdb'), /unresolved/);
    if (process.platform === 'linux') {
        const linked = dependencyRows('libfixture.so => ' + gdb + ' (0x1234)\n', 'gdb');
        assert.equal(linked[0].split('\t').at(-1), sha(fs.readFileSync(gdb)));
    }
});

test('managed QEMU-host evidence requires ordered results, verified reads and actual stop', t => {
    const root = fixture(t);
    const work = path.join(root, 'build/qemu/rv32_nvme_fw_in_loop');
    fs.mkdirSync(work, { recursive: true });
    const write = (folder, file, payload) => fs.writeFileSync(path.join(folder, file), payload);
    const elf = path.join(work, 'firmware.elf');
    fs.writeFileSync(elf, 'unexecuted test payload');
    const sha = createHash('sha256').update(fs.readFileSync(elf)).digest('hex');
    write(work, 'firmware.sha256', sha + '  ' + elf + '\n');
    const records = [
        'create-cq cid=0x0001', 'create-sq cid=0x0002', 'identify cid=0x0003', 'write cid=0x0010',
        'flush cid=0x0011', 'recovery-read cid=0x0012', 'prevent-read-1 cid=0x0013', 'prevent-read-2 cid=0x0014',
        'prevent-read-3 cid=0x0015', 'prevent-read-4 cid=0x0016',
    ].map(row => 'QEMU_NVME_CMD_PASS label=' + row);
    const marker = 'STATUS: PASS rv32-nvme-qemu-host-parity firmware=real transport=qemu-gdb-mailbox\n';
    const valid = records.join('\n') + '\nRV32_NVME_QEMU_HOST_PASS write=erase+program recovery=1 refresh=2 remap=1 reads=4\n' + marker;
    write(root, 'wrapper.log', valid);
    write(root, 'wrapper.exit', '0\n');
    write(root, 'namespace.address', 'lo UNKNOWN 127.0.0.1/8 ::1/128\n');
    write(root, 'listeners-before.log', '');
    write(root, 'listeners-after.log', '');
    write(work, 'qemu-teardown.txt', 'term_requested=1\nwait_status=0\n');
    write(work, 'qemu.log', 'qemu-system-riscv32: terminating on signal 15 from pid 1 (sh)\n');
    for (let n = 0; n < 33; n++) {
        const probe = path.join(work, 'gdb-reads.FIXTURE', 'read.' + n);
        fs.mkdirSync(probe, { recursive: true });
        write(probe, 'gdb.stdout', '0x80100050:\t0x00000001\nRV32_NVME_GDB_DETACHED\n');
        write(probe, 'gdb.status', '0\n');
        write(probe, 'gdb.stderr', '');
        write(probe, 'request.gdb', 'x/wx 0x80100050\n');
    }
    const verify = () => verifyQemuHostEvidence(root, sha, 0);
    assert.equal(verify().reads, 33);
    write(root, 'wrapper.log', valid + marker);
    assert.throws(verify, /unordered QEMU host results/);
    write(root, 'wrapper.log', valid.replace(records[0] + '\n', ''));
    assert.throws(verify, /unordered QEMU host results/);
    write(root, 'wrapper.log', valid);
    write(work, 'qemu-teardown.txt', 'term_requested=0\nwait_status=0\n');
    assert.throws(verify, /intentional QEMU stop/);
    write(work, 'qemu-teardown.txt', 'term_requested=1\nwait_status=0\n');
    write(work, 'qemu.log', '');
    assert.throws(verify, /intentional QEMU stop/);
    write(work, 'qemu.log', 'qemu-system-riscv32: terminating on signal 15 from pid 1 (sh)\n');
    write(path.join(work, 'gdb-reads.FIXTURE/read.0'), 'gdb.status', '37\n');
    assert.throws(verify, /failed or incomplete QEMU GDB probe/);
});

test('service post-link checks reject absent or unmapped service code and NAND state', () => {
    const elf = syntheticElfForStructureTest();
    assert.throws(() => verifyNandElf(elf, symbols, true), /nvme_fw_rv32_service_once/);
    const orphan = Buffer.concat([symbols, Buffer.from('nvme_fw_rv32_service_once T 800000e0 4\n')]);
    assert.throws(() => verifyNandElf(elf, orphan, true), /not in file-backed/);
    const readOnly = Buffer.concat([symbols, Buffer.from('nvme_fw_rv32_service_once T 80000020 4\n')]);
    assert.throws(() => verifyNandElf(elf, readOnly, true), /not in writable mapped/);
});
