'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');
const { createHash } = require('node:crypto');
const { execFileSync } = require('node:child_process');
const { gitEnvironment } = require('./git-input-verifier.cjs');
const { phase3Origin, verifyTerminalTrace, writeTerminal, verifyExpectedSnapshot, verifyInputIndex, verifyX64Pe, processEnvironment, verifyProductLinkEvidence, nativeSlashes } = require('./run-windows-p4-producer-witness.cjs');

test('strips STAGE3_*, LLVM_*, .NET, CoreCLR, and PowerShell overrides while preserving MSVC developer vars', () => {
    const cleaned = processEnvironment({
        PATH: 'C:\\Windows\\System32',
        VSCMD_ARG_TGT_ARCH: 'x64',
        VCTOOLSVERSION: '14.42.34433',
        INCLUDE: 'C:\\VC\\include',
        LIB: 'C:\\VC\\lib\\x64',
        LIBPATH: 'C:\\VC\\lib\\x64',
        STAGE3_SIMULATE_HOST: 'linux-x86_64',
        STAGE3_POLICY_SDN: 'C:\\fake.sdn',
        LLVM_PREFIX: 'C:\\evil-llvm',
        LLVM_SYS_231_PREFIX: 'C:\\evil-llvm-sys',
        SIMPLE_CC: 'C:\\evil-cc.exe',
        BOOTSTRAP_STAGE3_FACADE_PATH: 'C:\\evil.shs',
        DOTNET_STARTUP_HOOKS: 'C:\\evil\\hook.dll',
        CORECLR_ENABLE_PROFILING: '1',
        COMPlus_EnableDiagnostics: '1',
        COR_PROFILER: '{evil}',
        PSModulePath: 'C:\\evil\\Modules',
        POWERSHELL_DISTRIBUTION_CHANNEL: 'evil',
        PSExecutionPolicyPreference: 'Unrestricted',
        LLD_REPRODUCE: 'C:\\evil\\repro.tar',
    });
    assert.equal(cleaned.PATH, 'C:\\Windows\\System32');
    assert.equal(cleaned.VSCMD_ARG_TGT_ARCH, 'x64');
    assert.equal(cleaned.VCTOOLSVERSION, '14.42.34433');
    assert.equal(cleaned.INCLUDE, 'C:\\VC\\include');
    assert.equal(cleaned.LIB, 'C:\\VC\\lib\\x64');
    assert.equal(cleaned.LIBPATH, 'C:\\VC\\lib\\x64');
    for (const blocked of ['STAGE3_SIMULATE_HOST', 'STAGE3_POLICY_SDN', 'LLVM_PREFIX', 'LLVM_SYS_231_PREFIX',
        'SIMPLE_CC', 'BOOTSTRAP_STAGE3_FACADE_PATH', 'DOTNET_STARTUP_HOOKS', 'CORECLR_ENABLE_PROFILING',
        'COMPLUS_ENABLEDIAGNOSTICS', 'COR_PROFILER', 'PSMODULEPATH', 'POWERSHELL_DISTRIBUTION_CHANNEL',
        'PSEXECUTIONPOLICYPREFERENCE', 'LLD_REPRODUCE']) {
        assert.equal(blocked in cleaned, false, blocked + ' must be stripped');
    }
});

test('rejects missing, out-of-order and unsuccessful stock P4 terminal traces', () => {
    const rows = ['[build-phase3-phase4] build-mode=file (stock)',
        '=== [P4a] PASS (G-P4A-DYN-SPY-SANITY) ===',
        '=== [P4b:cli-release] Building Stage 4 Release CLI (/c/bin/simple.exe) ===',
        '=== [P4b:simple_test_runner] Building Stage 5 tool (/c/essentials/simple_test_runner.exe) ===',
        '=== [P4b:simple_build_runner] Building Stage 5 tool (/c/essentials/simple_build_runner.exe) ===',
        '=== [P4b] PASS ===', '=== [P4] PASS ==='];
    verifyTerminalTrace(rows.join('\r\n'));
    for (const broken of [
        rows.slice(0, -1),
        rows.filter((_, i) => i !== 1),
        rows.filter((_, i) => i !== 3),
        [...rows, 'failure after stale PASS'],
        [rows[0], rows[2], rows[1], ...rows.slice(3)],
        [rows[0], rows[1], rows[2], rows[4], rows[3], ...rows.slice(5)],
        [rows[0], rows[1], rows[2].replace(') ===', ' ==='), ...rows.slice(3)],
        ['build-mode=shard', ...rows.slice(1)],
        [rows[0], rows[1], rows[2], ...rows.slice(2)],
    ]) {
        assert.throws(() => verifyTerminalTrace(broken.join('\n')), /terminal producer evidence|finish ordinary file mode/);
    }
});

test('rejects a producer whose Windows Phase 3 role or bytes disagree', () => {
    const hash = 'a'.repeat(64);
    const source = 'b'.repeat(40);
    const record = [
        'provenance:', '  schema: simple-win-stage-provenance/1', '  stage: stage3', '  phase: 3',
        '  cli_role: bootstrap_only', '  target: x86_64-pc-windows-msvc', '  abi: msvc',
        '  asset_sha256: ' + hash, '  phase3_bootstrap_sha256: ' + hash, '  source_commit: ' + source,
    ].join('\n');
    assert.equal(phase3Origin(record, hash), source);
    assert.throws(() => phase3Origin(record, 'c'.repeat(64)), /wrong Windows Phase 3/);
    assert.throws(() => phase3Origin(record.replace('stage: stage3', 'stage: stage4'), hash), /wrong Windows Phase 3/);
    assert.throws(() => phase3Origin(record + '\n  phase: 3', hash), /duplicate Windows producer/);
});

test('publishes a witness without overwriting previous evidence or creating PHASE', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'windows-p4-witness.'));
    const file = path.join(root, 'terminal-producer.sdn');
    t.after(() => {
        for (const name of ['terminal-producer.sdn', 'terminal-producer.sdn.new']) {
            const filename = path.join(root, name);
            if (fs.existsSync(filename)) fs.unlinkSync(filename);
        }
        fs.rmdirSync(root);
    });
    writeTerminal(file, { status: 'original' });
    assert.equal(fs.existsSync(file + '.new'), false);
    assert.throws(() => writeTerminal(file, { status: 'replacement' }), { code: 'EEXIST' });
    assert.equal(fs.existsSync(file + '.new'), false);
    assert.equal(fs.readFileSync(file, 'utf8'), 'status: "original"\n');
    assert.equal(fs.existsSync(path.join(root, 'PHASE')), false);
});

test('requires the separately approved physical source snapshot', () => {
    const expected = 'a'.repeat(64);
    verifyExpectedSnapshot(expected, expected);
    for (const wrong of ['', 'b'.repeat(64)]) {
        assert.throws(() => verifyExpectedSnapshot(wrong, expected), /independently pinned input/);
    }
    assert.throws(() => verifyExpectedSnapshot('', ''), /independently pinned input/);
});

test('refuses real Git ignored source and hidden tracked build inputs', t => {
    const temporary = fs.realpathSync(os.tmpdir());
    const root = fs.realpathSync(fs.mkdtempSync(path.join(temporary, 'p4-witness-inputs.')));
    t.after(() => {
        assert.equal(path.dirname(root), temporary);
        assert.match(path.basename(root), /^p4-witness-inputs\./);
        fs.rmSync(root, { recursive: true, force: true });
    });
    const config = path.join(root, 'empty.gitconfig');
    fs.writeFileSync(config, '', { flag: 'wx' });
    const env = { ...gitEnvironment(), GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: config };
    const git = args => execFileSync('git', ['--no-replace-objects', '-C', root, ...args],
        { env, encoding: 'utf8' });
    git(['init', '-q']);
    fs.mkdirSync(path.join(root, 'src/app'), { recursive: true });
    fs.mkdirSync(path.join(root, 'scripts/check'), { recursive: true });
    const tracked = 'src/app/tracked.spl';
    const ignored = 'src/app/private.spl';
    const ignoredScript = 'scripts/check/override.shs';
    fs.writeFileSync(path.join(root, '.gitignore'), ignored + '\n' + ignoredScript + '\n');
    fs.writeFileSync(path.join(root, tracked), 'tracked\n');
    git(['add', '.gitignore', tracked]);
    git(['-c', 'user.name=Contract Fixture', '-c', 'user.email=fixture@example.invalid',
        '-c', 'commit.gpgSign=false', 'commit', '-qm', 'Fixture']);
    verifyInputIndex(git);
    fs.writeFileSync(path.join(root, ignored), 'ignored\n');
    assert.throws(() => verifyInputIndex(git), /ignored source or build input.*private\.spl/);
    fs.unlinkSync(path.join(root, ignored));
    fs.writeFileSync(path.join(root, ignoredScript), '#!/bin/sh\n');
    assert.throws(() => verifyInputIndex(git), /ignored source or build input.*override\.shs/);
    fs.unlinkSync(path.join(root, ignoredScript));
    git(['update-index', '--skip-worktree', tracked]);
    fs.writeFileSync(path.join(root, tracked), 'changed\n');
    assert.throws(() => verifyInputIndex(git), /missing, skipped, uncached or assumed-unchanged build input/);
    git(['update-index', '--no-skip-worktree', tracked]);
    git(['update-index', '--assume-unchanged', tracked]);
    assert.throws(() => verifyInputIndex(git), /missing, skipped, uncached or assumed-unchanged build input/);
    assert.throws(() => verifyInputIndex(() => 'M ' + tracked + '\0'), /missing, skipped, uncached or assumed-unchanged build input/);
    assert.throws(() => verifyInputIndex(() => 'R ' + tracked + '\0'), /missing, skipped, uncached or assumed-unchanged build input/);
    assert.throws(() => verifyInputIndex(() => 'C ' + tracked + '\0'), /missing, skipped, uncached or assumed-unchanged build input/);
    assert.throws(() => verifyInputIndex(() => 'K ' + tracked + '\0'), /missing, skipped, uncached or assumed-unchanged build input/);
    assert.throws(() => verifyInputIndex(() => '? ' + tracked + '\0'), /missing, skipped, uncached or assumed-unchanged build input/);
});

test('requires the stock products to be Windows x64 PE32+ executables', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'p4-witness-pe.'));
    const file = path.join(root, 'product.exe');
    t.after(() => {
        fs.unlinkSync(file);
        fs.rmdirSync(root);
    });
    const bytes = Buffer.alloc(1025);
    bytes.writeUInt16LE(0x5a4d);
    bytes.writeUInt32LE(128, 60);
    bytes.writeUInt32LE(0x4550, 128);
    bytes.writeUInt16LE(0x8664, 132);
    bytes.writeUInt16LE(1, 134);
    bytes.writeUInt16LE(2, 148);
    bytes.writeUInt16LE(0x0002, 150);
    bytes.writeUInt16LE(0x20b, 152);
    fs.writeFileSync(file, bytes);
    verifyX64Pe(file);
    bytes.writeUInt16LE(0x2002, 150);
    fs.writeFileSync(file, bytes);
    assert.throws(() => verifyX64Pe(file), /not a Windows x64 PE/);
    bytes.writeUInt16LE(0x0000, 150);
    fs.writeFileSync(file, bytes);
    assert.throws(() => verifyX64Pe(file), /not a Windows x64 PE/);
    bytes.writeUInt16LE(0x0002, 150);
    bytes.writeUInt16LE(0xaa64, 132);
    fs.writeFileSync(file, bytes);
    assert.throws(() => verifyX64Pe(file), /not a Windows x64 PE/);
    bytes.writeUInt16LE(0x8664, 132);
    bytes.writeUInt16LE(0x10b, 152);
    fs.writeFileSync(file, bytes);
    assert.throws(() => verifyX64Pe(file), /not a Windows x64 PE/);
});

test('the Windows link capsule binds the actual archive, map, PE and selected lld', t => {
    const temporary = fs.realpathSync(os.tmpdir());
    const scratch = fs.realpathSync(fs.mkdtempSync(path.join(temporary, 'p4-link-proof.')));
    const release = path.join(scratch, 'simple.exe');
    const archive = path.join(scratch, 'simple.tar');
    const map = archive + '.map';
    const receipt = archive + '.receipt';
    t.after(() => {
        assert.equal(path.dirname(scratch), temporary);
        assert.match(path.basename(scratch), /^p4-link-proof\./);
        fs.rmSync(scratch, { recursive: true, force: true });
    });
    const originalRelease = Buffer.from('simulated release bytes');
    const originalArchive = Buffer.from('simulated reproduce archive bytes');
    const originalMap = Buffer.from('simulated selected link map');
    fs.writeFileSync(release, originalRelease);
    fs.writeFileSync(archive, originalArchive);
    fs.writeFileSync(map, originalMap);
    const hash = value => createHash('sha256').update(fs.readFileSync(value)).digest('hex');
    const outputSha = hash(release);
    const linkerSha = 'a'.repeat(64);
    const buildReceipt = (archiveHash, outHash, linkHash, mapHash, eol = '\n') => [
        'simple-native-link-reproduce-v1',
        'archive_sha256=' + archiveHash,
        'output_sha256=' + outHash,
        'linker_sha256=' + linkHash,
        'map_sha256=' + mapHash,
        '',
    ].join(eol);
    const originalReceipt = buildReceipt(hash(archive), outputSha, linkerSha, hash(map));
    fs.writeFileSync(receipt, originalReceipt);

    const capsule = verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha);
    assert.equal(capsule.map_sha256, hash(map));
    assert.equal(capsule.receipt_sha256, hash(receipt));

    const crlfReceipt = buildReceipt(hash(archive), outputSha, linkerSha, hash(map), '\r\n');
    fs.writeFileSync(receipt, crlfReceipt);
    const crlfCapsule = verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha);
    assert.equal(crlfCapsule.receipt_sha256, hash(receipt));
    fs.writeFileSync(receipt, originalReceipt);

    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple_test_runner', release, outputSha, linkerSha),
        /ENOENT.*simple_test_runner\.tar/);
    for (const badRole of ['simple_mcp_server', '../simple']) {
        assert.throws(() => verifyProductLinkEvidence(scratch, badRole, release, outputSha, linkerSha),
            /unknown Windows link evidence role/);
    }
    for (const badLinkerSha of ['not-a-sha', 'A'.repeat(64), 'a'.repeat(63)]) {
        assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, badLinkerSha),
            /invalid linker SHA-256/);
    }
    for (const colliding of [archive, map, receipt]) {
        assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', colliding, hash(colliding), linkerSha),
            /overlaps capsule file/);
    }
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, 'b'.repeat(64)),
        /does not bind/);

    fs.writeFileSync(receipt, buildReceipt(hash(archive), 'c'.repeat(64), linkerSha, hash(map)));
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /does not bind/);

    fs.writeFileSync(receipt, 'native-link-reproduce-pending\n');
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /does not bind/);

    fs.writeFileSync(receipt, 'x'.repeat(1025));
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /oversized Windows link capsule receipt/);

    fs.unlinkSync(receipt);
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /ENOENT.*simple\.tar\.receipt/);
    fs.writeFileSync(receipt, originalReceipt);

    fs.appendFileSync(archive, ' changed');
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /does not bind/);
    fs.writeFileSync(archive, '');
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /empty Windows link capsule/);
    fs.writeFileSync(archive, originalArchive);

    fs.appendFileSync(map, ' changed');
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /does not bind/);
    fs.writeFileSync(map, '');
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /empty Windows link capsule/);
    fs.writeFileSync(map, originalMap);

    fs.appendFileSync(release, ' changed');
    assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
        /identity changed/);
    fs.writeFileSync(release, originalRelease);

    const assertSymlinkRejected = (targetPath, aliasPath) => {
        fs.renameSync(aliasPath, targetPath);
        let linked = false;
        try {
            try {
                fs.symlinkSync(targetPath, aliasPath);
                linked = true;
            } catch (err) {
                if (process.platform === 'win32' && err && err.code === 'EPERM') {
                    return;
                }
                throw err;
            }
            assert.throws(() => verifyProductLinkEvidence(scratch, 'simple', release, outputSha, linkerSha),
                /unusable or aliased input/);
        } finally {
            if (linked && fs.lstatSync(aliasPath, { throwIfNoEntry: false })) {
                fs.unlinkSync(aliasPath);
            }
            if (fs.existsSync(targetPath) && !fs.lstatSync(aliasPath, { throwIfNoEntry: false })) {
                fs.renameSync(targetPath, aliasPath);
            }
        }
    };

    assertSymlinkRejected(path.join(scratch, 'real-simple.exe'), release);
    assertSymlinkRejected(path.join(scratch, 'real-simple.tar'), archive);
});

test('formats SIMPLE_P4_LINK_CAPTURE_ROOT as a drive-absolute slash path on Windows', () => {
    const formatted = nativeSlashes('C:\\Users\\runner\\link-evidence');
    assert.equal(formatted, 'C:/Users/runner/link-evidence');
    assert.match(formatted, /^[A-Za-z]:\//);
    assert.equal(formatted.startsWith('/c/'), false);
});
