#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { execFileSync, spawnSync } = require('node:child_process');
const { createRequire } = require('node:module');
const { parseArgs, TextDecoder } = require('node:util');
const { compileFunction } = require('node:vm');

const UNIT = 'tb_rv32_nvme_host_axi_mmio';
const DUT = `/${UNIT}/dut`;
const MAILBOX = 's_mailbox';
const COMPLETE = [MAILBOX, 's_cqe_aw_w', 's_cqe_b', 's_cqe_aw_w', 's_cqe_b',
    's_cqe_aw_w', 's_cqe_b', 's_cqe_aw_w', 's_cqe_b'];
const COMMANDS = ['0x06', '0x02'];
const STATES = [MAILBOX, 's_cqe_aw_w', 's_cqe_b'];
const NOTE = 'Modeled firmware; only opcodes 0x06 and 0x02 and mailbox/CQE completion states';
const METRICS = ['input_values', 'fsm_states', 'distinct_pairs'];
const SPEC = 'caret_rv32_wave_spec.spl';
const decoder = new TextDecoder('utf-8', { fatal: true });

class IncompleteTrace extends Error {}

function run(tool, args, directory, name) {
    const log = fs.openSync(path.join(directory, name), 'w');
    try {
        const result = spawnSync(tool, args, { cwd: directory, stdio: ['ignore', log, log] });
        if (result.error) throw result.error;
        if (result.status !== 0) {
            throw new Error(`${path.basename(tool)} ${args[0]} failed (${result.signal ?? result.status}); see ${path.join(directory, name)}`);
        }
    } finally {
        fs.closeSync(log);
    }
}

function signalIds(hierarchy, name, width) {
    const prefix = `signal ${DUT}/${name}: `;
    const matches = hierarchy.split(/\r?\n/).filter(line => line.startsWith(prefix));
    const suffix = matches.length === 1 && /: #(\d+)(?:-#(\d+))?$/.exec(matches[0]);
    if (!suffix) throw new Error(`expected one waveform signal at ${DUT}/${name}`);
    const [first, last] = [Number(suffix[1]), Number(suffix[2] ?? suffix[1])];
    if (!Number.isSafeInteger(first) || !Number.isSafeInteger(last) || last - first + 1 !== width) {
        throw new Error(`unexpected width for ${DUT}/${name}`);
    }
    return Array.from({ length: width }, (_, offset) => first + offset);
}

function readBits(values, ids) {
    const bits = ids.map(id => values.get(id) ?? '?').join('');
    if (!/^[01]+$/.test(bits)) throw new Error('waveform is missing initialized SQE or index bits');
    return Number.parseInt(bits, 2);
}

function observations(data, stateId, wordIds, queueId, indexIds, secondWord, cutoff) {
    const ticks = new Map();
    let time;
    let fetched = false;
    for (const line of data.split(/\r?\n/)) {
        const tick = /^Time is (\d+) fs$/.exec(line);
        if (tick) time = Number(tick[1]);
        const update = /^#(\d+): ('[^']'|s_\w+) \(\d+\)$/.exec(line);
        if (time === undefined || !update) continue;
        if (!ticks.has(time)) ticks.set(time, new Map());
        const id = Number(update[1]);
        const value = update[2].replace(/^'|'$/g, '');
        ticks.get(time).set(id, value);
        if (id === stateId && value === 's_fetch_r') fetched = true;
    }
    if (time !== cutoff || !fetched) {
        throw new Error('waveform does not show the expected capture limit and RTL fetch');
    }
    const values = new Map();
    const completed = [];
    let state;
    let active;
    for (const [tick, updates] of ticks) {
        for (const [id, value] of updates) values.set(id, value);
        const next = values.get(stateId);
        if (next === state) continue;
        if (next === MAILBOX) {
            if (state !== 's_fetch_r' || readBits(values, indexIds) !== 15 || values.get(queueId) !== '0' || active) {
                throw new Error(`unqualified mailbox entry at ${tick} fs`);
            }
            active = { word: readBits(values, wordIds), sequence: [] };
        }
        if (active && STATES.includes(next)) active.sequence.push([next, tick]);
        if (active && (next === 's_idle' || next === 's_fetch_ar')) {
            completed.push(active);
            active = undefined;
        }
        state = next;
    }
    if (active || completed.length !== 2) throw new IncompleteTrace('expected two completed SQEs');
    if (completed[0].word !== 0x12340006 || completed[1].word !== secondWord) {
        throw new Error('unexpected SQE command words');
    }
    return completed.flatMap(({ word, sequence }) => {
        if (sequence.length !== COMPLETE.length || sequence.some(([stateName], index) => stateName !== COMPLETE[index])) {
            throw new Error(`incorrect CQE state sequence for ${word.toString(16).padStart(8, '0')}`);
        }
        const command = `0x${(word & 0xff).toString(16).padStart(2, '0')}`;
        const full = `0x${word.toString(16).padStart(8, '0')}`;
        return sequence.map(([stateName, tick]) => [full, command, stateName, tick]);
    });
}

function simulate(ghdl, dump, endpoint, testbench, directory, opcodeOption, stopTime, complete) {
    fs.mkdirSync(directory);
    if (complete) {
        run(ghdl, ['-a', '--std=08', endpoint, testbench], directory, 'analysis.log');
        run(ghdl, ['-e', '--std=08', UNIT], directory, 'elaboration.log');
    }
    run(ghdl, ['-r', '--std=08', `--workdir=${complete ? '.' : '../variant'}`, UNIT, ...opcodeOption,
        '--assert-level=error', `--stop-time=${stopTime}`, '--wave=sim.ghw'], directory, 'sim.log');
    const marker = decoder.decode(fs.readFileSync(path.join(directory, 'sim.log')));
    if ([...marker.matchAll(/: RV32_NVME_HOST_AXI_PASS\s*$/gm)].length !== Number(complete)) {
        throw new Error(`unexpected fixture completion status in ${directory}`);
    }
    run(dump, ['-H', 'sim.ghw'], directory, 'hierarchy.txt');
    const hierarchy = decoder.decode(fs.readFileSync(path.join(directory, 'hierarchy.txt')));
    const [state, word, queue, index] = [['state_q', 1], ['sqe_q', 512], ['qid_q', 1], ['fetch_index_q', 5]]
        .map(([name, width]) => signalIds(hierarchy, name, width));
    const wordBits = word.slice(0, 32);
    const selection = [state, wordBits, queue, index]
        .map(ids => ids.length > 1 ? `${ids[0]}-${ids.at(-1)}` : String(ids[0])).join(',');
    run(dump, ['-s', '-f', selection, 'sim.ghw'], directory, 'signals.txt');
    return [decoder.decode(fs.readFileSync(path.join(directory, 'signals.txt'))), state[0], wordBits, queue[0], index];
}

function digest(bytes) {
    return createHash('sha256').update(bytes).digest('hex');
}

function coverageCounts(rows) {
    if (!rows.length || rows.some(([, opcode, state]) => !COMMANDS.includes(opcode) || !STATES.includes(state))) {
        throw new Error('empty or out-of-domain coverage observations');
    }
    return [
        new Set(rows.map(([, opcode]) => opcode)).size,
        new Set(rows.map(([, , state]) => state)).size,
        new Set(rows.map(([, opcode, state]) => `${opcode}:${state}`)).size,
    ];
}

function renderSpec(caret, template, revision, counts) {
    const end = caret.indexOf('\ndescribe "Caret Traceability View system journeys":');
    if (end < 0) throw new Error('Caret coverage fixture has no shared test preamble');
    const replacements = {
        REVISION: JSON.stringify(revision), NOTE: JSON.stringify(NOTE),
        CMD_BITS: Math.log2(COMMANDS.length), TOTAL_STATES: STATES.length,
    };
    if (!Number.isInteger(replacements.CMD_BITS)) throw new Error('coverage command domain is not a power of two');
    for (const [lane, prefix] of [['baseline', 'BASE'], ['variant', 'VAR']]) {
        for (const [index, field] of ['VALUES', 'STATES', 'PAIRS'].entries()) {
            replacements[`${prefix}_${field}`] = counts[lane][index];
        }
    }
    const fields = new Set([...template.matchAll(/@([A-Z_]+)@/g)].map(match => match[1]));
    if (fields.size !== Object.keys(replacements).length || [...fields].some(field => !Object.hasOwn(replacements, field))) {
        throw new Error('unexpected Caret coverage template fields');
    }
    const scenario = template.replace(/@([A-Z_]+)@/g, (_, field) => String(replacements[field]));
    return caret.slice(0, end) + '\ndescribe "Source-bound Caret RV32 waveform coverage":\n' + scenario;
}

function bootstrapGit() {
    const name = process.platform === 'win32' ? 'git.exe' : 'git';
    for (const directory of (process.env.PATH ?? '').split(path.delimiter)) {
        if (!path.isAbsolute(directory)) continue;
        const candidate = path.join(directory, name);
        try {
            fs.accessSync(candidate, fs.constants.X_OK);
            const resolved = fs.realpathSync(candidate);
            if (fs.statSync(resolved).isFile()) return resolved;
        } catch (error) {
            if (!['ENOENT', 'ENOTDIR', 'EACCES'].includes(error.code)) throw error;
        }
    }
    throw new Error('Git executable is unavailable');
}

function explicitToolPath(name) {
    return /[/\\]/.test(name) ? path.resolve(name) : name;
}

function produce(options) {
    const output = path.resolve(options.output);
    const gate = fs.realpathSync(__filename);
    const repo = path.resolve(path.dirname(gate), '../..');
    const rtl = path.join(repo, 'examples/09_embedded/fpga_riscv/rtl');
    const helperPath = 'scripts/check/git-input-verifier.cjs';
    const checker = path.join(repo, helperPath);
    const git = bootstrapGit();
    const gitSha256 = digest(fs.readFileSync(git));
    const gitEnv = Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^GIT_/i.test(name)));
    const query = (...args) => {
        if (digest(fs.readFileSync(git)) !== gitSha256) throw new Error('Git executable changed');
        return execFileSync(git, ['--no-replace-objects', '-C', repo, ...args], { env: gitEnv });
    };
    const revision = decoder.decode(query('rev-parse', '--verify', 'HEAD')).trim();
    if (!/^[0-9a-f]{40}$/.test(revision)) throw new Error('expected an exact Git checkout commit');
    const helperBytes = query('show', `${revision}:${helperPath}`);
    if (!fs.lstatSync(checker).isFile() || !helperBytes.equals(fs.readFileSync(checker))) {
        throw new Error('Git input verifier differs from the checkout commit');
    }
    // Compile the verified bytes instead of opening the checkout file a second time.
    const helperModule = { exports: {} };
    compileFunction(decoder.decode(helperBytes), ['require', 'module'], { filename: checker })(
        createRequire(checker), helperModule,
    );
    const { resolveExecutable, verifyGitInputs } = helperModule.exports;
    const ghdl = resolveExecutable(explicitToolPath(options.ghdl));
    const dump = resolveExecutable(explicitToolPath(options.ghwdump));
    const sources = {
        gate,
        git_input_verifier: checker,
        endpoint: path.join(rtl, 'rv32_nvme_axi.vhd'),
        testbench: path.join(rtl, `${UNIT}.vhd`),
        caret_spec: path.join(repo, 'test/03_system/app/llm_caret/feature/caret_traceability_view_spec.spl'),
        caret_case: path.join(repo, 'test/fixtures/traceability/j08_rv32_wave_case.spl'),
    };
    const inputs = { git, ghdl, ghwdump: dump, ...sources };
    const inputDigests = Object.fromEntries(Object.entries(inputs).map(([name, file]) => [name, digest(fs.readFileSync(file))]));
    const inventory = Object.values(sources).map(file => path.relative(repo, file).split(path.sep).join('/'));
    const gitInputs = { checkout: repo, revision, inventory, git, gitSha256, requireHead: true };
    verifyGitInputs(gitInputs);
    fs.mkdirSync(output);
    run(ghdl, ['--version'], output, 'ghdl-version.txt');
    const rows = [];
    const counts = {};
    for (const [lane, opcode, second, expected] of [
        ['baseline', [], 0x56780006, [1, 3, 3]], ['variant', ['-gSECOND_OPCODE=2'], 0x56780002, [2, 3, 6]],
    ]) {
        const trace = simulate(ghdl, dump, sources.endpoint, sources.testbench, path.join(output, lane), opcode, '2us', true);
        const seen = observations(...trace, second, 2_000_000_000);
        counts[lane] = coverageCounts(seen);
        if (counts[lane].some((count, index) => count !== expected[index])) {
            throw new Error(`unexpected ${lane} coverage counts: ${counts[lane].join(',')}`);
        }
        for (const row of seen) rows.push([lane, ...row].join(','));
    }
    const truncated = simulate(ghdl, dump, sources.endpoint, sources.testbench, path.join(output, 'truncated'),
        ['-gSECOND_OPCODE=2'], '700ns', false);
    try {
        observations(...truncated, 0x56780002, 700_000_000);
        throw new Error('truncated waveform was accepted');
    } catch (error) {
        if (!(error instanceof IncompleteTrace)) throw error;
    }
    fs.writeFileSync(path.join(output, 'observed-state-opcode.csv'),
        ['lane,sqe_dw0,opcode,rtl_state,time_fs', ...rows, ''].join('\n'));
    const spec = renderSpec(decoder.decode(fs.readFileSync(sources.caret_spec)),
        decoder.decode(fs.readFileSync(sources.caret_case)), revision, counts);
    fs.writeFileSync(path.join(output, SPEC), spec);
    for (const [name, file] of Object.entries(inputs)) {
        if (digest(fs.readFileSync(file)) !== inputDigests[name]) {
            throw new Error(`source or simulator changed during waveform capture: ${name}`);
        }
    }
    verifyGitInputs(gitInputs);
    const artifacts = { ...inputDigests };
    for (const lane of ['baseline', 'variant', 'truncated']) {
        for (const name of fs.readdirSync(path.join(output, lane)).sort()) {
            if (['.log', '.ghw', '.txt'].includes(path.extname(name))) {
                artifacts[`${lane}/${name}`] = digest(fs.readFileSync(path.join(output, lane, name)));
            }
        }
    }
    for (const name of ['ghdl-version.txt', 'observed-state-opcode.csv', SPEC]) {
        artifacts[name] = digest(fs.readFileSync(path.join(output, name)));
    }
    const coverage = Object.entries(counts).flatMap(([lane, values]) =>
        METRICS.map((metric, index) => `${lane}_${metric}: ${values[index]}`));
    const records = Object.entries(artifacts).map(([name, hash]) => `  { name: ${JSON.stringify(name)}, sha256: "${hash}" }`);
    fs.writeFileSync(path.join(output, 'receipt.sdn'), [
        'schema: "simple.language-reference-j08-wave-evidence/v2"',
        `checkout_head: ${JSON.stringify(revision)}`,
        'target: "rv32-nvme-axi-h1-endpoint"', 'firmware: "testbench_model"',
        `reduced_domain_note: ${JSON.stringify(NOTE)}`,
        `command_values: ${JSON.stringify(COMMANDS)}`,
        `fsm_states: ${JSON.stringify(STATES)}`,
        ...coverage, 'truncated_wave: "refused"', 'artifacts: [', records.join(',\n'), ']', '',
    ].join('\n'));
    console.log('PASS RV32 NVMe modeled-firmware waveform: 3 baseline pairs, 6 variant pairs, truncated refused');
}

if (require.main === module) {
    try {
        const { values } = parseArgs({ options: {
            output: { type: 'string' }, ghdl: { type: 'string', default: 'ghdl' },
            ghwdump: { type: 'string', default: 'ghwdump' }, help: { type: 'boolean', short: 'h' },
        } });
        const usage = 'Usage: node check-rv32-nvme-opcode-wave.cjs --output NEW_DIRECTORY [--ghdl FILE] [--ghwdump FILE]';
        if (values.help) {
            console.log(usage);
        } else {
            if (!values.output) throw new Error(usage);
            produce(values);
        }
    } catch (error) {
        console.error(`FAIL RV32 NVMe waveform gate: ${error.message}`);
        process.exitCode = 1;
    }
}

module.exports = { coverageCounts, observations };
