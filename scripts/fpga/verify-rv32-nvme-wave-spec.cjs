#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { execFileSync } = require('node:child_process');
const { parseArgs, TextDecoder } = require('node:util');

const SPEC = 'caret_rv32_wave_spec.spl';

function digest(file) {
    return createHash('sha256').update(file).digest('hex');
}

function readRegular(file) {
    if (!fs.lstatSync(file, { throwIfNoEntry: false })?.isFile()) {
        throw new Error(`expected a regular retained file: ${file}`);
    }
    return fs.readFileSync(file);
}

function verify(checkout, output, receiptSha256) {
    if (!/^[0-9a-f]{64}$/.test(receiptSha256)) {
        throw new Error('expected the independently retained receipt SHA-256');
    }
    const receipt = readRegular(path.join(output, 'receipt.sdn'));
    if (digest(receipt) !== receiptSha256) throw new Error('waveform receipt SHA-256 mismatch');
    const lines = new TextDecoder('utf-8', { fatal: true }).decode(receipt).split(/\r?\n/);
    if (lines[0] !== 'schema: "simple.language-reference-j08-wave-evidence/v2"') {
        throw new Error('unsupported waveform receipt schema');
    }
    const revisions = lines.filter(line => line.startsWith('checkout_head:'));
    const revision = revisions.length === 1 && /^checkout_head: "([0-9a-f]{40})"$/.exec(revisions[0])?.[1];
    if (!revision) throw new Error('expected one exact source revision in the waveform receipt');
    const env = Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^GIT_/i.test(name)));
    const query = (...args) => execFileSync('git', ['--no-replace-objects', '-C', checkout, ...args],
        { encoding: 'utf8', env }).trim();
    if (fs.realpathSync(query('rev-parse', '--show-toplevel')) !== fs.realpathSync(checkout)) {
        throw new Error('expected a checkout root');
    }
    const head = query('rev-parse', '--verify', 'HEAD');
    if (head !== revision) throw new Error(`checkout HEAD ${head} differs from waveform source ${revision}`);
    if (query('status', '--porcelain=v1', '--untracked-files=no')) {
        throw new Error('tracked files in the candidate checkout are dirty');
    }
    const records = lines.filter(line => line.startsWith(`  { name: "${SPEC}"`));
    const expected = records.length === 1 &&
        /^  \{ name: "caret_rv32_wave_spec\.spl", sha256: "([0-9a-f]{64})" \},?$/.exec(records[0])?.[1];
    if (!expected) throw new Error('expected one Caret SSpec digest in the waveform receipt');
    const actual = digest(readRegular(path.join(output, SPEC)));
    if (actual !== expected) throw new Error('generated Caret SSpec SHA-256 mismatch');
    return { revision, actual };
}

try {
    const { values } = parseArgs({ options: {
        'checkout': { type: 'string' }, 'output': { type: 'string' },
        'receipt-sha256': { type: 'string' }, 'help': { type: 'boolean', short: 'h' },
    } });
    const usage = 'Usage: node verify-rv32-nvme-wave-spec.cjs --checkout ROOT --output DIRECTORY --receipt-sha256 SHA256';
    if (values.help) {
        console.log(usage);
    } else {
        if (!values.checkout || !values.output || !values['receipt-sha256']) throw new Error(usage);
        const { revision, actual } = verify(values.checkout, values.output, values['receipt-sha256']);
        console.log(`PASS Caret waveform SSpec preflight source=${revision} fixture_sha256=${actual}`);
    }
} catch (error) {
    console.error(`FAIL Caret waveform SSpec preflight: ${error.message}`);
    process.exitCode = 1;
}
