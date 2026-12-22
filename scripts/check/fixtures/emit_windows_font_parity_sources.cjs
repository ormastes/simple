'use strict';

// This fixture reads literal source strings. It does not invoke the Simple emitter.
const fs = require('node:fs');
const { createHash } = require('node:crypto');
const { spawnSync } = require('node:child_process');
const path = require('node:path');

const SOURCE = 'src/lib/common/gpu/font_atlas_composite.spl';
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex');

function literals(source, name, documented) {
    const start = new RegExp(`^(?:pub )?fn ${name}\\(\\) -> text:$`, 'm').exec(source);
    if (!start) throw new Error(`missing literal owner ${name}`);
    const remaining = source.slice(start.index + start[0].length + 1);
    const body = remaining.split(/\n(?=\S)/, 1)[0].trimEnd();
    const lines = (documented ? body.replace(/^    """[^]*?"""\n/, '') : body).split('\n');
    return lines.map((line, index) => {
        const entry = /^    ("(?:[^"\\]|\\.)*")( \+)?$/.exec(line);
        if (!entry || Boolean(entry[2]) !== (index < lines.length - 1)) {
            throw new Error(`nonliteral or unexpected operator in ${name}`);
        }
        return JSON.parse(entry[1]);
    }).join('');
}

function main(root, revision, output) {
    if (!root || !output || !/^[0-9a-f]{40}$/.test(revision ?? '')) throw new Error('expected ROOT COMMIT OUTPUT');
    const result = spawnSync('git', ['--no-replace-objects', '-C', root, 'show', `${revision}:${SOURCE}`]);
    if (result.error || result.status !== 0) throw new Error('could not read pinned literal source');
    const pinned = result.stdout;
    if (!pinned.equals(fs.readFileSync(path.join(root, SOURCE)))) throw new Error('literal source differs from Git candidate');
    const source = new TextDecoder('utf-8', { fatal: true }).decode(pinned).replace(/\r\n/g, '\n');
    const opencl = literals(source, 'font_atlas_composite_opencl_source', false);
    const escaped = literals(source, 'font_atlas_composite_directx_hlsl_source', true);
    if (/[{}]/.test(escaped.replace(/\{\{|\}\}/g, ''))) throw new Error('unpaired HLSL braces in Simple source');
    const hlsl = escaped.replace(/\{\{/g, '{').replace(/\}\}/g, '}');
    if (!opencl.includes('__kernel void simple_font_atlas_composite_v1_u32(') ||
        !hlsl.includes('void cs_font_atlas_composite_packed(')) throw new Error('expected both production kernel entries');

    fs.writeFileSync(path.join(output, 'font.cl'), opencl, { flag: 'wx' });
    fs.writeFileSync(path.join(output, 'font.hlsl'), hlsl, { flag: 'wx' });
    process.stdout.write(`font_source_commit=${revision}\nfont_literal_owner_sha256=${digest(pinned)}\n` +
        `font_opencl_sha256=${digest(opencl)}\nfont_hlsl_sha256=${digest(hlsl)}\n`);
}

try {
    main(...process.argv.slice(2));
} catch (error) {
    process.stderr.write(`FAIL: ${error.message}\n`);
    process.exitCode = 1;
}
