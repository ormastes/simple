const raw = process.argv[2];
const count = Number(raw);
if (process.argv.length !== 3 || !Number.isInteger(count) || count < 0 ||
    count > 1000000 || String(count) !== raw) process.exit(2);
const pattern = Uint8Array.of(97,237,149,156,240,159,153,130,101,204,129,90,32);
const offsets = [0,1,4,8,11,12,13];
const length = Math.floor(count / 6) * 13 + offsets[count % 6];
const bytes = new Uint8Array(length);
let written = 0;
for (let i = 0; i < count; i++) {
    const fragment = i % 6;
    for (let j = offsets[fragment]; j < offsets[fragment+1]; j++)
        bytes[written++] = pattern[j];
}
let hash = 0;

// Traverse UTF-8 explicitly. JS UTF-16 indexing is not used.
let offset = 0, scalars = 0, hits = 0, last = -1;
while (offset < length) {
    const first = bytes[offset];
    let scalar = first, width = 1;
    if (first >= 240) { width = 4; scalar = first % 8; }
    else if (first >= 224) { width = 3; scalar = first % 16; }
    else if (first >= 192) { width = 2; scalar = first % 32; }
    for (let j = 1; j < width; j++)
        scalar = scalar * 64 + bytes[offset+j] % 64;
    hash = (hash * 131 + scalar) % 1000000007;
    if (scalar === 128578) { hits++; last = scalars; }
    scalars++;
    offset += width;
}
console.log(`scalar_count=${scalars} hash=${hash} hits=${hits} last=${last}`);
