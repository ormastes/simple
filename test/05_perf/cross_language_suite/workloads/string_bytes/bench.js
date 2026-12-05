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

for (let i = 0; i < length; i++)
    hash = (hash * 131 + bytes[i]) % 1000000007;
console.log(`text_bytes=${length} hash=${hash}`);
