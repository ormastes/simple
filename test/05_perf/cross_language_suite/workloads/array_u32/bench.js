const args = typeof Bun === "undefined" ? process.argv.slice(2) : Bun.argv.slice(2);
if (args.length !== 2 || args.some(s => !/^[0-9]+$/.test(s))) process.exit(2);
const seed = Number(args[0]);
const count = Number(args[1]);
if (String(seed) !== args[0] || String(count) !== args[1] || !Number.isInteger(seed) || seed > 0xffffffff ||
    !Number.isInteger(count) || count > 2097152) process.exit(2);

const values = new Uint32Array(count);
let state = seed >>> 0;
for (let i = 0; i < count; i++) {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    values[i] = state;
}
let sum = 0, belowHalf = 0, nonzero = 0;
for (let i = 0; i < count; i++) {
    const number = values[i];
    sum += number;
    if (number < 2147483648) belowHalf++;
    if (number !== 0) nonzero++;
}
console.log(`array_u32=${sum},${belowHalf},${nonzero}`);
