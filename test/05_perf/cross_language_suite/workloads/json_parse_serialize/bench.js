const arr = [];
for (let i = 0; i < 100; i++) {
  arr.push({ id: i, name: `item_${i}`, val: (i * 37 + 13) % 1000, ok: i % 2 === 0 });
}
const payload = JSON.stringify(arr);
let totalBytes = 0, sumVals = 0;
for (let r = 0; r < 20; r++) {
  const parsed = JSON.parse(payload);
  for (let i = 0; i < parsed.length; i++) sumVals += parsed[i].id + parsed[i].val;
  const out = JSON.stringify(parsed);
  totalBytes += Buffer.byteLength(out, "utf8");
}
console.log(`json_chk=${totalBytes},${sumVals}`);
