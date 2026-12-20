const N = 9;
const perm = new Int32Array(N);
const perm1 = new Int32Array(N);
const count = new Int32Array(N);
for (let i = 0; i < N; i++) perm1[i] = i;
let maxFlips = 0, checksum = 0, permCount = 0, r = N;
outer: while (true) {
  while (r !== 1) { count[r - 1] = r; r--; }
  for (let k = 0; k < N; k++) perm[k] = perm1[k];
  let flips = 0;
  while (perm[0] !== 0) {
    const p0 = perm[0];
    const half = (p0 + 1) >> 1;
    for (let lo = 0; lo < half; lo++) {
      const hi = p0 - lo;
      const t = perm[lo]; perm[lo] = perm[hi]; perm[hi] = t;
    }
    flips++;
  }
  if (flips > maxFlips) maxFlips = flips;
  checksum += (permCount % 2 === 0) ? flips : -flips;
  permCount++;
  while (true) {
    if (r === N) break outer;
    const p0 = perm1[0];
    for (let j = 0; j < r; j++) perm1[j] = perm1[j + 1];
    perm1[r] = p0;
    count[r]--;
    if (count[r] > 0) break;
    r++;
  }
}
console.log(`fannkuch=${checksum},${maxFlips}`);
