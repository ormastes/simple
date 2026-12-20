const LIMIT = 500000;
const flags = new Uint8Array(LIMIT + 1);
let totalCnt = 0, lastPrime = 0;
for (let r = 0; r < 3; r++) {
  flags.fill(1);
  flags[0] = 0; flags[1] = 0;
  for (let p = 2; p * p <= LIMIT; p++) {
    if (flags[p]) {
      for (let m = p * p; m <= LIMIT; m += p) flags[m] = 0;
    }
  }
  let cnt = 0, last = 0;
  for (let i = 2; i <= LIMIT; i++) {
    if (flags[i]) { cnt++; last = i; }
  }
  totalCnt += cnt; lastPrime = last;
}
console.log(`sieve=${totalCnt},${lastPrime}`);
