const N = 10;
const cols = new Uint8Array(N), d1 = new Uint8Array(2 * N), d2 = new Uint8Array(2 * N);
function solve(row) {
  if (row === N) return 1;
  let tot = 0;
  for (let c = 0; c < N; c++) {
    const i1 = row - c + N - 1, i2 = row + c;
    if (!cols[c] && !d1[i1] && !d2[i2]) {
      cols[c] = d1[i1] = d2[i2] = 1;
      tot += solve(row + 1);
      cols[c] = d1[i1] = d2[i2] = 0;
    }
  }
  return tot;
}
let acc = 0;
for (let r = 0; r < 5; r++) acc += solve(0);
console.log(`queens=${acc}`);
