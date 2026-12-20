function evalA(i, j) {
  const ij = i + j;
  return 1.0 / ((ij * (ij + 1)) / 2 + i + 1);
}
function multAv(n, v, av) {
  for (let i = 0; i < n; i++) {
    let s = 0.0;
    for (let j = 0; j < n; j++) s += evalA(i, j) * v[j];
    av[i] = s;
  }
}
function multAtv(n, v, atv) {
  for (let i = 0; i < n; i++) {
    let s = 0.0;
    for (let j = 0; j < n; j++) s += evalA(j, i) * v[j];
    atv[i] = s;
  }
}
function multAtAv(n, v, tmp, out) {
  multAv(n, v, tmp);
  multAtv(n, tmp, out);
}
const N = 200;
const u = new Float64Array(N).fill(1.0);
const v = new Float64Array(N);
const tmp = new Float64Array(N);
for (let it = 0; it < 10; it++) {
  multAtAv(N, u, tmp, v);
  multAtAv(N, v, tmp, u);
}
let vbv = 0.0, vv = 0.0;
for (let i = 0; i < N; i++) { vbv += u[i] * v[i]; vv += v[i] * v[i]; }
console.log(`spectral=${Math.trunc(Math.sqrt(vbv / vv) * 1000000.0)}`);
