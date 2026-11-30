const N = 120;
const NN = N * N;
const a = new Float64Array(NN);
const b = new Float64Array(NN);
const c = new Float64Array(NN);
const tmp = 1.0 / N / N;
for (let i = 0; i < N; i++) {
  for (let j = 0; j < N; j++) {
    a[i * N + j] = tmp * (i - j) * (i + j);
    b[i * N + j] = tmp * ((j - i) + 1.0) * ((i + j) + 1.0);
  }
}
for (let i = 0; i < N; i++) {
  const row = i * N;
  for (let k = 0; k < N; k++) {
    const aik = a[row + k];
    const bk = k * N;
    for (let j = 0; j < N; j++) c[row + j] += aik * b[bk + j];
  }
}
let sum = 0.0;
for (let i = 0; i < NN; i++) sum += c[i];
console.log(`matmul=${Math.trunc(sum * 1000.0)}`);
