const N = 25000;
const arr = new Float64Array(N);
let s = 1234567;
for (let i = 0; i < N; i++) { s = (s * 48271) % 2147483647; arr[i] = s; }
arr.sort();
let chk = 0;
for (let i = 0; i < N; i++) chk = (chk * 131 + arr[i]) % 1000000007;
console.log(`sort_chk=${chk}`);
