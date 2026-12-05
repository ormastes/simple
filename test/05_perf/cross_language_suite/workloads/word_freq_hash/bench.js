const vocab = Array.from({ length: 500 }, (_, i) => `word_${i}`);
const counts = new Map();
let s = 1234567;
for (let i = 0; i < 30000; i++) {
  s = (s * 48271) % 2147483647;
  const w = vocab[s % 500];
  counts.set(w, (counts.get(w) || 0) + 1);
}
let maxCnt = 0, chk = 0;
for (const c of counts.values()) {
  if (c > maxCnt) maxCnt = c;
  chk = (chk + c * c) % 1000000007;
}
console.log(`word_freq=${counts.size},${maxCnt},${chk}`);
