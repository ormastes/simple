const fs = require("fs");
const path = process.env.BENCH_IO_FILE || "/tmp/simple_bench_mmap_fallback.txt";
function sumBuf(b) {
  let s = 0;
  for (let i = 0; i < b.length; i++) s = (s + b[i]) % 2147483647;
  return s;
}
let mmapChk = 0, readChk = 0;
for (let r = 0; r < 5; r++) {
  const b1 = fs.readFileSync(path);
  mmapChk = (mmapChk + sumBuf(b1)) % 2147483647;
  const fd = fs.openSync(path, "r");
  const st = fs.fstatSync(fd);
  const b2 = Buffer.allocUnsafe(st.size);
  let off = 0;
  while (off < st.size) {
    const n = fs.readSync(fd, b2, off, st.size - off, off);
    if (n <= 0) break;
    off += n;
  }
  fs.closeSync(fd);
  readChk = (readChk + sumBuf(b2)) % 2147483647;
}
console.log(`file_io=${mmapChk},${readChk}`);
