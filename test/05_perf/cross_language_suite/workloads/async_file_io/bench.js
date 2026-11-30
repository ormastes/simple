const fs = require("fs/promises");
const path = require("path");
const dir = process.env.BENCH_ASYNC_DIR || "/tmp";
const block = Buffer.alloc(1024, 65);
async function worker(wid) {
  const p = path.join(dir, `async_io_js_w${wid}.dat`);
  const fh = await fs.open(p, "w+");
  for (let k = 0; k < 16; k++) await fh.write(block, 0, 1024, k * 1024);
  const buf = Buffer.allocUnsafe(16384);
  await fh.read(buf, 0, 16384, 0);
  await fh.close();
  await fs.unlink(p);
  let s = 0;
  for (let i = 0; i < buf.length; i++) s += buf[i];
  return s;
}
Promise.all([worker(0), worker(1), worker(2), worker(3)]).then((vals) => {
  console.log(`async_io=${vals[0] + vals[1] + vals[2] + vals[3]}`);
});
