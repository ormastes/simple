const crypto = require("crypto");
const buf = Buffer.alloc(65536);
for (let i = 0; i < 65536; i++) buf[i] = (i * 17 + 31) & 0xff;
let acc0 = 0, acc1 = 0;
for (let r = 0; r < 4; r++) {
  const dig = crypto.createHash("sha256").update(buf).digest();
  const h0 = dig.readUInt32BE(0);
  const h1 = dig.readUInt32BE(4);
  const h7 = dig.readUInt32BE(28);
  acc0 = (acc0 ^ h0) >>> 0;
  acc1 = (acc1 + ((h1 ^ h7) >>> 0)) >>> 0;
  buf[0] = (buf[0] + 1) & 0xff;
}
console.log(`sha256=${acc0},${acc1}`);
