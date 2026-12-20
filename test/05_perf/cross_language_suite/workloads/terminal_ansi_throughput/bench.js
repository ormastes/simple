const parts = [];
for (let i = 0; i < 5000; i++) {
  const r = (i * 17) % 256, g = (i * 31) % 256, b = (i * 47) % 256;
  parts.push(`\x1b[38;2;${r};${g};${b}mcell_${i}\x1b[0m\n`);
}
const buf = Buffer.from(parts.join(""), "utf8");
let chk = 0;
for (let i = 0; i < buf.length; i++) chk = (chk * 31 + buf[i]) % 1000000007;
console.log(`term_ansi=${buf.length},${chk}`);
