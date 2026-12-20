let s = 1234567;
for (let i = 0; i < 100000; i++) s = (s * 48271) % 2147483647;
console.log(`loader_ok=${s}`);
