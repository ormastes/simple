const args=typeof Bun==="undefined"?process.argv.slice(2):Bun.argv.slice(2);
if(args.length!==1||!/^[0-9]+$/.test(args[0]))process.exit(2);
const n=Number(args[0]);
if(!Number.isInteger(n)||n>32||String(n)!==args[0])process.exit(2);
function fib(n){if(n<2)return n;return fib(n-1)+fib(n-2);}
console.log(`fib_i64=${fib(n)}`);
