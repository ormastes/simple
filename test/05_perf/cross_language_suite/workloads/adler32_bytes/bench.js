const args=process.argv.slice(2);if(args.length!==2||args.some(s=>! /^(0|[1-9][0-9]*)$/.test(s)))process.exit(2);
const [seed,n]=args.map(Number);if(!Number.isSafeInteger(seed)||!Number.isSafeInteger(n)||seed>255||n>8388608||String(seed)!==args[0]||String(n)!==args[1])process.exit(2);
const bytes=new Uint8Array(n);for(let i=0;i<n;i++)bytes[i]=(seed+i*17)%256;
let a=1,b=0;for(let i=0;i<n;i++){a=(a+bytes[i])%65521;b=(b+a)%65521;}
process.stdout.write(`adler32=${b*65536+a}\n`);
