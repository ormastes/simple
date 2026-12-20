const args = typeof Bun === "undefined" ? process.argv.slice(2) : Bun.argv.slice(2);
if(args.length!==1 || !/^[0-9]+$/.test(args[0])) process.exit(2);
const n=Number(args[0]);
if(!Number.isInteger(n) || n>10000000 || String(n)!==args[0]) process.exit(2);
const flags=new Uint8Array(n+1).fill(1);
flags[0]=0;
if(n>=1)flags[1]=0;
for(let p=2;p*p<=n;++p) if(flags[p]===1)
    for(let m=p*p;m<=n;m+=p) flags[m]=0;
let count=0,last=0,digest=0;
for(let i=0;i<=n;++i) {
    digest=(digest*131+flags[i])%1000000007;
    if(flags[i]===1){++count;last=i;}
}
console.log(`sieve_u8=${count},${last},${digest}`);
