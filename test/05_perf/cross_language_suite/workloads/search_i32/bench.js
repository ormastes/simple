const args=typeof Bun==="undefined"?process.argv.slice(2):Bun.argv.slice(2);
if(args.length!==3 || args.some(s=>!/^[0-9]+$/.test(s)))process.exit(2);
const [n,q,mode]=args.map(Number);
if(args.some((s,i)=>String([n,q,mode][i])!==s)||!Number.isInteger(n)||!Number.isInteger(q)||!Number.isInteger(mode)||n>1e6||q>1e6||mode>1||(mode===0&&n*q>1e8))process.exit(2);
const keys=new Int32Array(n);
for(let i=0;i<n;i++)keys[i]=2*i;
let hits=0,digest=0,slot=0;
for(let i=0;i<q;i++){
    const target=2*slot+i%2;
    let lo=0,hi=n;
    if(mode===1){while(lo<hi){const mid=lo+Math.floor((hi-lo)/2);if(keys[mid]<target)lo=mid+1;else hi=mid;}}
    else{while(lo<n&&keys[lo]!==target)lo++;}
    const hit=lo<n&&keys[lo]===target;
    if(hit)hits++;
    digest=(digest*131+(hit?lo+1:0))%1000000007;
    if(n>0)slot=(slot+48271)%n;
}
console.log(`search_i32=${hits},${digest}`);
