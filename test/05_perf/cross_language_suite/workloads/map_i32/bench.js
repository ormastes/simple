const args=process.argv.slice(2); if(args.length!==2||args.some(s=>! /^(0|[1-9][0-9]*)$/.test(s)))process.exit(2);
const [n,q]=args.map(Number); if(!Number.isSafeInteger(n)||!Number.isSafeInteger(q)||n>1000000||q>1000000||String(n)!==args[0]||String(q)!==args[1])process.exit(2);
let cap=1;while(cap<=2*n)cap*=2;
const keys=new Int32Array(cap);keys.fill(-1);const vals=new Int32Array(cap);
function slot(k){let i=k*65599%cap;while(keys[i]!==-1&&keys[i]!==k)i=(i+1)%cap;return i;}
for(let i=0;i<n;i++){const j=slot(i*4);keys[j]=i*4;vals[j]=i*3+7;}
for(let i=0;i<n;i+=3)vals[slot(i*4)]=i*5+11;
let hits=0,misses=0,digest=0,final=0;
for(let i=0;i<q;i++){let k=n? i*17%n*4:0;if(i%3===0)k++;const j=slot(k);let v=-1;if(keys[j]===k){hits++;v=vals[j];}else misses++;digest=(digest*131+v+1)%1000000007;}
for(let i=0;i<n;i++)final=(final*131+vals[slot(i*4)]+1)%1000000007;
process.stdout.write(`map_i32=${hits},${misses},${digest},${final}\n`);
