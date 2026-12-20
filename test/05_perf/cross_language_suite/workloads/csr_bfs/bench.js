function decimal(s, max) {
  if (!/^(0|[1-9][0-9]*)$/.test(s)) return -1;
  const n = Number(s);
  return Number.isSafeInteger(n) && n <= max && String(n) === s ? n : -1;
}

function bfs(offsets,targets){
  const n=offsets.length-1, distances=new Int32Array(n), queue=new Int32Array(n);
  distances.fill(-1);
  let head=0,tail=1;
  queue[0]=0;distances[0]=0;
  while(head<tail){
    const u=queue[head++];
    for(let e=offsets[u];e<offsets[u+1];++e){
      const v=targets[e];
      if(distances[v]===-1){
        distances[v]=distances[u]+1;queue[tail++]=v;
      }
    }
  }
  return distances;
}
if (process.argv.length!==4) process.exit(2);
const n=decimal(process.argv[2],100000),degree=decimal(process.argv[3],16);
if(n<1||degree<1) process.exit(2);
const active=n-Math.floor(n/8);
const offsets=new Int32Array(n+1),targets=new Int32Array(n*degree);
let state=1234567;
for(let u=0;u<n;++u){
  offsets[u]=u*degree;
  const lo=u<active?0:active,hi=u<active?active:n;
  for(let j=0;j<degree;++j){
    state=state*48271%2147483647;
    targets[u*degree+j]=lo+(j===0?(u-lo+1)%(hi-lo):state%(hi-lo));
  }
}
offsets[n]=n*degree;
const distances=bfs(offsets,targets);
let reachable=0,farthest=0,digest=0;
for(const d of distances){
  if(d>=0) ++reachable;
  if(d>farthest) farthest=d;
  digest=(digest*131+d+1)%1000000007;
}
if(reachable!==active) process.exit(1);
console.log("csr_bfs="+digest+","+reachable+","+farthest);
