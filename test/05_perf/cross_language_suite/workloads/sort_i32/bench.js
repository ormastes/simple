function decimal(s, max) {
  if (!/^(0|[1-9][0-9]*)$/.test(s)) return -1;
  const n = Number(s);
  return Number.isSafeInteger(n) && n <= max && String(n) === s ? n : -1;
}

function heapSort(a) {
  let start = Math.floor(a.length/2), end = a.length;
  while (end > 1) {
    let root = 0;
    if (start > 0) root = --start;
    else { --end; const tmp = a[end]; a[end] = a[0]; a[0] = tmp; }
    const value = a[root];
    while (root*2+1 < end) {
      let child = root*2+1;
      if (child+1 < end && a[child] < a[child+1]) ++child;
      if (a[child] <= value) break;
      a[root] = a[child]; root = child;
    }
    a[root] = value;
  }
}
if (process.argv.length !== 4) process.exit(2);
const n = decimal(process.argv[2],1000000), distribution = decimal(process.argv[3],3);
if (n < 0 || distribution < 0) process.exit(2);
const values = new Int32Array(n);
let state = 1234567, total = 0;
for (let i=0;i<n;++i) {
  state=state*48271%2147483647;
  let v=state%65536;
  if (distribution===1) v=i;
  else if (distribution===2) v=n-1-i;
  else if (distribution===3) v=state%16;
  values[i]=v; total+=v;
}
const sorted = values.slice();
heapSort(sorted);
let sum=0,digest=0;
for(let i=0;i<n;++i) {
  if(i && sorted[i-1]>sorted[i]) process.exit(1);
  sum+=sorted[i]; digest=(digest*131+sorted[i])%1000000007;
}
if(sum!==total) process.exit(1);
console.log("sort_i32="+digest+","+total);
