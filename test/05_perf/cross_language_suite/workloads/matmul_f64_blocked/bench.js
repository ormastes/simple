const args=process.argv.slice(2);
if(args.length!==1 || !/^(0|[1-9][0-9]*)$/.test(args[0])) process.exit(2);
const n=Number(args[0]);if(!Number.isSafeInteger(n)||n>512)process.exit(2);
const a=new Float64Array(n*n),b=new Float64Array(n*n),c=new Float64Array(n*n);
for(let i=0;i<n;i++) for(let j=0;j<n;j++){a[i*n+j]=((i*5+j*3)%17-8)*0.125;b[i*n+j]=((i*7+j*11)%19-9)*0.125;}
for(let ii=0;ii<n;ii+=16)for(let kk=0;kk<n;kk+=16)for(let jj=0;jj<n;jj+=16)
 for(let i=ii;i<n&&i<ii+16;i++)for(let k=kk;k<n&&k<kk+16;k++){let av=a[i*n+k];for(let j=jj;j<n&&j<jj+16;j++)c[i*n+j]+=av*b[k*n+j];}
let h=0;for(const v of c)h=(h*131+v*64+40000)%1000000007;
process.stdout.write("matmul_f64="+h+"\n");
