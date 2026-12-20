const args=process.argv.slice(2);
function parse(data){
 if(data.length>16777216)return null;
 let p=0;const ws=()=>{while(p<data.length&&(data[p]===32||data[p]===9||data[p]===10||data[p]===13))p++;};
 function token(t){const saved=p;ws();if(t.length>data.length-p){p=saved;return false;}for(let i=0;i<t.length;i++)if(data[p+i]!==t.charCodeAt(i)){p=saved;return false;}p+=t.length;return true;}
 function number(){ws();const start=p;let v=0;while(p<data.length&&data[p]>=48&&data[p]<=57){if(p>start&&data[start]===48)return null;v=v*10+data[p]-48;if(v>2147483647)return null;p++;}return p>start?v:null;}
 if(!token('['))return null;const rows=[0];if(token(']')){ws();return p===data.length?rows:null;}
 while(true){
  if(rows[0]>=100000||!token('{')||!token('"id"')||!token(':'))return null;
  const id=number();if(id===null||!token(',')||!token('"name"')||!token(':')||!token('"'))return null;
  const head=rows.length;rows.push(id,0,0,0);let n=0;
  while(p<data.length&&data[p]!==34){const b=data[p];if(!((b>=97&&b<=122)||(b>=48&&b<=57)||b===95)||n>=1024)return null;rows.push(b);p++;n++;}
  if(p>=data.length)return null;p++;
  if(!token(',')||!token('"val"')||!token(':'))return null;const v=number();if(v===null||!token(',')||!token('"ok"')||!token(':'))return null;
  let flag;if(token('true'))flag=1;else if(token('false'))flag=0;else return null;
  if(!token('}'))return null;rows[head+1]=v;rows[head+2]=flag;rows[head+3]=n;rows[0]++;
  if(token(']')){ws();return p===data.length?rows:null;}if(!token(','))return null;
 }
}
let data;if(args.length===1){const n=Number(args[0]);if(!Number.isInteger(n)||n<0||n>100000||String(n)!==args[0])process.exit(2);const chunks=['['];for(let i=0;i<n;i++){if(i)chunks.push(',');chunks.push(`{"id":${i},"name":"item_${i}","val":${(i*37+13)%1000},"ok":${i%2===0}}`);}chunks.push(']');data=Buffer.from(chunks.join(''),'utf8');}else if(args.length===2&&args[0]==='--json'){data=Buffer.from(args[1],'utf8');}else process.exit(2);
const rows=parse(data);if(rows===null)process.exit(2);if(args.length===2){process.stdout.write("json_values="+rows.join(",")+"\n");}else{let d=0;for(const v of rows)d=(d*131+v+1)%1000000007;process.stdout.write(`json_records=${rows[0]},${rows.length},${d}\n`);}
