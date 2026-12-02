fn main(){
 let args:Vec<String>=std::env::args().collect();
 if args.len()!=2{std::process::exit(2);}
 let n=match args[1].parse::<usize>(){Ok(v) if v<=512 && v.to_string()==args[1]=>v,_=>std::process::exit(2)};
 let mut a=vec![0.0f64;n*n];let mut b=vec![0.0f64;n*n];let mut c=vec![0.0f64;n*n];
 for i in 0..n {for j in 0..n {a[i*n+j]=(((i*5+j*3)%17) as f64-8.0)*0.125;b[i*n+j]=(((i*7+j*11)%19) as f64-9.0)*0.125;}}
 for ii in (0..n).step_by(16){for kk in (0..n).step_by(16){for jj in (0..n).step_by(16){
 for i in ii..n.min(ii+16){for k in kk..n.min(kk+16){let av=a[i*n+k];for j in jj..n.min(jj+16){c[i*n+j]+=av*b[k*n+j];}}}}}}
 let mut h=0i64;for v in c{h=(h*131+(v*64.0) as i64+40000)%1000000007;}
 println!("matmul_f64={}",h);
}
