use std::{env,process};
fn main(){
    let a:Vec<String>=env::args().collect();
    if a.len()!=2{process::exit(2);}
    let Ok(n)=a[1].parse::<usize>()else{process::exit(2);};
    if n>524288||n.to_string()!=a[1]{process::exit(2);}
    let left:Vec<f64>=(0..n).map(|i|((i%31) as i64-15)as f64/8.0).collect();
    let right:Vec<f64>=(0..n).map(|i|((i*7%29)as i64-14)as f64/16.0).collect();
    let mut total=0.0f64;
    for i in 0..n{total=total+left[i]*right[i];}
    println!("dot_f64_x128={}",(total*128.0) as i64);
}
