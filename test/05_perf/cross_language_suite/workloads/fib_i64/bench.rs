use std::{env,process};
fn fib(n:i64)->i64{
    if n<2{return n;}
    fib(n-1)+fib(n-2)
}
fn main(){
    let a:Vec<String>=env::args().collect();
    if a.len()!=2{process::exit(2);}
    let Ok(n)=a[1].parse::<i64>()else{process::exit(2);};
    if n<0||n>32||n.to_string()!=a[1]{process::exit(2);}
    println!("fib_i64={}",fib(n));
}
