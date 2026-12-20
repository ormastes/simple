use std::{env,process};
fn main() {
    let args:Vec<String>=env::args().collect();
    if args.len()!=2 {process::exit(2);}
    let Ok(n)=args[1].parse::<usize>() else {process::exit(2);};
    if n>10_000_000 || n.to_string()!=args[1] {process::exit(2);}
    let mut flags=vec![1u8;n+1];
    flags[0]=0;
    if n>=1 {flags[1]=0;}
    let mut p=2;
    while p*p<=n {
        if flags[p]==1 {
            let mut m=p*p;
            while m<=n {flags[m]=0;m+=p;}
        }
        p+=1;
    }
    let(mut count,mut last,mut digest)=(0u64,0usize,0u64);
    for (i,&flag) in flags.iter().enumerate() {
        digest=(digest*131+u64::from(flag))%1_000_000_007;
        if flag==1 {count+=1;last=i;}
    }
    println!("sieve_u8={count},{last},{digest}");
}
