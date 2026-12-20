use std::{env,process};
fn main(){
    let a:Vec<String>=env::args().collect();
    if a.len()!=4{process::exit(2);}
    let (Ok(n),Ok(q),Ok(mode))=(a[1].parse::<usize>(),a[2].parse::<usize>(),a[3].parse::<usize>()) else{process::exit(2);};
    if n>1_000_000||q>1_000_000||mode>1||(mode==0&&(n as u64)*(q as u64)>100_000_000)||n.to_string()!=a[1]||q.to_string()!=a[2]||mode.to_string()!=a[3]{process::exit(2);}
    let keys:Vec<i32>=(0..n).map(|i|(2*i)as i32).collect();
    let(mut hits,mut digest,mut slot)=(0u64,0u64,0usize);
    for i in 0..q{
        let target=(2*slot+i%2)as i32;
        let (mut lo,mut hi)=(0,n);
        if mode==1{while lo<hi{let mid=lo+(hi-lo)/2;if keys[mid]<target{lo=mid+1;}else{hi=mid;}}}
        else{while lo<n&&keys[lo]!=target{lo+=1;}}
        let hit=lo<n&&keys[lo]==target;
        if hit{hits+=1;}
        digest=(digest*131+if hit{(lo+1)as u64}else{0})%1_000_000_007;
        if n>0{slot=(slot+48271)%n;}
    }
    println!("search_i32={hits},{digest}");
}
