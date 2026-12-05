fn main(){
 let a:Vec<String>=std::env::args().collect();
 if a.len()!=2 {std::process::exit(2);}
 let n=match a[1].parse::<usize>(){Ok(v) if v<=1000000 && v.to_string()==a[1]=>v,_=>std::process::exit(2)};
 let mut h=0i64;
 for i in 0..n {
   let mut record:Vec<u32>=Vec::new();
   if record.try_reserve_exact(16).is_err(){std::process::exit(1);}
   for j in 0..16{record.push(((i*17+j*29)%65521) as u32);}
   std::hint::black_box(&record);
   for &v in &record{h=(h*131+v as i64)%1000000007;}
   drop(record);
 }
 println!("alloc_u32_owned={}",h);
}
