#[no_mangle]
pub extern "C" fn rust_task(n:usize)->i64{
    let mut h=0i64;
    for i in 0..n{
        let mut record:Vec<u32>=Vec::new();
        if record.try_reserve_exact(16).is_err(){std::process::abort();}
        for j in 0..16{record.push(((i*17+j*29)%65521) as u32);}
        std::hint::black_box(&record);
        for &v in &record{h=(h*131+v as i64)%1000000007;}
        drop(record);
    }
    h
}