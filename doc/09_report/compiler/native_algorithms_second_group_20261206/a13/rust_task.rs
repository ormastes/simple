#[no_mangle]
pub unsafe extern "C" fn rust_dot(left:*const f64,right:*const f64,n:usize)->f64 {
 let left=std::slice::from_raw_parts(left,n);
 let right=std::slice::from_raw_parts(right,n);
 let mut total=0.0f64;
 for i in 0..n{total=total+left[i]*right[i];}
 total
}
#[no_mangle]
pub extern "C" fn rust_task(n:usize)->i64{
 let left:Vec<f64>=(0..n).map(|i|((i%31)as i64-15)as f64/8.0).collect();
 let right:Vec<f64>=(0..n).map(|i|((i*7%29)as i64-14)as f64/16.0).collect();
 let total=unsafe{rust_dot(left.as_ptr(),right.as_ptr(),n)};
 (total*128.0) as i64
}
