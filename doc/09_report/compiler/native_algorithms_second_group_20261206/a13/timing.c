#include <stdint.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#pragma STDC FP_CONTRACT OFF
extern void *simple_input(int64_t,bool) __asm__("app.compiler_perf.matched_dot_f64.matched_dot_f64_input");
extern double simple_dot(void*,void*) __asm__("app.compiler_perf.matched_dot_f64.matched_dot_f64");
extern int64_t simple_task(int64_t) __asm__("app.compiler_perf.matched_dot_f64.matched_dot_f64_scaled");
extern int64_t rt_array_len(void*);
extern double rt_typed_f64_at(void*,int64_t);
extern void *rt_array_new_with_cap_f64(int64_t);
extern int8_t rt_typed_f64_push(void*,double);
extern void rt_array_free(void*);
extern double c_dot(const double*,const double*,size_t);
extern double rust_dot(const double*,const double*,size_t);
extern int64_t c_task(size_t);
extern int64_t rust_task(size_t);
static uint64_t now_ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
static int eq_bits(double a,double b){uint64_t x,y;memcpy(&x,&a,8);memcpy(&y,&b,8);return x==y;}
static void* packed(const double*c,size_t n){void*a=rt_array_new_with_cap_f64((int64_t)n);if(!a)exit(3);for(size_t i=0;i<n;i++)if(!rt_typed_f64_push(a,c[i]))exit(4);return a;}
static int validate(void*rt,const double*c,size_t n){if(!rt||rt_array_len(rt)!=(int64_t)n)return 0;for(size_t i=0;i<n;i++)if(!eq_bits(rt_typed_f64_at(rt,i),c[i]))return 0;return 1;}
static int strict_control(const double*a,const double*b,size_t n){
 void*sa=packed(a,n),*sb=packed(b,n);
 double s=simple_dot(sa,sb),c=c_dot(a,b,n),r=rust_dot(a,b,n);
 int ok=eq_bits(s,0.0)&&eq_bits(c,0.0)&&eq_bits(r,0.0);
 rt_array_free(sa);rt_array_free(sb);return ok;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int n=atoi(argv[1]),rounds=atoi(argv[2]),phase=atoi(argv[3]);
 double *a=malloc((n?n:1)*sizeof(*a)),*b=malloc((n?n:1)*sizeof(*b));
 if(!a||!b)return 3;
 int64_t oracle=0;
 for(int i=0;i<n;i++){int64_t x=i%31-15,y=i*7%29-14;a[i]=(double)x/8;b[i]=(double)y/16;oracle+=x*y;}
 double expected=(double)oracle/128.0;
 void*sa=simple_input(n,false),*sb=simple_input(n,true);
 if(!validate(sa,a,n)||!validate(sb,b,n)){fprintf(stderr,"Simple input mismatch n=%d\n",n);return 5;}
 double strict_a[]={1e16,1.0,-1e16},strict_b[]={1.0,1.0,1.0};
 double eps=ldexp(1.0,-27),contract_a[]={-1.0,1.0+eps},contract_b[]={1.0,1.0-eps};
 if(!strict_control(strict_a,strict_b,3)||!strict_control(contract_a,contract_b,2)){fprintf(stderr,"strict FP control failed\n");return 6;}
 double one[]={1.0};void*single=packed(one,1),*empty=packed(one,0);
 if(!eq_bits(simple_dot(single,empty),0.0)||!eq_bits(simple_dot(empty,empty),0.0))return 7;
 rt_array_free(single);rt_array_free(empty);
 for(int i=-1;i<rounds;i++)for(int j=0;j<3;j++){
 int l=(i+1+j)%3;double value=0;int64_t scaled=0;
 uint64_t start=now_ns();
 if(phase==0){if(l==0)value=simple_dot(sa,sb);else if(l==1)value=c_dot(a,b,n);else value=rust_dot(a,b,n);}
 else {if(l==0)scaled=simple_task(n);else if(l==1)scaled=c_task(n);else scaled=rust_task(n);}
 uint64_t dt=now_ns()-start;
 if((phase==0&&!eq_bits(value,expected))||(phase==1&&scaled!=oracle)){fprintf(stderr,"result mismatch n=%d phase=%d lane=%d value=%g scale=%ld expected=%g/%ld\n",n,phase,l,value,scaled,expected,oracle);return 8;}
 if(i>=0)printf("%d\t%d\t%d\t%d\t%" PRIu64 "\n",n,phase,i,l,dt);
 }
 if(!validate(sa,a,n)||!validate(sb,b,n))return 9;
 rt_array_free(sa);rt_array_free(sb);free(a);free(b);return 0;
}
