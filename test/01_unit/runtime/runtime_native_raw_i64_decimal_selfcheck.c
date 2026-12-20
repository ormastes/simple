// Native hosted raw-i64 decimal ABI oracle, including release/ownership.
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <limits.h>
extern int64_t rt_raw_i64_to_string(int64_t);
extern int64_t rt_string_len(int64_t);
extern const uint8_t *rt_string_data(int64_t);
extern int64_t rt_string_free(int64_t);
static int check_i64(int64_t x) {
    char expect[32]; int n=snprintf(expect,sizeof(expect),"%" PRId64,x);
    int64_t out=rt_raw_i64_to_string(x); const uint8_t *data=rt_string_data(out);
    int ok=data && n>0 && rt_string_len(out)==n && !memcmp(data,expect,(size_t)n+1);
    if(data)rt_string_free(out);
    return ok;
}
static int controls(void) {
    int64_t edge[]={0,1,-1,9,-9,10,-10,INT64_MAX,INT64_MIN,INT64_MAX-1,INT64_MIN+1};
    for(size_t i=0;i<sizeof(edge)/sizeof(edge[0]);i++)if(!check_i64(edge[i]))return 2;
    int64_t p=1;
    for(int i=0;i<=18;i++){
       for(int delta=-1;delta<=1;delta++){int64_t x=p+delta;if(!check_i64(x)||!check_i64(-x))return 3;}
       if(i<18)p*=10;
    }
    uint64_t u=UINT64_C(0x9e3779b97f4a7c15);
    for(int i=0;i<50000;i++){
      u=u*UINT64_C(6364136223846793005)+UINT64_C(1442695040888963407);
      int64_t x;memcpy(&x,&u,sizeof x);if(!check_i64(x))return 4;
    }
    puts("50125 decimal controls PASS");
    return 0;
}
int main(void) { return controls(); }
