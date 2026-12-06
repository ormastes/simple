#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdbool.h>
#include <time.h>
typedef struct{int64_t digest,supported;} AllocResult;
extern AllocResult *simple_task(int64_t,bool) __asm__("app.compiler_perf.matched_alloc_u32_owned.matched_alloc_u32_owned");
extern int64_t rt_heap_array_capacity_bytes(void),rt_transient_array_scope_state_v1(void);
extern bool rt_is_interpreter_runtime(void);
extern void rt_free(void *);
extern int64_t c_task(int64_t),rust_task(size_t);
static uint64_t now_ns(void){struct timespec t;if(clock_gettime(CLOCK_MONOTONIC_RAW,&t))abort();return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int64_t n=strtoll(argv[1],NULL,10),expect=strtoll(argv[2],NULL,10);
    int rounds=atoi(argv[3]);
    if(rt_is_interpreter_runtime()||rt_transient_array_scope_state_v1()!=0)return 77;
    int64_t before=rt_heap_array_capacity_bytes();
    AllocResult *w=simple_task(n,true);
    if(!w||w->supported!=1||w->digest!=expect){fprintf(stderr,"witness failed n=%ld supported=%ld digest=%ld expected=%ld\n",n,w?w->supported:-1,w?w->digest:-1,expect);return 77;}
    rt_free(w);
    if(rt_heap_array_capacity_bytes()!=before)return 3;
    printf("witness\t%"PRId64"\t%"PRId64"\t%"PRId64"\n",n,before,rt_heap_array_capacity_bytes());
    for(int r=-1;r<rounds;r++)for(int k=0;k<3;k++){
        int lang=(r+1+k)%3;
        int64_t digest=0;AllocResult*owned=NULL;
        int64_t cap_before=rt_heap_array_capacity_bytes();
        uint64_t t=now_ns();
        if(lang==0)owned=simple_task(n,false);
        else if(lang==1)digest=c_task(n);
        else digest=rust_task(n);
        uint64_t dt=now_ns()-t;
        if(lang==0){
            if(!owned||owned->supported!=1)return 4;
            digest=owned->digest;rt_free(owned);
            if(rt_heap_array_capacity_bytes()!=cap_before)return 5;
        }
        if(digest!=expect)return 6+lang;
        if(r>=0)printf("sample\t%"PRId64"\t%d\t%d\t%"PRIu64"\t%"PRId64"\n",n,r,lang,dt,digest);
    }
    return 0;
}