#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
static int parse(const char*s,uint64_t max,uint64_t*out){
    if(!*s||(*s=='0'&&s[1]))return 0;
    uint64_t n=0;
    for(;*s;++s){if(*s<'0'||*s>'9')return 0;n=n*10+(unsigned)(*s-'0');if(n>max)return 0;}
    *out=n;return 1;
}
int main(int argc,char**argv){
    uint64_t n,q,mode;
    if(argc!=4||!parse(argv[1],1000000,&n)||!parse(argv[2],1000000,&q)||!parse(argv[3],1,&mode)||(mode==0&&n*q>100000000))return 2;
    int32_t *keys=malloc(n*sizeof(*keys));
    if(n&&!keys)return 1;
    for(uint64_t i=0;i<n;++i)keys[i]=(int32_t)(2*i);
    uint64_t hits=0,digest=0,slot=0;
    for(uint64_t i=0;i<q;++i){
        int32_t target=(int32_t)(2*slot+i%2);
        uint64_t lo=0,hi=n;
        if(mode){while(lo<hi){uint64_t mid=lo+(hi-lo)/2;if(keys[mid]<target)lo=mid+1;else hi=mid;}}
        else {while(lo<n&&keys[lo]!=target)++lo;}
        uint64_t hit=lo<n&&keys[lo]==target;
        hits+=hit;
        digest=(digest*131+(hit?lo+1:0))%1000000007;
        if(n)slot=(slot+48271)%n;
    }
    free(keys);
    #ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) return 1;
    #endif
    printf("search_i32=%" PRIu64 ",%" PRIu64 "\n",hits,digest);
    return 0;
}
