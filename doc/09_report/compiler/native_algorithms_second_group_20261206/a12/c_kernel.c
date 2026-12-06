#include <stdint.h>
#include <stdlib.h>
int64_t c_task(int64_t n){
  int64_t h=0;
  for(int64_t i=0;i<n;i++){
    uint32_t*p=malloc(16*sizeof(*p));if(!p)abort();
    for(int j=0;j<16;j++)p[j]=(uint32_t)((i*17+j*29)%65521);
    __asm__ __volatile__("" : : "r"(p) : "memory");
    for(int j=0;j<16;j++)h=(h*131+p[j])%1000000007;
    free(p);
  }
  return h;
}