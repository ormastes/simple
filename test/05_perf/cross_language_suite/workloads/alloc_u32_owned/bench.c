#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
int main(int argc,char **argv){
 if(argc!=2)return 2;
 char *end; long n=strtol(argv[1],&end,10);
 char canonical[32]; snprintf(canonical,sizeof canonical,"%ld",n);
 if(*end||strcmp(argv[1],canonical)||n<0||n>1000000)return 2;
 int64_t h=0;
 for(long i=0;i<n;i++){
   uint32_t *p=malloc(16*sizeof(*p));
   if(!p)return 1;
   for(int j=0;j<16;j++)p[j]=(uint32_t)((i*17+j*29)%65521);
#if defined(__GNUC__) || defined(__clang__)
   __asm__ __volatile__("" : : "r"(p) : "memory");
#else
#error This fixture requires an allocation escape barrier supported by Clang/GCC
#endif
   for(int j=0;j<16;j++)h=(h*131+p[j])%1000000007;
   free(p);
 }
#ifdef _WIN32
 _setmode(_fileno(stdout),_O_BINARY);
#endif
 printf("alloc_u32_owned=%lld\n",(long long)h);
 return 0;
}
