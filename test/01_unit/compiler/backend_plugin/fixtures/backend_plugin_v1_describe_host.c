#ifdef _WIN32
#define _CRT_SECURE_NO_WARNINGS
#endif
#include "runtime.h"
#include "simple_backend_plugin_v1.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint8_t *data; int64_t len; } TestBytes;
int64_t rt_array_len_safe(int64_t v){return ((TestBytes *)(uintptr_t)v)->len;}
int64_t rt_array_data_ptr(SplArray *v){return (int64_t)(uintptr_t)((TestBytes *)v)->data;}
int64_t rt_bytes_from_raw(int64_t p,int64_t n){TestBytes*b=calloc(1,sizeof(*b));b->len=n;b->data=malloc(n?n:1);if(n)memcpy(b->data,(void*)(uintptr_t)p,n);return(int64_t)(uintptr_t)b;}
/* argv: provider path, expected status, then (status 0) expected id/version/build/digest/roles/caps/targets_wire. */
int main(int argc,char**argv){
 if(argc<3)return 2;
 uint32_t expected=(uint32_t)atoi(argv[2]);
 TestBytes path={(uint8_t*)argv[1],(int64_t)strlen(argv[1])};
 TestBytes*out=(TestBytes*)(uintptr_t)spl_backend_plugin_describe_v1((int64_t)(uintptr_t)&path);
 if(!out||out->len<32)return 3;
 uint32_t magic=0,status=1,kind=0;uint64_t pn=0,dn=0;
 memcpy(&magic,out->data,4);memcpy(&status,out->data+8,4);memcpy(&kind,out->data+12,4);memcpy(&pn,out->data+16,8);memcpy(&dn,out->data+24,8);
 if(magic!=SIMPLE_BACKEND_BRIDGE_MAGIC_V1||status!=expected||(int64_t)(32+pn+dn)!=out->len)return 4;
 if(expected!=0){if(kind!=0||pn!=0)return 5;puts("PASS describe rejected");return 0;}
 if(argc!=10||kind!=SIMPLE_BACKEND_RESULT_DESCRIPTOR_V1||dn!=0)return 5;
 const uint8_t*p=out->data+32,*end=p+pn;
 for(int i=0;i<4;++i){uint32_t n=0;if(end-p<4)return 6;memcpy(&n,p,4);p+=4;
  if((uint64_t)(end-p)<n||n!=strlen(argv[3+i])||memcmp(p,argv[3+i],n))return 7;p+=n;}
 uint64_t roles=0,caps=0;uint32_t tn=0;
 if(end-p<20)return 8;
 memcpy(&roles,p,8);memcpy(&caps,p+8,8);memcpy(&tn,p+16,4);p+=20;
 if(roles!=strtoull(argv[7],NULL,10)||caps!=strtoull(argv[8],NULL,10))return 9;
 if((uint64_t)(end-p)!=tn||tn!=strlen(argv[9])||memcmp(p,argv[9],tn))return 10;
 free(out->data);free(out);
 puts("PASS describe real descriptor");return 0;
}
