#ifdef _WIN32
#define _CRT_SECURE_NO_WARNINGS
#endif
#include "simple_backend_plugin_v1.h"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif
static int releases;
static int opens;
static int closes;
#ifndef SBP_FAIL_STAGE
#define SBP_FAIL_STAGE 0
#endif
static int32_t owned(const char *s, uint32_t kind, simple_backend_compile_result_v1 *out) {
    size_t n = strlen(s); uint8_t *p = malloc(n ? n : 1); if (!p) return 12;
    memcpy(p, s, n); out->abi_version=1; out->struct_size=sizeof(*out);
    out->result_kind=kind; out->status=0; out->payload=(simple_backend_owned_buffer_v1){p,n,(uint64_t)(uintptr_t)p}; return 0;
}
static int32_t open_(const simple_backend_request_v1 *r,uint64_t *s){if(SBP_FAIL_STAGE==1)return 31;if(!r||!s||r->abi_version!=1||r->struct_size<sizeof(*r))return 20;
#ifdef SBP_REQUIRE_CONFIG
 const char *expected[]={"cranelift","x86_64-pc-windows-msvc","znver3","speed","mir-config-v1"};
 simple_backend_slice_v1 values[]={r->backend_name,r->target,r->cpu,r->optimization,r->mir_abi_digest};
 static const uint8_t features[]={2,0,0,0,5,0,0,0,'+','s','s','e','2',4,0,0,0,'-','a','v','x'};
 if(r->role!=2||r->required_capabilities!=10)return 40;
 for(unsigned i=0;i<5;++i)if(values[i].size!=strlen(expected[i])||!values[i].data||memcmp(values[i].data,expected[i],values[i].size))return 41;
 if(r->features_wire.size!=sizeof(features)||!r->features_wire.data||memcmp(r->features_wire.data,features,sizeof(features)))return 42;
#endif
 opens++;*s=0x51A7E;return 0;}
static int32_t compile_(uint64_t s,simple_backend_slice_v1 m,simple_backend_compile_result_v1 *o){if(SBP_FAIL_STAGE==2)return 32;if(s!=0x51A7E||!m.data||m.size!=4)return 21;return owned("module-ok",1,o);}
static int32_t finalize_(uint64_t s,simple_backend_compile_result_v1 *o){if(SBP_FAIL_STAGE==3)return 33;return s==0x51A7E?owned("object-ok",2,o):22;}
static int32_t diagnostics_(uint64_t s,simple_backend_owned_buffer_v1 *o){if(SBP_FAIL_STAGE==4)return 34;simple_backend_compile_result_v1 r;int32_t rc=owned("fixture-diagnostic",0,&r);if(!rc)*o=r.payload;return s==0x51A7E?rc:23;}
static int32_t release_(uint64_t s,simple_backend_owned_buffer_v1 b){if(s!=0x51A7E||!b.data||b.owner_token!=(uint64_t)(uintptr_t)b.data)return 24;free((void*)b.data);releases++;return 0;}
static int32_t close_(uint64_t s){if(s!=0x51A7E)return 25;closes++;return 0;}
static const simple_backend_vtable_v1 vt={1,sizeof(vt),open_,compile_,finalize_,diagnostics_,close_,release_};
#ifndef SBP_DESCRIPTOR_DIGEST
#define SBP_DESCRIPTOR_DIGEST "mir-config-v1"
#endif
#ifndef SBP_DESCRIPTOR_TARGETS
#define SBP_DESCRIPTOR_TARGETS "22:x86_64-pc-windows-msvc" /* = request target; host-independent */
#endif
#ifndef SBP_DESCRIPTOR_ROLES
#define SBP_DESCRIPTOR_ROLES 2
#endif
#ifndef SBP_DESCRIPTOR_CAPS
#define SBP_DESCRIPTOR_CAPS 10
#endif
static const uint8_t id[]="fixture",ver[]="1.0.0",build[]="fixture-build",digest[]=SBP_DESCRIPTOR_DIGEST,targets[]=SBP_DESCRIPTOR_TARGETS;
#ifndef SBP_DESCRIPTOR_ABI
#define SBP_DESCRIPTOR_ABI 1
#endif
#ifndef SBP_DESCRIPTOR_SIZE
#define SBP_DESCRIPTOR_SIZE sizeof(desc)
#endif
static const simple_backend_descriptor_v1 desc={SBP_DESCRIPTOR_ABI,SBP_DESCRIPTOR_SIZE,{id,sizeof(id)-1},{ver,sizeof(ver)-1},{build,sizeof(build)-1},{digest,sizeof(digest)-1},SBP_DESCRIPTOR_ROLES,SBP_DESCRIPTOR_CAPS,{targets,sizeof(targets)-1},&vt};
#ifdef _WIN32
__declspec(dllexport)
#endif
const simple_backend_descriptor_v1 *simple_backend_plugin_v1(void){return &desc;}
#ifndef _WIN32
__attribute__((destructor))
#endif
static void unloaded(void){const char*p=getenv("SBP_FIXTURE_UNLOAD_MARKER");if(p){FILE*f=fopen(p,"w");if(f){fprintf(f,"closed=%d releases=%d opens=%d closes=%d\n",closes>0,releases,opens,closes);fclose(f);}}}
#ifdef _WIN32
BOOL WINAPI DllMain(HINSTANCE instance,DWORD reason,LPVOID reserved){
    (void)instance;(void)reserved;
    if(reason==DLL_PROCESS_DETACH)unloaded();
    return TRUE;
}
#endif
