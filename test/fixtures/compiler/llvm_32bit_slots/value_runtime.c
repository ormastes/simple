/* Runtime for value_cases.spl: what the compiled code calls for arrays, enums,
 * optionals and closures, and no more. Every value is a 64-bit word; a handle
 * is an address, with tag 1 for enums. The argument widths
 * are those of src/runtime, so a call with other argument widths reads other
 * registers on a 32-bit target, as it would with the real runtime. */
#include "slot_harness.c"

#if defined(__arm__) || (defined(__riscv) && __riscv_xlen == 32)
static size_t strlen(const char *s){ size_t n = 0; while (s[n]) n++; return n; }
#endif

typedef int64_t i64; typedef uint64_t u64; typedef uint8_t u8;
#define P(v) ((i64*)(uintptr_t)((v)&~7ll))
#define W(p) ((i64)(uintptr_t)(p))
static i64 *mk(i64 kind, i64 n){ i64 *p=(i64*)((uintptr_t)rt_alloc((n+4)*8)&~(uintptr_t)7); p[0]=kind; p[1]=0; p[2]=n; return p; }
void rt_panic(const char *m, i64 n){ (void)n; put("SLOT FAIL panic "); put(m); put("\n"); finish(0); for(;;); }
i64 __simple_intrinsic_bounds_check(i64 i, i64 n){ if(i<0||i>=n) rt_panic("bounds",0); return i; }
i64 *rt_array_new(i64 n){ i64 *p=mk(1,1); p[3]=W(mk(0,n<8?16:n*2)); return p; }
/* Kind 6 holds raw bytes. A general array holds bytes as tagged integers. */
i64 *rt_byte_array_new(i64 n){ i64 *p=rt_array_new(n); p[0]=6; return p; }
i64 rt_array_len(i64 *a){ return P(W(a))[1]; }
i64 rt_array_get(i64 *a, i64 i){ return P(P(W(a))[3])[3+i]; }
void rt_array_set(i64 *a, i64 i, i64 v){ P(P(W(a))[3])[3+i]=v; }
u8 rt_array_push(i64 *a, i64 v){ i64 n=P(W(a))[1]++; rt_array_set(a,n,v); return 1; }
u8 rt_typed_bytes_u8_push(i64 *a, i64 v){ return rt_array_push(a, P(W(a))[0]==6 ? (u8)v : (i64)(u8)v<<3); }
i64 rt_bytes_u8_at(i64 *a, i64 i){ i64 v=rt_array_get(a,i); return (u8)(P(W(a))[0]==6 ? v : v>>3); }
i64 rt_closure_new(i64 f, i64 n){ i64 *p=mk(2,n+1); p[1]=f; return W(p); }
i64 rt_closure_func_ptr(i64 c){ return P(c)[1]; }
i64 rt_closure_set_capture(i64 c, i64 i, i64 v){ P(c)[3+i]=v; return 1; }
i64 rt_closure_get_capture(i64 c, i64 i){ return P(c)[3+i]; }
i64 rt_enum_new(int id, int d, i64 v)
{ i64 *p=mk(3,2); p[1]=id; p[3]=d; p[4]=v; return W(p)|1; }
static i64 *en(i64 v){ return ((v&7)==1 && P(v)[0]==3) ? P(v) : 0; }
i64 rt_enum_discriminant(i64 v){ i64 *p=en(v); return p?p[3]:-1; }
u8 rt_enum_check_variant(i64 v, i64 id, i64 d){ i64 *p=en(v); return p && p[1]==id && p[3]==d; }
i64 rt_enum_payload(i64 v){ i64 *p=en(v); return p?p[4]:3; }
_Bool rt_is_some(i64 v){ i64 *p; if(v==3) return 0; p=en(v); return !(p && p[1]==1 && p[3]==1); }
i64 rt_unwrap_or_self(i64 v){ i64 *p=en(v); return p&&p[1]==1?p[4]:v; }
i64 rt_tuple_new(i64 n){ return W(mk(4,n+1)); }
u8 rt_tuple_set(i64 t, i64 i, i64 v){ P(t)[3+i]=v; return 1; }
i64 rt_tuple_get(i64 t, i64 i){ return P(t)[3+i]; }
i64 rt_value_int_wide(i64 v){ i64 *p; if(((v<<3)>>3)==v) return v<<3; p=mk(5,1); p[3]=v; return W(p)|1; }
i64 rt_value_as_int_wide(i64 v){ if((v&7)==1) return P(v)[3]; return v==3?0:v>>3; }
/* Text is only the message of a match that fell through: its handle is the C string. */
i64 rt_string_data(i64 s){ return s; }
i64 rt_string_len(i64 s){ return (i64)strlen((const char*)(uintptr_t)s); }
i64 rt_string_new_literal(const char *s, i64 n){ (void)n; return W(s); }

#if defined(__arm__) || __riscv_xlen == 32
/* a > b for finite values, from the bits. */
static int gt(u64 a, u64 b){ i64 x=(i64)a, y=(i64)b; if(x<0) x=(i64)(1ull<<63)-x; if(y<0) y=(i64)(1ull<<63)-y; return x>y; }
int __aeabi_dcmpgt(u64 a, u64 b){ return gt(a,b); }
#if __riscv_xlen == 32
int __gtdf2(u64 a, u64 b){ return gt(a,b)?1:-1; }
#endif
#endif
