/* Linux live contract check for the exact pinned Process Observation V4 host.
 * This is host evidence only; Simple admission still requires the self-hosted
 * compiler/runtime lane. */
#if !defined(__linux__)
#include <stdio.h>
int main(void) {
    fputs("process-observation-v4: requires Linux (not a PASS)\n", stderr);
    return 77;
}
#else
#define _GNU_SOURCE
#define RT_PROCESS_OBSERVATION_V4_TESTING 1
#include "../runtime.h"

#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

SplArray* rt_array_new(int64_t capacity) {
    SplArray* a = (SplArray*)calloc(1, sizeof(*a)); assert(a);
    a->cap = capacity > 0 ? capacity : 1;
    a->items = (SplValue*)calloc((size_t)a->cap, sizeof(*a->items)); assert(a->items);
    return a;
}
int64_t rt_array_len(SplArray* a) { return a ? a->len : -1; }
int64_t rt_array_get(SplArray* a, int64_t i) {
    return a && i >= 0 && i < a->len ? a->items[i].as_int : 0;
}
int8_t rt_array_push(SplArray* a, int64_t value) {
    if (!a || a->len >= a->cap) return 0;
    a->items[a->len++].as_int = value; return 1;
}
int8_t rt_array_set(SplArray* a, int64_t index, int64_t value) {
    if (!a || index < 0 || index >= a->len) return 0;
    a->items[index].as_int=value; return 1;
}
int64_t rt_value_int(int64_t value) { return value; }
int64_t rt_value_as_int(int64_t value) { return value; }
void* rt_alloc(int64_t size) { return size > 0 ? calloc(1, (size_t)size) : NULL; }
void rt_free(void* value) { free(value); }
int64_t rt_string_len(int64_t value) { (void)value; return -1; }
const uint8_t* rt_string_data(int64_t value) { (void)value; return NULL; }
int64_t rt_string_new(const uint8_t* bytes, uint64_t length) {
    (void)bytes; (void)length; return 1;
}
void rt_array_free(SplArray* a) { if (a) { free(a->items); free(a); } }
int64_t rt_free_deep(int64_t value) { (void)value; return 1; }
int64_t rt_array_bytes_validate(int64_t value) {
    SplArray* a = (SplArray*)(uintptr_t)value;
    if (!a) return -1;
    for (int64_t i=0;i<a->len;i++) if (rt_array_get(a,i)<0 || rt_array_get(a,i)>255) return -1;
    return a->len;
}
int64_t rt_array_bytes_copy_checked(int64_t value, uint8_t* out, int64_t cap) {
    int64_t n=rt_array_bytes_validate(value); if (n<0 || n>cap) return -1;
    SplArray* a=(SplArray*)(uintptr_t)value;
    for (int64_t i=0;i<n;i++) out[i]=(uint8_t)rt_array_get(a,i);
    return n;
}
static const char* test_exec_path = "/proc/self/exe";
static int test_exec_acquisitions;
int64_t rt_process_acquire_pinned_executable(int64_t handle) {
    test_exec_acquisitions++;
    if (handle != 77) { errno = ESTALE; return -1; }
    int fd=open(test_exec_path, O_RDONLY|O_CLOEXEC);
    return fd;
}
int rt_process_close_pinned_executable_owned_value(int64_t handle) { (void)handle; return 0; }

static uint8_t test_exec_digest[32];
SplArray* rt_process_pinned_executable_sha256_value(int64_t handle) {
    if (handle != 77) return rt_array_new(0);
    SplArray* a=rt_array_new(32);
    for (int i=0;i<32;i++) assert(rt_array_push(a, test_exec_digest[i]));
    return a;
}

/* Local-origin gate of the group stream owners (toggled for reservation tests). */
static int test_unix_origin = 0;
int simple_local_unix_origin_v1(void) { return test_unix_origin; }
#define RT_OWNED_EXTERNAL_PIN 1 /* This harness stubs the executable pin. */
#include "../runtime_process_owned.c"

static void put_u64(SplArray* a, uint64_t value) {
    for (int i=0;i<8;i++) assert(rt_array_push(a, (int64_t)((value>>(8*i))&255)));
}
static void set_u64_at(SplArray* a, int64_t offset, uint64_t value) {
    for (int i=0;i<8;i++)
        assert(rt_array_set(a,offset+i,(int64_t)((value>>(8*i))&255)));
}
static void put_bytes(SplArray* a, const uint8_t* bytes, size_t count) {
    for (size_t i=0;i<count;i++) assert(rt_array_push(a, bytes[i]));
}
static void put_text(SplArray* a, const char* text) {
    size_t n=strlen(text); put_u64(a,n); put_bytes(a,(const uint8_t*)text,n);
}
static SplArray* request_bytes(const char* cwd, int64_t cwd_pin,
                               const uint8_t cwd_digest[32],
                               const char* child_arg, uint64_t output_limit) {
    SplArray* a=rt_array_new(1024);
    const uint8_t magic[8]={'P','O','V','4','R','E','Q',0}; put_bytes(a,magic,8);
    put_u64(a,1); put_u64(a,1); put_u64(a,2000000000ULL);
    put_u64(a,100000000ULL); put_u64(a,500000000ULL);
    put_u64(a,output_limit); put_u64(a,output_limit); put_u64(a,0);
    put_u64(a,1); put_u64(a,1); put_u64(a,1000000); put_u64(a,77);
    put_bytes(a,test_exec_digest,32); put_text(a,cwd); put_text(a,cwd);
    put_u64(a,(uint64_t)cwd_pin); put_bytes(a,cwd_digest,32);
    put_u64(a,2); put_text(a,"pov4-selfcheck"); put_text(a,child_arg);
    put_u64(a,1); put_text(a,"POV4_TEST"); put_text(a,"exact");
    return a;
}
static SplArray* tuple_item(SplArray* tuple, int index) {
    return (SplArray*)(uintptr_t)rt_array_get(tuple,index);
}
static SplArray* ticket_from(const SplArray* words) {
    SplArray* t=rt_array_new(5);
    assert(rt_array_push(t,4));
    for (int i=4;i<=7;i++) assert(rt_array_push(t,rt_array_get((SplArray*)words,i)));
    return t;
}

static void check_unavailable_policies(const char* cwd, int64_t cwd_pin,
                                         const uint8_t cwd_digest[32]) {
    SplArray* capability = rt_process_observation_v4_capabilities_value();
    /* Linux owns the leader and, when /proc is readable, ProcessGroup
     * retirement (998622c8624); never a Tree/cgroup capability. */
    int64_t bits = rt_array_get(capability, 3);
    int group = owned_linux_group_retire_available();
    assert(bits == (POV4_CAPABILITIES | (group ? POV4_CAP_PROCESS_GROUP_RETIRE : 0)));
    assert((bits & ~(int64_t)(POV4_CAPABILITIES | POV4_CAP_PROCESS_GROUP_RETIRE)) == 0);
    for (int policy = 1; policy <= 3; policy++) {
      for (int cgroup = 0; cgroup <= 1; cgroup++) {
        /* Admitted policies: LeaderOnly, and ProcessGroup when advertised.
         * runtime_process_group_retire_linux_selfcheck runs those end to end. */
        if (!cgroup && (policy == 1 || (policy == 2 && group))) continue;
        SplArray* request = request_bytes(cwd, cwd_pin, cwd_digest, "--pov4-child", 1024);
        set_u64_at(request, 80, (uint64_t)policy);
        if (cgroup) {
            set_u64_at(request, 64, 64 * 1024 * 1024);
            set_u64_at(request, 72, POV4_ENFORCEMENT_CGROUP);
        }
        int acquisitions = test_exec_acquisitions;
        SplArray* rejected = rt_process_observation_v4_start_pinned_value(77, cwd_pin, request);
        SplArray* words = tuple_item(rejected, 3);
        assert(rt_array_get(words, POV4_STATUS) == POV4_STATUS_REJECTED);
        assert(rt_array_get(words, POV4_ERRNO) == ENOTSUP);
        assert(rt_array_get(words, POV4_FAILURE_PHASE) == POV4_FAIL_ADMISSION);
        assert(rt_array_get(words, POV4_FAILURE_REASON) ==
               (cgroup ? POV4_REASON_MEMORY : POV4_REASON_PROVIDER));
        assert(rt_array_get(words, POV4_PID) == 0);
        assert(rt_array_get(words, POV4_TREE_EMPTY) == 0);
        assert(rt_array_get(words, POV4_TREE_EMPTY_NS) == -1);
        assert(rt_array_get(words, POV4_TICKET_HIGH) == 0);
        assert(rt_array_get(words, POV4_TICKET_LOW) == 0);
        assert(test_exec_acquisitions == acquisitions);
      }
    }
}

/* A successful wait can cross the deadline inside one poll. Exercise the
 * second deadline check with a real reaped child and deterministic offsets. */
static void check_exit_deadline_boundary(const char* cwd, int64_t cwd_pin,
                                         const uint8_t cwd_digest[32]) {
    for (int offset = -1; offset <= 1; ++offset) {
        SplArray* request = request_bytes(cwd, cwd_pin, cwd_digest, "--pov4-child", 1024);
        SplArray* started = rt_process_observation_v4_start_pinned_value(77, cwd_pin, request);
        SplArray* ticket = ticket_from(tuple_item(started, 3));
        SplArray* words = NULL;
        for (int turn = 0; turn < 100; ++turn) {
            words = tuple_item(rt_process_observation_v4_poll_value(ticket, 25000000), 3);
            if (rt_array_get(words, POV4_LEADER_REAPED)) break;
        }
        assert(rt_array_get(words, POV4_LEADER_REAPED) == 1);
        uint32_t index = 0;
        Pov4Slot* owner = pov4_acquire_ticket(ticket, &index);
        assert(owner);
        RtOwnedSlot* core = owned_token_acquire(owner->core, NULL);
        assert(core);
        pthread_mutex_lock(core->state_lock);
        int64_t actual = core->execution_deadline_ns;
        core->execution_deadline_ns = core->leader_waited_ns - offset;
        pthread_mutex_unlock(core->state_lock);
        assert(pov4_apply_deadlines(owner, 0));
        assert(owner->words[POV4_FAILURE_REASON] == (offset < 0 ? 0 : POV4_REASON_EXEC_DEADLINE));
        assert(owner->words[POV4_ERRNO] == (offset < 0 ? 0 : ETIMEDOUT));
        pthread_mutex_lock(core->state_lock);
        core->execution_deadline_ns = actual;
        pthread_mutex_unlock(core->state_lock);
        owned_token_release(core);
        pov4_release_busy(index);
        SplArray* frozen = NULL;
        for (int turn = 0; turn < 100; ++turn) {
            frozen = rt_process_observation_v4_collect_value(ticket, 25000000);
            words = tuple_item(frozen, 3);
            if (rt_array_get(words, POV4_PACKET_KIND) == POV4_KIND_FROZEN) break;
        }
        assert(rt_array_get(words, POV4_PACKET_KIND) == POV4_KIND_FROZEN);
        assert(rt_array_get(words, POV4_EXIT_CODE) == 0);
        assert(rt_array_get(words, POV4_TERM_ATTEMPTED) == 0);
        assert(rt_array_get(words, POV4_FAILURE_REASON) == (offset < 0 ? 0 : POV4_REASON_EXEC_DEADLINE));
        SplArray* ack = rt_process_observation_v4_ack_collect_value(ticket, tuple_item(frozen, 2));
        assert(rt_array_get(tuple_item(ack, 3), POV4_PACKET_KIND) == POV4_KIND_ACK);
    }
}

static void check_work_deadlines(const char* cwd, int64_t cwd_pin,
                                 const uint8_t cwd_digest[32]) {
    for (int unlimited=0; unlimited<=1; unlimited++) {
        SplArray* request=request_bytes(cwd,cwd_pin,cwd_digest,"--pov4-wait-child",64);
        set_u64_at(request,24,unlimited ? 0 : 250000000ULL);
        SplArray* started=rt_process_observation_v4_start_pinned_value(77,cwd_pin,request);
        SplArray* words=tuple_item(started,3);
        assert(rt_array_get(words,POV4_STATUS)==POV4_STATUS_RUNNING);
        SplArray* ticket=ticket_from(words);
        if (unlimited) {
            int64_t until=owned_now_ns()+400000000LL;
            do {
                SplArray* poll=rt_process_observation_v4_poll_value(ticket,25000000);
                words=tuple_item(poll,3);
                assert(rt_array_get(words,POV4_STATUS)==POV4_STATUS_RUNNING);
                assert(rt_array_get(words,POV4_EXECUTION_DEADLINE_NS)==0);
                assert(rt_array_get(words,POV4_KILL_DEADLINE_NS)==0);
                assert(rt_array_get(words,POV4_CLEANUP_DEADLINE_NS)==0);
                assert(rt_array_get(words,POV4_TERM_ATTEMPTED)==0);
                assert(rt_array_get(words,POV4_FAILURE_REASON)==0);
            } while (owned_now_ns()<until);
            words=tuple_item(rt_process_observation_v4_cancel_value(ticket,0),3);
            int64_t kill_at=rt_array_get(words,POV4_KILL_DEADLINE_NS);
            assert(kill_at>0 && rt_array_get(words,POV4_CLEANUP_DEADLINE_NS)==kill_at+500000000LL);
            words=tuple_item(rt_process_observation_v4_cancel_value(ticket,0),3);
            assert(rt_array_get(words,POV4_KILL_DEADLINE_NS)==kill_at);
        }
        SplArray* frozen=NULL;
        for(int turn=0;turn<100;turn++) {
            frozen=rt_process_observation_v4_collect_value(ticket,25000000);
            words=tuple_item(frozen,3);
            if(rt_array_get(words,POV4_PACKET_KIND)==POV4_KIND_FROZEN) break;
        }
        assert(rt_array_get(words,POV4_PACKET_KIND)==POV4_KIND_FROZEN);
        assert(rt_array_get(words,POV4_LEADER_REAPED)==1);
        assert(rt_array_get(words,POV4_TERM_ATTEMPTED)==1);
        assert(rt_array_get(words,POV4_KILL_ATTEMPTED)==1);
        assert(rt_array_get(words,POV4_FAILURE_REASON)==(unlimited ? 0 : POV4_REASON_EXEC_DEADLINE));
        SplArray* ack=rt_process_observation_v4_ack_collect_value(ticket,tuple_item(frozen,2));
        assert(rt_array_get(tuple_item(ack,3),POV4_PACKET_KIND)==POV4_KIND_ACK);
    }
    /* Natural completion also starts a finite drain lease without signalling. */
    SplArray* request=request_bytes(cwd,cwd_pin,cwd_digest,"--pov4-child",1024);
    set_u64_at(request,24,0);
    SplArray* started=rt_process_observation_v4_start_pinned_value(77,cwd_pin,request);
    SplArray* ticket=ticket_from(tuple_item(started,3)), *frozen=NULL, *words=NULL;
    for(int turn=0;turn<100;turn++) {
        frozen=rt_process_observation_v4_collect_value(ticket,25000000);
        words=tuple_item(frozen,3);
        if(rt_array_get(words,POV4_PACKET_KIND)==POV4_KIND_FROZEN) break;
    }
    assert(rt_array_get(words,POV4_PACKET_KIND)==POV4_KIND_FROZEN);
    assert(rt_array_get(words,POV4_EXIT_CODE)==0 && rt_array_get(words,POV4_TERM_ATTEMPTED)==0);
    assert(rt_array_get(words,POV4_CLEANUP_DEADLINE_NS)>=rt_array_get(words,POV4_LEADER_WAITED_NS));
    assert(rt_array_get(tuple_item(rt_process_observation_v4_ack_collect_value(ticket,tuple_item(frozen,2)),3),
        POV4_PACKET_KIND)==POV4_KIND_ACK);
}

static void check_reserved_post_launch_decode_recovery(
        const char* cwd, int64_t cwd_pin, const uint8_t cwd_digest[32]) {
    test_unix_origin = 1;
    test_exec_path = "/proc/self/exe";
    SplArray* wait_req = request_bytes(cwd, cwd_pin, cwd_digest, "--pov4-wait-child", 64);

    /* Case 1: malformed start receipt payload (version == -1) after native launch. */
    int64_t tok1 = rt_process_observation_v4_reserve_value();
    assert(tok1 > 0);
    assert(rt_process_observation_v4_reserved_start_pinned_value(tok1, 77, cwd_pin, wait_req) == 1);
    pov4_reservation_test_corrupt_observe = 1;
    SplArray* bad_obs = rt_process_observation_v4_reserved_observe_value(tok1, 0, 0);
    assert(bad_obs != NULL);
    SplArray* bad_words = tuple_item(bad_obs, 3);
    assert(rt_array_get(bad_words, POV4_VERSION) == -1);
    pid_t pid1 = (pid_t)rt_array_get(bad_words, POV4_PID);
    assert(pid1 > 0);
    pov4_tuple4_free(bad_obs);
    assert(rt_process_observation_v4_reserved_abandon_value(tok1) == 1);
    assert(kill(pid1, 0) == -1 && errno == ESRCH);
    assert(rt_process_observation_v4_reserved_state_value(tok1) == -ESTALE);

    /* Case 2: invalid ticket words (POV4_TICKET_HIGH == 0) after native launch. */
    int64_t tok2 = rt_process_observation_v4_reserve_value();
    assert(tok2 > 0);
    assert(rt_process_observation_v4_reserved_start_pinned_value(tok2, 77, cwd_pin, wait_req) == 1);
    pov4_reservation_test_corrupt_observe_ticket = 1;
    SplArray* bad_tkt = rt_process_observation_v4_reserved_observe_value(tok2, 0, 0);
    assert(bad_tkt != NULL);
    SplArray* bad_tkt_words = tuple_item(bad_tkt, 3);
    assert(rt_array_get(bad_tkt_words, POV4_TICKET_HIGH) == 0);
    pid_t pid2 = (pid_t)rt_array_get(bad_tkt_words, POV4_PID);
    assert(pid2 > 0);
    pov4_tuple4_free(bad_tkt);
    assert(rt_process_observation_v4_reserved_abandon_value(tok2) == 1);
    assert(kill(pid2, 0) == -1 && errno == ESRCH);
    assert(rt_process_observation_v4_reserved_state_value(tok2) == -ESTALE);

    /* Case 3: concurrent starts with mixed abandon and normal completion. */
    SplArray* fast_req = request_bytes(cwd, cwd_pin, cwd_digest, "--pov4-child", 1024);
    int64_t toks[4];
    for (int i = 0; i < 4; i++) {
        toks[i] = rt_process_observation_v4_reserve_value();
        assert(toks[i] > 0);
        assert(rt_process_observation_v4_reserved_start_pinned_value(
            toks[i], 77, cwd_pin, (i % 2 == 0) ? wait_req : fast_req) == 1);
    }
    for (int i = 0; i < 4; i++) {
        if (i % 2 == 0) {
            assert(rt_process_observation_v4_reserved_abandon_value(toks[i]) == 1);
            assert(rt_process_observation_v4_reserved_state_value(toks[i]) == -ESTALE);
        } else {
            SplArray* frozen = NULL;
            SplArray* words = NULL;
            for (int turn = 0; turn < 100; turn++) {
                frozen = rt_process_observation_v4_reserved_observe_value(toks[i], 50000000, 0);
                words = tuple_item(frozen, 3);
                if (rt_array_get(words, POV4_PACKET_KIND) == POV4_KIND_FROZEN) break;
                pov4_tuple4_free(frozen);
                frozen = NULL;
            }
            assert(frozen != NULL);
            SplArray* ack = rt_process_observation_v4_reserved_ack_value(toks[i], tuple_item(frozen, 2));
            assert(ack != NULL);
            assert(rt_array_get(tuple_item(ack, 3), POV4_PACKET_KIND) == POV4_KIND_ACK);
            pov4_tuple4_free(ack);
            pov4_tuple4_free(frozen);
            assert(rt_process_observation_v4_reserved_confirm_release_value(toks[i]) == 1);
        }
    }

    /* Case 4: unstarted reservation abandon releases cleanly. */
    int64_t tok4 = rt_process_observation_v4_reserve_value();
    assert(tok4 > 0);
    assert(rt_process_observation_v4_reserved_abandon_value(tok4) == 1);
    assert(rt_process_observation_v4_reserved_state_value(tok4) == -ESTALE);
    test_unix_origin = 0;
}

int main(int argc, char** argv) {
    if (argc==2 && strcmp(argv[1],"--pov4-wait-child")==0) {
        signal(SIGTERM,SIG_IGN);
        sleep(3);  /* Test-only leak backstop if an assertion aborts the owner. */
        return 94;
    }
    if (argc==2 && strcmp(argv[1],"--pov4-input-child")==0) {
        const char* exact=getenv("POV4_TEST");
        if (!exact || strcmp(exact,"exact")!=0) return 80;
        uint8_t output[4096]; memset(output,'O',sizeof(output));
        for(int stream=0;stream<2;stream++) {
            memset(output,stream==0?'O':'E',sizeof(output));
            for(int block=0;block<32;block++) {
                size_t used=0;
                while(used<sizeof(output)) {
                    ssize_t n=write(stream==0?STDOUT_FILENO:STDERR_FILENO,
                        output+used,sizeof(output)-used);
                    if(n<0 && errno==EINTR) continue;
                    if(n<=0) return 81;
                    used+=(size_t)n;
                }
            }
        }
        uint8_t input[4096]; size_t seen=0;
        for(;;) {
            ssize_t n=read(STDIN_FILENO,input,sizeof(input));
            if(n<0 && errno==EINTR) continue;
            if(n<0) return 82;
            if(n==0) break;
            for(ssize_t i=0;i<n;i++)
                if(input[i]!=(uint8_t)((seen+(size_t)i)&255)) return 83;
            seen+=(size_t)n;
        }
        return seen==131072 ? 0 : 84;
    }
    if (argc==2 && strcmp(argv[1],"--pov4-child")==0) {
        char cwd[4096]; const char* exact=getenv("POV4_TEST");
        if (!exact || strcmp(exact,"exact")!=0 || !getcwd(cwd,sizeof(cwd))) return 90;
        if (write(STDOUT_FILENO,cwd,strlen(cwd))!=(ssize_t)strlen(cwd)) return 91;
        if (write(STDERR_FILENO,"fair",4)!=4) return 92;
        return 0;
    }
    for (int i=0;i<32;i++) test_exec_digest[i]=(uint8_t)(i+1);
    char cwd[4096]; assert(realpath(".",cwd));
    int64_t cwd_pin=rt_process_observation_v4_pin_cwd_value(cwd,strlen(cwd));
    assert(cwd_pin>0);
    SplArray* cwd_digest_value=rt_process_observation_v4_cwd_digest_value(cwd_pin);
    uint8_t cwd_digest[32]; assert(rt_array_bytes_copy_checked(
        (int64_t)(uintptr_t)cwd_digest_value,cwd_digest,32)==32);
    check_unavailable_policies(cwd,cwd_pin,cwd_digest);
    if (argc == 2 && strcmp(argv[1], "--admission-only") == 0) {
        assert(rt_process_observation_v4_close_cwd_value(cwd_pin) == 1);
        puts("runtime_process_observation_v4_admission_selfcheck: PASS (unsupported policies rejected before executable acquisition)");
        return 0;
    }
    check_exit_deadline_boundary(cwd,cwd_pin,cwd_digest);
    check_work_deadlines(cwd,cwd_pin,cwd_digest);
    SplArray* request=request_bytes(cwd,cwd_pin,cwd_digest,"--pov4-child",1024);
    SplArray* unavailable=rt_process_observation_v4_start_value(request);
    assert(rt_array_get(tuple_item(unavailable,3),3)==POV4_STATUS_REJECTED);
    SplArray* started=rt_process_observation_v4_start_pinned_value(77,cwd_pin,request);
    SplArray* words=tuple_item(started,3);
    assert(rt_array_get(words,3)==POV4_STATUS_RUNNING);
    assert(rt_array_get(words,13)==POV4_EXEC_CONFIRMED);
    assert(rt_array_get(words,22)>=rt_array_get(words,21));
    SplArray* ticket=ticket_from(words); SplArray* frozen=NULL;
    SplArray* legacy_input_receipt=rt_process_inspection_v1_input_receipt_value(ticket);
    assert(rt_array_get(legacy_input_receipt,10)==EPROTO);
    for (int i=0;i<100;i++) {
        frozen=rt_process_observation_v4_collect_value(ticket,50000000);
        words=tuple_item(frozen,3);
        if (rt_array_get(words,1)==POV4_KIND_FROZEN) break;
    }
    assert(frozen && rt_array_get(words,1)==POV4_KIND_FROZEN);
    assert(rt_array_get(words,3)==POV4_STATUS_TERMINAL);
    assert(rt_array_get(words,47)==1 && rt_array_get(words,13)==POV4_EXEC_CONFIRMED);
    SplArray* out=tuple_item(frozen,0), *err=tuple_item(frozen,1), *digest=tuple_item(frozen,2);
    assert(out->len==(int64_t)strlen(cwd) && err->len==4 && digest->len==32);
    for (size_t i=0;i<strlen(cwd);i++) assert(rt_array_get(out,(int64_t)i)==(uint8_t)cwd[i]);
    assert(rt_array_get(err,0)=='f' && rt_array_get(err,3)=='r');
    SplArray* ack=rt_process_observation_v4_ack_collect_value(ticket,digest);
    assert(rt_array_get(tuple_item(ack,3),1)==POV4_KIND_ACK);
    SplArray* duplicate=rt_process_observation_v4_ack_collect_value(ticket,digest);
    assert(rt_array_get(tuple_item(duplicate,3),3)==POV4_STATUS_REJECTED);

    /* The input-capable path must retain the exact bytes before return and
     * drain both full output pipes while the child waits for stdin. */
    SplArray* input_request=request_bytes(cwd,cwd_pin,cwd_digest,
        "--pov4-input-child",262144);
    uint8_t expected_input[131072];
    for(int i=0;i<131072;i++) expected_input[i]=(uint8_t)(i&255);
    uint8_t expected_digest[32];
    owned_sha256(expected_input,sizeof(expected_input),expected_digest);
    SplArray* digest_value=rt_array_new(32);
    put_bytes(digest_value,expected_digest,32);
    SplArray* malformed_input=rt_array_new(1);
    assert(rt_array_push(malformed_input,256));
    SplArray* malformed_start=rt_process_inspection_v1_start_pinned_value(
        77,cwd_pin,input_request,malformed_input,digest_value);
    assert(rt_array_get(tuple_item(malformed_start,3),3)==POV4_STATUS_REJECTED);
    SplArray* input=rt_array_new(131072);
    for(int i=0;i<131072;i++) assert(rt_array_push(input,i&255));
    uint8_t mismatched_input_digest[32];
    memcpy(mismatched_input_digest,expected_digest,32);
    mismatched_input_digest[0]^=1;
    SplArray* wrong_digest_value=rt_array_new(32);
    put_bytes(wrong_digest_value,mismatched_input_digest,32);
    SplArray* wrong_start=rt_process_inspection_v1_start_pinned_value(
        77,cwd_pin,input_request,input,wrong_digest_value);
    assert(rt_array_get(tuple_item(wrong_start,3),3)==POV4_STATUS_REJECTED);
    SplArray* input_start=rt_process_inspection_v1_start_pinned_value(
        77,cwd_pin,input_request,input,digest_value);
    SplArray* input_words=tuple_item(input_start,3);
    assert(rt_array_get(input_words,3)==POV4_STATUS_RUNNING);
    assert(rt_array_set(input,0,255));
    SplArray* input_ticket=ticket_from(input_words), *input_frozen=NULL;
    SplArray* initial_input_receipt=rt_process_inspection_v1_input_receipt_value(input_ticket);
    assert(initial_input_receipt->len==75);
    assert(rt_array_get(initial_input_receipt,5)==131072);
    for(int i=0;i<32;i++)
        assert(rt_array_get(initial_input_receipt,11+i)==expected_digest[i]);
    for(int i=0;i<100;i++) {
        input_frozen=rt_process_observation_v4_collect_value(input_ticket,50000000);
        input_words=tuple_item(input_frozen,3);
        if(rt_array_get(input_words,1)==POV4_KIND_FROZEN) break;
    }
    assert(input_frozen && rt_array_get(input_words,1)==POV4_KIND_FROZEN);
    assert(rt_array_get(input_words,3)==POV4_STATUS_TERMINAL);
    assert(rt_array_get(input_words,17)==0);
    SplArray* input_out=tuple_item(input_frozen,0),
        *input_err=tuple_item(input_frozen,1);
    assert(input_out->len==131072 && input_err->len==131072);
    assert(rt_array_get(input_out,0)=='O' && rt_array_get(input_err,0)=='E');
    SplArray* input_receipt=rt_process_inspection_v1_input_receipt_value(input_ticket);
    assert(input_receipt->len==75 && rt_array_get(input_receipt,0)==1);
    for(int i=0;i<4;i++)
        assert(rt_array_get(input_receipt,1+i)==rt_array_get(input_ticket,1+i));
    assert(rt_array_get(input_receipt,5)==131072);
    assert(rt_array_get(input_receipt,6)==131072);
    assert(rt_array_get(input_receipt,7)==1 && rt_array_get(input_receipt,8)==1);
    assert(rt_array_get(input_receipt,9)==1 && rt_array_get(input_receipt,10)==0);
    for(int i=0;i<32;i++)
        assert(rt_array_get(input_receipt,11+i)==expected_digest[i]);
    for(int i=0;i<32;i++)
        assert(rt_array_get(input_receipt,43+i)==rt_array_get(initial_input_receipt,43+i));
    SplArray* input_ack=rt_process_observation_v4_ack_collect_value(
        input_ticket,tuple_item(input_frozen,2));
    assert(rt_array_get(tuple_item(input_ack,3),1)==POV4_KIND_ACK);
    SplArray* stale_input_receipt=rt_process_inspection_v1_input_receipt_value(input_ticket);
    assert(rt_array_get(stale_input_receipt,10)==ESTALE);

    /* An early-exiting child leaves a decodable terminal observation but
     * cannot claim a complete input receipt. */
    SplArray* early_request=request_bytes(cwd,cwd_pin,cwd_digest,
        "--pov4-child",1024);
    expected_input[0]=255;
    owned_sha256(expected_input,sizeof(expected_input),expected_digest);
    SplArray* early_digest_value=rt_array_new(32);
    put_bytes(early_digest_value,expected_digest,32);
    SplArray* early_start=rt_process_inspection_v1_start_pinned_value(
        77,cwd_pin,early_request,input,early_digest_value);
    SplArray* early_words=tuple_item(early_start,3);
    assert(rt_array_get(early_words,3)==POV4_STATUS_RUNNING);
    SplArray* early_ticket=ticket_from(early_words), *early_frozen=NULL;
    for(int i=0;i<100;i++) {
        early_frozen=rt_process_observation_v4_collect_value(early_ticket,50000000);
        early_words=tuple_item(early_frozen,3);
        if(rt_array_get(early_words,1)==POV4_KIND_FROZEN) break;
    }
    assert(early_frozen && rt_array_get(early_words,1)==POV4_KIND_FROZEN);
    assert(rt_array_get(early_words,3)==POV4_STATUS_TERMINAL);
    assert(rt_array_get(early_words,10)==POV4_FAIL_STREAM);
    SplArray* early_receipt=rt_process_inspection_v1_input_receipt_value(early_ticket);
    assert(rt_array_get(early_receipt,5)==131072);
    assert(rt_array_get(early_receipt,6)<131072);
    assert(rt_array_get(early_receipt,10)!=0);
    SplArray* early_ack=rt_process_observation_v4_ack_collect_value(
        early_ticket,tuple_item(early_frozen,2));
    assert(rt_array_get(tuple_item(early_ack,3),1)==POV4_KIND_ACK);

    /* A forced post-fork/pre-exec failure returns retained cleanup authority,
     * never a false pre-spawn Rejected receipt. */
    rt_process_observation_v4_test_force_exec_failure(EACCES,1);
    rt_process_observation_v4_test_force_signal_gone(1);
    rt_process_observation_v4_test_force_reconcile_eintr(2);
    SplArray* cleanup_start=rt_process_observation_v4_start_pinned_value(77,cwd_pin,request);
    SplArray* cleanup_words=tuple_item(cleanup_start,3);
    assert(rt_array_get(cleanup_words,3)==POV4_STATUS_CLEANUP_PENDING);
    assert(rt_array_get(cleanup_words,13)==POV4_EXEC_PENDING);
    assert(rt_array_get(cleanup_words,14)==0);
    assert(rt_array_get(cleanup_words,11)==POV4_REASON_PROVIDER);
    assert(rt_array_get(cleanup_words,29)==0);
    assert(rt_array_get(cleanup_words,59)>=2);
    assert((rt_array_get(cleanup_words,9)&POV4_VALID_EXEC)==0);
    SplArray* cleanup_ticket=ticket_from(cleanup_words), *cleanup_frozen=NULL;
    for(int i=0;i<100;i++){
        cleanup_frozen=rt_process_observation_v4_collect_value(cleanup_ticket,50000000);
        cleanup_words=tuple_item(cleanup_frozen,3);
        if(rt_array_get(cleanup_words,1)==POV4_KIND_CLEANUP_FROZEN) break;
    }
    assert(cleanup_frozen && rt_array_get(cleanup_words,1)==POV4_KIND_CLEANUP_FROZEN);
    assert(rt_array_get(cleanup_words,3)==POV4_STATUS_PROVIDER_FAILED);
    assert(rt_array_get(cleanup_words,47)==1);
    SplArray* cleanup_digest=tuple_item(cleanup_frozen,2);
    SplArray* cleanup_replay=rt_process_observation_v4_collect_value(
        cleanup_ticket,0);
    SplArray* replay_words=tuple_item(cleanup_replay,3);
    SplArray* replay_digest=tuple_item(cleanup_replay,2);
    assert(rt_array_get(replay_words,1)==POV4_KIND_CLEANUP_FROZEN);
    assert(replay_digest->len==cleanup_digest->len);
    for(int64_t i=0;i<cleanup_digest->len;i++)
        assert(rt_array_get(replay_digest,i)==rt_array_get(cleanup_digest,i));
    SplArray* wrong_digest=rt_array_new(32);
    for(int64_t i=0;i<cleanup_digest->len;i++)
        assert(rt_array_push(wrong_digest,
            rt_array_get(cleanup_digest,i) ^ (i==0 ? 1 : 0)));
    SplArray* refused=rt_process_observation_v4_ack_collect_value(
        cleanup_ticket,wrong_digest);
    assert(rt_array_get(tuple_item(refused,3),3)==POV4_STATUS_REJECTED);
    cleanup_replay=rt_process_observation_v4_collect_value(cleanup_ticket,0);
    assert(rt_array_get(tuple_item(cleanup_replay,3),1)==POV4_KIND_CLEANUP_FROZEN);
    SplArray* cleanup_ack=rt_process_observation_v4_ack_collect_value(
        cleanup_ticket,cleanup_digest);
    assert(rt_array_get(tuple_item(cleanup_ack,3),1)==POV4_KIND_CLEANUP_ACK);

    /* Use the existing component pin seam to supply a non-executable file.
     * fexecve must return an errno here. RLIMIT_AS=1 is not deterministic:
     * Linux can instead kill the child after exec's point of no return.
     * This is child-error classification evidence, not real pin admission. */
    test_exec_path = "/dev/null";
    set_u64_at(request,64,0);
    set_u64_at(request,72,POV4_ENFORCEMENT_NONE);
    SplArray* child_failed=rt_process_observation_v4_start_pinned_value(
        77,cwd_pin,request);
    SplArray* child_failed_words=tuple_item(child_failed,3);
    assert(rt_array_get(child_failed_words,3)==POV4_STATUS_CLEANUP_PENDING);
    assert(rt_array_get(child_failed_words,13)==POV4_EXEC_FAILED);
    assert(rt_array_get(child_failed_words,14)>0);
    assert(rt_array_get(child_failed_words,11)==POV4_REASON_EXEC);
    SplArray* child_failed_ticket=ticket_from(child_failed_words);
    SplArray* child_failed_frozen=NULL;
    for(int i=0;i<100;i++){
        child_failed_frozen=rt_process_observation_v4_collect_value(
            child_failed_ticket,50000000);
        child_failed_words=tuple_item(child_failed_frozen,3);
        if(rt_array_get(child_failed_words,1)==POV4_KIND_CLEANUP_FROZEN) break;
    }
    assert(child_failed_frozen &&
        rt_array_get(child_failed_words,1)==POV4_KIND_CLEANUP_FROZEN);
    SplArray* child_failed_digest=tuple_item(child_failed_frozen,2);
    SplArray* child_failed_ack=rt_process_observation_v4_ack_collect_value(
        child_failed_ticket,child_failed_digest);
    assert(rt_array_get(tuple_item(child_failed_ack,3),1)==POV4_KIND_CLEANUP_ACK);
    check_reserved_post_launch_decode_recovery(cwd, cwd_pin, cwd_digest);
    assert(rt_process_observation_v4_close_cwd_value(cwd_pin)==1);
    puts("runtime_process_observation_v4_selfcheck: PASS");
    return 0;
}
#endif
