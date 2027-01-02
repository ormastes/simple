/* Win32 bounded-child capsule selfcheck.
 *
 * Covers the `#elif defined(_WIN32)` branch of src/runtime/runtime_process_owned.c,
 * added 2026-09-13. Before that branch existed, EVERY bounded spawn on Windows
 * fell through to the ENOTSUP stub and returned rc=-1, which is what broke the
 * ctx_tools / ctx_batch_scale / token_stats specs and check-mcp-native-smoke.
 *
 * The sibling runtime_process_owned_selfcheck.c is POSIX-only (pthread.h,
 * unistd.h, signal semantics) and is skipped on Windows, so this is the
 * Windows-side twin rather than a duplicate.
 *
 * Build and run (this file is compiled with the SplArray ABI wrappers removed,
 * so no Simple runtime needs to be linked):
 *
 *   clang -DRT_PROCESS_OWNED_CORE_ONLY -I src/runtime -I src/runtime/include \
 *       -o build/rt_process_owned_win32_selfcheck.exe \
 *       src/runtime/test/rt_process_owned_win32_selfcheck.c \
 *       src/runtime/runtime_process_owned.c
 *   ./build/rt_process_owned_win32_selfcheck.exe
 *
 * Verdict is the last line of stdout: "PASS: 0 failure(s)" (exit 0) or
 * "FAIL: <n> failure(s)" (exit 1). On a non-Windows host the whole body
 * compiles away and the program reports that it checked nothing, so a green
 * exit there is never mistaken for Windows evidence.
 */

#if defined(_WIN32)

#include <windows.h>

#include "runtime.h"

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int failures = 0;
static int checks = 0;

static void check(const char* name, int cond, const char* detail) {
    checks++;
    if (cond) {
        printf("  ok   %s\n", name);
    } else {
        printf("  FAIL %s (%s)\n", name, detail);
        failures++;
    }
}

/* --- concurrency: the handle-list bound, not a bare bInheritHandles ------- */
#define CONC_N 6
static int conc_ok[CONC_N];
static DWORD conc_ms[CONC_N];

static DWORD WINAPI conc_worker(LPVOID arg) {
    int i = (int)(intptr_t)arg;
    char out[8192];
    char err[8192];
    RtOwnedProcessReceipt r;
    const char* argv[] = {"cmd.exe", "/c", "echo conc", NULL};
    DWORD t0 = GetTickCount();
    (void)rt_process_run_owned_bounded("cmd.exe", argv, 20000, sizeof(out) - 1,
                                       out, sizeof(out), err, sizeof(err), &r);
    conc_ms[i] = GetTickCount() - t0;
    conc_ok[i] = (r.runtime_error == 0 && r.exit_code == 0 && r.timed_out == 0 &&
                  strstr(out, "conc") != NULL) ? 1 : 0;
    return 0;
}

static int zero_child_mode(int argc, char** argv) {
    if (argc==2 && strcmp(argv[1],"--zero-sleep-child")==0) {
        Sleep(600);
        return 0;
    }
    if (argc==3 && strcmp(argv[1],"--zero-pipe-child")==0) {
        if (strcmp(argv[2],"idle")==0) Sleep(5000);
        else {
            char bytes[4096]; memset(bytes,'w',sizeof(bytes));
            ULONGLONG until=GetTickCount64()+5000;
            while (GetTickCount64()<until) {
                DWORD wrote=0;
                if (!WriteFile(GetStdHandle(STD_OUTPUT_HANDLE),bytes,sizeof(bytes),&wrote,NULL)) break;
            }
        }
        return 0;
    }
    if (argc==3 && strcmp(argv[1],"--zero-pipe-parent")==0) {
        char self[MAX_PATH], command[2*MAX_PATH];
        if (!GetModuleFileNameA(NULL,self,sizeof(self))) return 81;
        snprintf(command,sizeof(command),"\"%s\" --zero-pipe-child %s",self,argv[2]);
        STARTUPINFOA startup; PROCESS_INFORMATION child;
        memset(&startup,0,sizeof(startup)); memset(&child,0,sizeof(child));
        startup.cb=sizeof(startup); startup.dwFlags=STARTF_USESTDHANDLES;
        startup.hStdInput=GetStdHandle(STD_INPUT_HANDLE);
        startup.hStdOutput=GetStdHandle(STD_OUTPUT_HANDLE);
        startup.hStdError=GetStdHandle(STD_ERROR_HANDLE);
        if (!CreateProcessA(self,command,NULL,NULL,TRUE,CREATE_NO_WINDOW,NULL,NULL,&startup,&child)) return 82;
        CloseHandle(child.hThread); CloseHandle(child.hProcess);
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-direct-child")==0) {
        char* buf=(char*)VirtualAlloc(NULL,4*1024*1024,MEM_COMMIT|MEM_RESERVE,PAGE_READWRITE);
        if (buf) {
            memset(buf,0x5a,4*1024*1024);
            volatile unsigned char sink=buf[4*1024*1024-1];
            (void)sink;
            VirtualFree(buf,0,MEM_RELEASE);
        }
        volatile uint64_t acc=0;
        ULONGLONG until=GetTickCount64()+30;
        while (GetTickCount64()<until) {
            for (int k=0;k<10000;k++) acc+=(uint64_t)k;
        }
        printf("direct-ok acc=%llu\n",(unsigned long long)(acc&0xffULL));
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-tree-leaf")==0) {
        char* buf=(char*)VirtualAlloc(NULL,8*1024*1024,MEM_COMMIT|MEM_RESERVE,PAGE_READWRITE);
        if (!buf) return 71;
        memset(buf,0x3c,8*1024*1024);
        volatile unsigned char sink=buf[8*1024*1024-1];
        (void)sink;
        Sleep(40);
        VirtualFree(buf,0,MEM_RELEASE);
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-seq-leaf")==0) {
        Sleep(20);
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-sequential-children")==0) {
        char self[MAX_PATH], command[2*MAX_PATH];
        if (!GetModuleFileNameA(NULL,self,sizeof(self))) return 81;
        snprintf(command,sizeof(command),"\"%s\" --v2-seq-leaf",self);
        for (int i=0; i<5; i++) {
            STARTUPINFOA startup; PROCESS_INFORMATION child;
            memset(&startup,0,sizeof(startup)); memset(&child,0,sizeof(child));
            startup.cb=sizeof(startup);
            if (!CreateProcessA(self,command,NULL,NULL,FALSE,DETACHED_PROCESS,NULL,NULL,&startup,&child)) return 82;
            WaitForSingleObject(child.hProcess,10000);
            DWORD ec=1; GetExitCodeProcess(child.hProcess,&ec);
            CloseHandle(child.hThread); CloseHandle(child.hProcess);
            if (ec!=0) return (int)ec;
        }
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-descendant-tree")==0) {
        char self[MAX_PATH], command[2*MAX_PATH];
        if (!GetModuleFileNameA(NULL,self,sizeof(self))) return 81;
        snprintf(command,sizeof(command),"\"%s\" --v2-tree-leaf",self);
        STARTUPINFOA startup; PROCESS_INFORMATION child;
        memset(&startup,0,sizeof(startup)); memset(&child,0,sizeof(child));
        startup.cb=sizeof(startup);
        if (!CreateProcessA(self,command,NULL,NULL,FALSE,CREATE_NO_WINDOW,NULL,NULL,&startup,&child)) return 82;
        WaitForSingleObject(child.hProcess,10000);
        DWORD ec=1; GetExitCodeProcess(child.hProcess,&ec);
        CloseHandle(child.hThread); CloseHandle(child.hProcess);
        printf("tree-done ec=%lu\n",(unsigned long)ec);
        return (int)ec;
    }
    if (argc==2 && strcmp(argv[1],"--v2-mem-hog")==0) {
        size_t chunk=4*1024*1024;
        for (int i=0;i<32;i++) {
            char* p=(char*)VirtualAlloc(NULL,chunk,MEM_COMMIT|MEM_RESERVE,PAGE_READWRITE);
            if (!p) {
                fprintf(stderr,"alloc_failed step=%d\n",i);
                return 42;
            }
            memset(p,0x7f,chunk);
            volatile unsigned char sink=p[chunk-1];
            (void)sink;
        }
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-fork-bomb")==0) {
        char self[MAX_PATH], command[2*MAX_PATH];
        if (!GetModuleFileNameA(NULL,self,sizeof(self))) return 81;
        snprintf(command,sizeof(command),"\"%s\" --zero-sleep-child",self);
        STARTUPINFOA startup; PROCESS_INFORMATION child;
        memset(&startup,0,sizeof(startup)); memset(&child,0,sizeof(child));
        startup.cb=sizeof(startup);
        if (!CreateProcessA(self,command,NULL,NULL,FALSE,CREATE_NO_WINDOW,NULL,NULL,&startup,&child)) {
            DWORD gle=GetLastError();
            fprintf(stderr,"spawn_blocked gle=%lu\n",(unsigned long)gle);
            return 43;
        }
        WaitForSingleObject(child.hProcess,2000);
        CloseHandle(child.hThread); CloseHandle(child.hProcess);
        return 0;
    }
    if (argc==2 && strcmp(argv[1],"--v2-cpu-burn")==0) {
        volatile uint64_t spin=0;
        ULONGLONG until=GetTickCount64()+12000;
        while (GetTickCount64()<until) {
            for (int k=0;k<50000;k++) spin+=(uint64_t)k;
        }
        printf("cpu-burn-finished %llu\n",(unsigned long long)spin);
        return 0;
    }
    if (argc==3 && strcmp(argv[1],"--v2-marker-sleep")==0) {
        HANDLE h=CreateFileA(argv[2],GENERIC_WRITE,0,NULL,CREATE_ALWAYS,FILE_ATTRIBUTE_NORMAL,NULL);
        if (h!=INVALID_HANDLE_VALUE) {
            DWORD written=0; WriteFile(h,"alive",5,&written,NULL);
            FlushFileBuffers(h);
            Sleep(15000);
            CloseHandle(h);
        } else {
            Sleep(15000);
        }
        return 0;
    }
    if (argc==3 && strcmp(argv[1],"--v2-sleep-descendant")==0) {
        char self[MAX_PATH], command[4*MAX_PATH];
        if (!GetModuleFileNameA(NULL,self,sizeof(self))) return 81;
        snprintf(command,sizeof(command),"\"%s\" --v2-marker-sleep \"%s\"",self,argv[2]);
        STARTUPINFOA startup; PROCESS_INFORMATION child;
        memset(&startup,0,sizeof(startup)); memset(&child,0,sizeof(child));
        startup.cb=sizeof(startup);
        if (!CreateProcessA(self,command,NULL,NULL,FALSE,CREATE_NO_WINDOW,NULL,NULL,&startup,&child)) return 82;
        WaitForSingleObject(child.hProcess,15000);
        CloseHandle(child.hThread); CloseHandle(child.hProcess);
        return 0;
    }
    return -1;
}

static void zero_deadline_checks(void) {
    char self[MAX_PATH], out[4096], err[4096];
    RtOwnedProcessReceipt receipt;
    check("locate test executable",GetModuleFileNameA(NULL,self,sizeof(self))>0,"module path unavailable");
    const char* sleeper[]={self,"--zero-sleep-child",NULL};
    DWORD started=GetTickCount();
    bool ok=rt_process_run_owned_bounded(self,sleeper,0,sizeof(out)-1,
        out,sizeof(out),err,sizeof(err),&receipt);
    DWORD elapsed=GetTickCount()-started;
    check("zero work budget completes naturally",ok && receipt.reaped && receipt.exit_code==0 &&
        !receipt.timed_out && !receipt.kill_sent,"zero expired or failed");
    check("zero survives positive deadline boundary",elapsed>=500 && elapsed<3000,"unexpected lifetime");
    (void)rt_process_run_owned_bounded(self,sleeper,100,sizeof(out)-1,
        out,sizeof(out),err,sizeof(err),&receipt);
    check("positive deadline still expires",receipt.timed_out && receipt.kill_sent && receipt.reaped,
        "positive work limit missing");
    const char* modes[]={"idle","active"};
    for(int index=0;index<2;index++) {
        const char* parent[]={self,"--zero-pipe-parent",modes[index],NULL};
        started=GetTickCount();
        ok=rt_process_run_owned_bounded(self,parent,0,sizeof(out)-1,
            out,sizeof(out),err,sizeof(err),&receipt);
        elapsed=GetTickCount()-started;
        printf("  info zero inherited %s elapsed_ms=%lu\n",modes[index],(unsigned long)elapsed);
        check(modes[index],ok && receipt.exit_code==0 && receipt.reaped && !receipt.timed_out &&
            receipt.kill_sent && receipt.stdout_truncated && elapsed<3000,
            "inherited pipe cleanup lost its bound");
    }
    (void)rt_process_run_owned_bounded(self,sleeper,-1,sizeof(out)-1,
        out,sizeof(out),err,sizeof(err),&receipt);
    check("negative deadline rejected",receipt.runtime_error==EINVAL,"negative accepted");
}

int main(int argc, char** argv) {
    int child_result=zero_child_mode(argc,argv);
    if(child_result>=0) return child_result;
    if(argc==2 && strcmp(argv[1],"--zero-deadline-only")==0) {
        zero_deadline_checks();
        printf("%s: %d failure(s), %d zero-deadline checks\n",failures ? "FAIL" : "PASS",failures,checks);
        return failures ? 1 : 0;
    }
    char out[65536];
    char err[65536];
    RtOwnedProcessReceipt r;
    RtOwnedProcessObservationV1 obs;

    /* 1. a child that exits 0 runs, is reaped, and its stdout is captured. */
    {
        const char* argv[] = {"cmd.exe", "/c", "echo hi", NULL};
        bool ok = rt_process_run_owned_bounded("cmd.exe", argv, 10000, sizeof(out) - 1,
                                               out, sizeof(out), err, sizeof(err), &r);
        check("spawn succeeds", ok && r.runtime_error == 0, "runtime_error set");
        check("exit_code 0", r.exit_code == 0, "nonzero exit");
        check("stdout captured", strstr(out, "hi") != NULL, "empty stdout");
        check("reaped", r.reaped == 1, "not reaped");
    }

    /* 2. a non-zero exit code survives, rather than collapsing to -1. */
    {
        const char* argv[] = {"cmd.exe", "/c", "exit 3", NULL};
        (void)rt_process_run_owned_bounded("cmd.exe", argv, 10000, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);
        check("exit_code 3", r.exit_code == 3, "exit code lost");
    }

    /* 3. stderr is a separate stream, not folded into stdout. */
    {
        const char* argv[] = {"cmd.exe", "/c", "echo oops 1>&2", NULL};
        (void)rt_process_run_owned_bounded("cmd.exe", argv, 10000, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);
        check("stderr captured", strstr(err, "oops") != NULL, "empty stderr");
        check("stdout stays empty", strstr(out, "oops") == NULL, "streams merged");
    }

    /* 4. the deadline is real: a ~30s child bounded to 700ms must die. */
    {
        const char* argv[] = {"cmd.exe", "/c", "ping -n 30 127.0.0.1 > NUL", NULL};
        DWORD t0 = GetTickCount();
        (void)rt_process_run_owned_bounded("cmd.exe", argv, 700, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);
        DWORD dt = GetTickCount() - t0;
        printf("  info deadline elapsed_ms=%lu\n", (unsigned long)dt);
        check("timed_out recorded", r.timed_out == 1, "deadline not enforced");
        check("kill recorded", r.kill_sent == 1, "no kill recorded");
        check("returned promptly", dt < 5000, "rode past the deadline");
    }

    /* 5. the output cap truncates and reports seen separately from kept. */
    {
        const char* argv[] = {
            "cmd.exe", "/c",
            "for /L %i in (1,1,2000) do @echo aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", NULL};
        /* The destination is deliberately larger than the policy cap. This
         * exposes direct-ABI implementations that use storage capacity as the
         * retained-output limit. */
        char capped[4097];
        (void)rt_process_run_owned_bounded("cmd.exe", argv, 30000, 1000,
                                           capped, sizeof(capped), err, sizeof(err), &r);
        check("truncation flagged", r.stdout_truncated == 1, "no truncation recorded");
        check("policy cap respected", r.stdout_bytes_kept == 1000,
              "max_output_bytes ignored");
        check("seen exceeds kept", r.stdout_bytes_seen > r.stdout_bytes_kept,
              "seen not counted past the cap");
    }

    /* 6. the observed variant fills real job accounting, not zeros. */
    {
        const char* argv[] = {"cmd.exe", "/c", "echo obs", NULL};
        (void)rt_process_run_owned_observed_bounded("cmd.exe", argv, 10000, sizeof(out) - 1,
                                                    out, sizeof(out), err, sizeof(err),
                                                    &r, &obs);
        check("observation ok", obs.runtime_error == 0, "observation errored");
        check("evidence flags set", obs.evidence_flags != 0, "no evidence recorded");
        check("pid accounting", obs.pids_peak >= 1, "no pids counted");
    }

    /* 7. Zero is unlimited useful work; only negative timeout is invalid. */
    {
        const char* argv[] = {"cmd.exe", "/c", "echo x", NULL};
        bool ok = rt_process_run_owned_bounded("cmd.exe", argv, 0, sizeof(out) - 1,
                                               out, sizeof(out), err, sizeof(err), &r);
        check("zero timeout accepted", ok && r.exit_code==0 && !r.timed_out,
              "zero workload limit was rejected");
        ok = rt_process_run_owned_bounded("cmd.exe", argv, -1, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);
        check("EINVAL on negative timeout", !ok && r.runtime_error == EINVAL,
              "negative workload limit accepted");
    }

    /* 8. a missing program fails loudly rather than reporting a silent success. */
    {
        const char* argv[] = {"./no_such_program_xyz", NULL};
        bool ok = rt_process_run_owned_bounded("./no_such_program_xyz", argv, 5000,
                                               sizeof(out) - 1, out, sizeof(out),
                                               err, sizeof(err), &r);
        check("missing program reported", !ok && r.runtime_error != 0, "silent success");
    }

    /* 9. argv quoting is the CommandLineToArgvW inverse: spaces do not split. */
    {
        const char* argv[] = {"cmd.exe", "/c", "echo", "a b c", NULL};
        (void)rt_process_run_owned_bounded("cmd.exe", argv, 10000, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);
        check("spaced argument intact", strstr(out, "a b c") != NULL, "argv split on space");
    }

    /* 10. concurrent spawns do not starve each other of EOF. A bare
     *     bInheritHandles=TRUE leaks every child's pipe write end into every
     *     other child, and the symptom is that all of them ride their deadline. */
    {
        HANDLE th[CONC_N];
        int bad = 0;
        DWORD worst = 0;
        for (int i = 0; i < CONC_N; i++) {
            th[i] = CreateThread(NULL, 0, conc_worker, (LPVOID)(intptr_t)i, 0, NULL);
        }
        WaitForMultipleObjects(CONC_N, th, TRUE, INFINITE);
        for (int i = 0; i < CONC_N; i++) {
            if (!conc_ok[i]) bad++;
            if (conc_ms[i] > worst) worst = conc_ms[i];
            CloseHandle(th[i]);
        }
        printf("  info concurrent worst_ms=%lu\n", (unsigned long)worst);
        check("all concurrent spawns succeeded", bad == 0, "a concurrent spawn failed");
        check("no EOF starvation", worst < 5000, "concurrent spawns rode their deadline");
    }

    /* 11. TODO 332 V2 Job Object fixtures: direct child, descendant tree,
     *     memory limit, active process limit, CPU limit, wall timeout, and
     *     external cancel + descendant reaping. */
    {
        char self[MAX_PATH];
        char tmpdir[MAX_PATH];
        check("v2 self path", GetModuleFileNameA(NULL, self, sizeof(self)) > 0, "GetModuleFileNameA failed");
        DWORD tlen = GetTempPathA(sizeof(tmpdir), tmpdir);
        check("v2 temp path", tlen > 0 && tlen < sizeof(tmpdir), "GetTempPathA failed");

        /* 11a. Direct child with Job Object containment + accounting. */
        {
            const char* argv[] = {self, "--v2-direct-child", NULL};
            RtOwnedProcessLimitsV2 lim;
            memset(&lim, 0, sizeof(lim));
            lim.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            lim.max_job_memory_bytes = 256LL * 1024LL * 1024LL;
            RtOwnedProcessObservationV2 obs2;
            bool ok = rt_process_run_owned_contained_bounded_v2(
                self, argv, 10000, sizeof(out) - 1, &lim,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            check("v2 direct child ok", ok && r.runtime_error == 0 && r.exit_code == 0, "direct child failed");
            check("v2 direct applied limits mask",
                  (obs2.applied_limits_mask & (RT_PROCESS_APPLIED_LIMIT_KILL_ON_CLOSE | RT_PROCESS_APPLIED_LIMIT_JOB_MEMORY)) ==
                  (RT_PROCESS_APPLIED_LIMIT_KILL_ON_CLOSE | RT_PROCESS_APPLIED_LIMIT_JOB_MEMORY),
                  "applied_limits_mask missing job limit bits");
            check("v2 direct tree charge > 0", obs2.peak_tree_charge_bytes > 0 && obs2.peak_direct_child_rss_bytes > 0,
                  "zero PeakJobMemoryUsed or PeakProcessMemoryUsed");
            check("v2 direct cpu recorded", (obs2.user_cpu_ms + obs2.system_cpu_ms) > 0,
                  "zero CPU accounting on busy direct child");
            check("v2 direct no limit violations", obs2.limit_violations == 0, "unexpected violation on healthy direct child");
        }

        /* 11b. Descendant tree: parent spawns 8MB leaf; Job Object captures tree PIDs & charge. */
        {
            const char* argv[] = {self, "--v2-descendant-tree", NULL};
            RtOwnedProcessLimitsV2 lim;
            memset(&lim, 0, sizeof(lim));
            lim.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            RtOwnedProcessObservationV2 obs2;
            bool ok = rt_process_run_owned_contained_bounded_v2(
                self, argv, 10000, sizeof(out) - 1, &lim,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            check("v2 descendant tree ok", ok && r.exit_code == 0, "descendant tree failed");
            check("v2 descendant pids >= 2", obs2.pids_peak >= 2 && obs2.total_processes >= 2,
                  "descendant process missing from Job Object accounting");
            check("v2 descendant tree charge >= 8MB",
                  obs2.peak_tree_charge_bytes >= 8LL * 1024LL * 1024LL,
                  "descendant VirtualAlloc missing from PeakJobMemoryUsed");
        }

        /* 11c. Memory limit: 16MB Job/Process cap against 128MB allocator triggers Job violation. */
        {
            const char* argv[] = {self, "--v2-mem-hog", NULL};
            RtOwnedProcessLimitsV2 lim;
            memset(&lim, 0, sizeof(lim));
            lim.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            lim.max_process_memory_bytes = 16LL * 1024LL * 1024LL;
            lim.max_job_memory_bytes = 16LL * 1024LL * 1024LL;
            RtOwnedProcessObservationV2 obs2;
            bool ok = rt_process_run_owned_contained_bounded_v2(
                self, argv, 10000, sizeof(out) - 1, &lim,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            printf("  info v2 mem-hog ok=%d exit=%lld viol=0x%llx peak_proc=%lld peak_job=%lld\n",
                   ok ? 1 : 0, (long long)r.exit_code,
                   (unsigned long long)obs2.limit_violations,
                   (long long)obs2.peak_direct_child_rss_bytes,
                   (long long)obs2.peak_tree_charge_bytes);
            check("v2 memory limit enforced",
                  ok && r.exit_code != 0 &&
                  (obs2.limit_violations & (RT_PROCESS_LIMIT_VIOLATION_PROCESS_MEMORY | RT_PROCESS_LIMIT_VIOLATION_JOB_MEMORY)) != 0,
                  "memory limit violation not recorded");
        }

        /* 11d. Active process limit: max_active_processes=1 blocks grandchild spawn & posts IOCP. */
        {
            const char* argv[] = {self, "--v2-fork-bomb", NULL};
            RtOwnedProcessLimitsV2 lim;
            memset(&lim, 0, sizeof(lim));
            lim.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            lim.max_active_processes = 1;
            RtOwnedProcessObservationV2 obs2;
            bool ok = rt_process_run_owned_contained_bounded_v2(
                self, argv, 10000, sizeof(out) - 1, &lim,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            printf("  info v2 fork-bomb ok=%d exit=%lld viol=0x%llx total_procs=%lld\n",
                   ok ? 1 : 0, (long long)r.exit_code,
                   (unsigned long long)obs2.limit_violations,
                   (long long)obs2.total_processes);
            check("v2 active process limit enforced",
                  ok && r.exit_code != 0 &&
                  (obs2.limit_violations & RT_PROCESS_LIMIT_VIOLATION_ACTIVE_PROCESS) != 0,
                  "active process limit violation not recorded");
        }

        /* 11e. CPU time limit: max_cpu_ms=50 terminates 12s busy spin before 15s wall timeout. */
        {
            const char* argv[] = {self, "--v2-cpu-burn", NULL};
            RtOwnedProcessLimitsV2 lim;
            memset(&lim, 0, sizeof(lim));
            lim.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            lim.max_cpu_ms = 50;
            RtOwnedProcessObservationV2 obs2;
            DWORD t0 = GetTickCount();
            bool ok = rt_process_run_owned_contained_bounded_v2(
                self, argv, 15000, sizeof(out) - 1, &lim,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            DWORD dt = GetTickCount() - t0;
            printf("  info v2 cpu-burn dt=%lums exit=%lld viol=0x%llx user_ms=%lld sys_ms=%lld\n",
                   (unsigned long)dt, (long long)r.exit_code,
                   (unsigned long long)obs2.limit_violations,
                   (long long)obs2.user_cpu_ms, (long long)obs2.system_cpu_ms);
            check("v2 cpu limit enforced promptly",
                  ok && dt < 9000 && !r.timed_out && r.exit_code != 0 &&
                  (obs2.limit_violations & RT_PROCESS_LIMIT_VIOLATION_CPU_TIME) != 0,
                  "CPU job limit violation not enforced/recorded");
        }

        /* 11f. Wall timeout + external cancel kill descendant tree cleanly. */
        {
            char marker1[MAX_PATH];
            char marker2[MAX_PATH];
            snprintf(marker1, sizeof(marker1), "%s\\win32_job_wall_%lu.lock", tmpdir, (unsigned long)GetCurrentProcessId());
            snprintf(marker2, sizeof(marker2), "%s\\win32_job_cancel_%lu.lock", tmpdir, (unsigned long)GetCurrentProcessId());
            DeleteFileA(marker1);
            DeleteFileA(marker2);

            const char* argv1[] = {self, "--v2-sleep-descendant", marker1, NULL};
            RtOwnedProcessLimitsV2 lim1;
            memset(&lim1, 0, sizeof(lim1));
            lim1.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            RtOwnedProcessObservationV2 obs_wall;
            bool ok1 = rt_process_run_owned_contained_bounded_v2(
                self, argv1, 350, sizeof(out) - 1, &lim1,
                out, sizeof(out), err, sizeof(err), &r, &obs_wall);
            check("v2 wall timeout kills tree",
                  ok1 && r.timed_out && r.kill_sent &&
                  (obs_wall.limit_violations & RT_PROCESS_LIMIT_VIOLATION_WALL_TIMEOUT) != 0,
                  "wall timeout violation missing");
            /* Verify grandchild released lock because Job Object killed the tree. */
            Sleep(50);
            BOOL del1 = DeleteFileA(marker1);
            check("v2 wall timeout killed descendant", del1 || GetLastError() == ERROR_FILE_NOT_FOUND,
                  "descendant held marker lock after wall timeout");

            const char* argv2[] = {self, "--v2-sleep-descendant", marker2, NULL};
            RtOwnedProcessLimitsV2 lim2;
            memset(&lim2, 0, sizeof(lim2));
            lim2.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            lim2.cancel_after_ms = 350;
            RtOwnedProcessObservationV2 obs_cancel;
            DWORD t0 = GetTickCount();
            bool ok2 = rt_process_run_owned_contained_bounded_v2(
                self, argv2, 10000, sizeof(out) - 1, &lim2,
                out, sizeof(out), err, sizeof(err), &r, &obs_cancel);
            DWORD dt2 = GetTickCount() - t0;
            printf("  info v2 cancel dt=%lums timed_out=%d term=%d kill=%d viol=0x%llx\n",
                   (unsigned long)dt2, r.timed_out, r.term_sent, r.kill_sent,
                   (unsigned long long)obs_cancel.limit_violations);
            check("v2 external cancel kills tree",
                  ok2 && dt2 < 3000 && !r.timed_out && r.term_sent && r.kill_sent &&
                  (obs_cancel.limit_violations & RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL) != 0,
                  "external cancel violation missing");
            Sleep(50);
            BOOL del2 = DeleteFileA(marker2);
            check("v2 external cancel killed descendant", del2 || GetLastError() == ERROR_FILE_NOT_FOUND,
                  "descendant held marker lock after external cancel");
        }

        /* 11g. Async V2 start + cancel_v2 + observation_v1 + collect_v2. */
        {
            const char* argv[] = {self, "--v2-direct-child", NULL};
            RtOwnedProcessTokenV2 tok;
            RtOwnedProcessStartReceiptV2 srec;
            memset(&tok, 0, sizeof(tok)); memset(&srec, 0, sizeof(srec));
            bool started = rt_process_owned_start_v2(self, argv, 10000, 200, 4096, &tok, &srec);
            check("async v2 start ok", started && srec.accepted, "async v2 failed to start");
            RtOwnedProcessResultV2 res2;
            memset(&res2, 0, sizeof(res2));
            for (int w = 0; w < 50; w++) {
                RtOwnedProcessPollReceiptV2 poll2;
                memset(&poll2, 0, sizeof(poll2));
                rt_process_owned_poll_v2(tok, 100, out, sizeof(out), err, sizeof(err), &poll2);
                if (poll2.terminal) break;
            }
            RtOwnedProcessObservationV1 obs_async;
            memset(&obs_async, 0, sizeof(obs_async));
            bool obs_ok = rt_process_owned_observation_v1(tok, &obs_async);
            bool col_ok = rt_process_owned_collect_v2(tok, &res2);
            check("async v2 observation_v1 job accounting",
                  obs_ok && col_ok && obs_async.runtime_error == 0 &&
                  (obs_async.evidence_flags & RT_PROCESS_EVIDENCE_TREE_CHARGE) != 0 &&
                  obs_async.peak_tree_charge_bytes > 0,
                  "async v2 observation_v1 missing PeakJobMemoryUsed");
        }

        /* 11h. P1-1 & P1-2: pending limits consumption and stale TLS cleanup on validation errors. */
        {
            const char* sleeper[] = {self, "--zero-sleep-child", NULL};
            RtOwnedProcessObservationV2 obs2;

            /* rt_process_run_owned_contained_bounded_v2 consumes pending limits when limits == NULL. */
            int64_t set_rc = rt_process_owned_v2_set_pending_limits(0, 0, 0, 0, 150);
            check("v2 set_pending_limits ok", set_rc == 0, "set_pending_limits failed");
            bool ok_p = rt_process_run_owned_contained_bounded_v2(
                self, sleeper, 10000, sizeof(out) - 1, NULL,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            check("v2 contained NULL limits consumes pending cancel",
                  ok_p && !r.timed_out && r.kill_sent &&
                  (obs2.limit_violations & RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL) != 0,
                  "pending limits ignored by contained_bounded_v2");

            /* Subsequent call with NULL limits must NOT see consumed pending limits. */
            bool ok_clean = rt_process_run_owned_contained_bounded_v2(
                self, sleeper, 10000, sizeof(out) - 1, NULL,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            check("v2 pending limits consumed once",
                  ok_clean && r.exit_code == 0 && !r.kill_sent && obs2.limit_violations == 0,
                  "pending limits leaked past first run");

            /* Early validation failure in observed_bounded must still consume pending limits. */
            (void)rt_process_owned_v2_set_pending_limits(0, 0, 0, 0, 100);
            bool bad_run = rt_process_run_owned_observed_bounded(
                NULL, sleeper, 10000, sizeof(out) - 1,
                out, sizeof(out), err, sizeof(err), &r, &obs);
            check("observed invalid cmd returns EINVAL",
                  !bad_run && r.runtime_error == EINVAL && obs.runtime_error == EINVAL,
                  "expected EINVAL on NULL cmd");
            bool after_bad = rt_process_run_owned_observed_bounded(
                self, sleeper, 10000, sizeof(out) - 1,
                out, sizeof(out), err, sizeof(err), &r, &obs);
            check("pending limits cleared across validation failure",
                  after_bad && r.exit_code == 0 && !r.kill_sent,
                  "pending limits leaked past EINVAL");

            /* Negative set_pending_limits clears previously armed pending limits. */
            (void)rt_process_owned_v2_set_pending_limits(0, 0, 0, 0, 100);
            int64_t bad_set = rt_process_owned_v2_set_pending_limits(-1, 0, 0, 0, 0);
            check("negative pending limits rejected", bad_set == -EINVAL, "expected -EINVAL");
            bool after_neg = rt_process_run_owned_observed_bounded(
                self, sleeper, 10000, sizeof(out) - 1,
                out, sizeof(out), err, sizeof(err), &r, &obs);
            check("negative set_pending_limits cleared armed limits",
                  after_neg && r.exit_code == 0 && !r.kill_sent,
                  "armed pending limits leaked past negative set");
        }

        /* 11i. Concurrent pids_peak vs cumulative total_processes for sequential children. */
        {
            const char* argv[] = {self, "--v2-sequential-children", NULL};
            RtOwnedProcessLimitsV2 lim;
            memset(&lim, 0, sizeof(lim));
            lim.version = RT_OWNED_PROCESS_LIMITS_VERSION;
            lim.max_active_processes = 3;
            RtOwnedProcessObservationV2 obs2;
            bool ok = rt_process_run_owned_contained_bounded_v2(
                self, argv, 15000, sizeof(out) - 1, &lim,
                out, sizeof(out), err, sizeof(err), &r, &obs2);
            printf("  info v2 sequential ok=%d exit=%lld viol=0x%llx total_procs=%lld pids_peak=%lld\n",
                   ok ? 1 : 0, (long long)r.exit_code,
                   (unsigned long long)obs2.limit_violations,
                   (long long)obs2.total_processes,
                   (long long)obs2.pids_peak);
            check("v2 sequential children ok",
                  ok && r.exit_code == 0 && obs2.limit_violations == 0,
                  "sequential children failed or hit active-process limit");
            check("v2 sequential total_processes >= 6",
                  obs2.total_processes >= 6,
                  "cumulative total_processes missing sequential children");
            check("v2 sequential pids_peak tracks concurrency",
                  obs2.pids_peak >= 2 && obs2.pids_peak <= 3 &&
                  obs2.pids_peak < obs2.total_processes,
                  "pids_peak tracked cumulative spawns instead of peak concurrency");
        }
    }

    if (checks == 0) {
        printf("ERROR: nothing was checked\n");
        return 2;
    }
    printf("%s: %d failure(s) over %d check(s)\n",
           failures ? "FAIL" : "PASS", failures, checks);
    return failures ? 1 : 0;
}

#else

#include <stdio.h>

int main(void) {
    /* Not a pass: this selfcheck makes claims only about the Win32 branch. */
    printf("SKIP: rt_process_owned_win32_selfcheck requires a Windows host\n");
    return 0;
}

#endif
