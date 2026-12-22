#!/usr/bin/perl
# Sampled protection only. Ordinary compile acceptance remains <1,000,000,000 bytes.
# ps reports KiB on macOS and Linux. Keep one supervisor alive at 100 ms;
# do not fork a shell/awk/sleep pipeline for every sample.
use strict;
use warnings;
use POSIX qw(setsid setpgid WNOHANG);
use Time::HiRes qw(sleep alarm clock_gettime CLOCK_MONOTONIC);

# Elapsed budgets must not follow civil-clock steps; require a monotonic host clock.
sub monotonic_time { return clock_gettime(CLOCK_MONOTONIC); }
# Only startup validation may die directly, before any helper/workload exists.
sub checked_monotonic_startup_time { my $now = monotonic_time(); defined($now) && $now >= 0 or die "CLOCK_MONOTONIC unavailable before workload\n"; return $now; }
use Cwd qw(abs_path);
use File::Basename qw(dirname);
use File::Temp qw(tempdir);
use File::Path qw(make_path remove_tree);
use Config;
use Fcntl qw(O_RDONLY O_WRONLY O_CREAT O_EXCL O_NOFOLLOW F_SETFD);
use Digest::SHA;
use IPC::Open2 qw(open2);
use Errno qw(ESRCH ENOENT EINTR EEXIST);

# EPIPE must be a caught observation failure even during pre-workload admission.
my $workload_sigpipe = $SIG{PIPE} // 'DEFAULT';
$SIG{PIPE} = 'IGNORE';

# This private entrypoint exercises the same identity publication helper used
# below. Requiring both the explicit mode and exact arguments prevents this
# diagnostic path from falling through into workload dispatch.
if (@ARGV && $ARGV[0] eq '--test-identity-publication') {
    ($ENV{SIMPLE_RSS_WATCHDOG_TEST_MODE} // '') eq '1'
        or die "rss-guard: private identity test mode is disabled\n";
    shift @ARGV;
    @ARGV == 5 or die "rss-guard: invalid private identity test arguments\n";
    my ($identity_file, $identity, $barrier_dir, $label, $mode) = @ARGV;
    $mode =~ /\A(?:race|corrupt|truncated|missing)\z/
        or die "rss-guard: invalid private identity test mode\n";
    my $hook;
    if ($mode eq 'race') {
        $hook = sub { wait_for_identity_test_barrier($barrier_dir, $label) };
    }
    my $force_failure = $mode eq 'missing' ? 1 : 0;
    publish_compiler_identity_memo($identity_file, $identity, $hook, $force_failure);
    exit 0;
}

my %opt = ( 'max-phys-footprint-kib' => ($ENV{SIMPLE_BOOTSTRAP_PROCESS_TREE_PHYS_FOOTPRINT_CAP_KIB} // 0),
            'max-rss-kib' => 5859375, 'interval-ms' => 100,
            'timeout-seconds' => 0, 'term-grace-seconds' => 1, 'session-mode' => 'new',
            'rss-cap-mode' => ($ENV{SIMPLE_BOOTSTRAP_RSS_CAP_MODE} // 'enforce'),
            'budget-scope' => 'compiler', 'scope-group' => 0,
            'observation-failure-mode' => 'enforce',
            'observation-budget-strikes' => ($ENV{SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_STRIKES} // 1) );
my %explicit;
while (@ARGV && $ARGV[0] ne '--') {
    my $arg = shift @ARGV;
    $arg =~ /^--(max-phys-footprint-kib|max-rss-kib|interval-ms|timeout-seconds|term-grace-seconds|receipt|session-mode|rss-cap-mode|budget-scope|aggregate-workers|compiler-jobs|compiler-ceiling-kib|cap-source|cap-bound|scope-group|observation-failure-mode|observation-budget-strikes|independent-cgroup)=(.+)$/
        or die "rss-guard: invalid option\n";
    my ($key, $value) = ($1, $2);
    $explicit{$key}++ and die "rss-guard: duplicate $key\n";
    $opt{$key} = $value;
}
@ARGV > 1 && shift(@ARGV) eq '--' or die "rss-guard: missing command\n";
$opt{'max-phys-footprint-kib'} =~ /\A[0-9]{1,16}\z/ &&
    $opt{'max-phys-footprint-kib'} <= 1099511627776
    or die "rss-guard: invalid physical footprint cap\n";
!$opt{'max-phys-footprint-kib'} || $^O eq 'darwin'
    or die "rss-guard: physical footprint cap requires Darwin libproc\n";

$opt{'session-mode'} =~ /\A(?:new|inherit)\z/ or die "rss-guard: invalid session mode\n";
$opt{'rss-cap-mode'} =~ /\A(?:enforce|monitor)\z/ or die "rss-guard: invalid RSS cap mode\n";
$opt{'scope-group'} =~ /\A[01]\z/ or die "rss-guard: invalid scope-group\n";
$opt{'observation-failure-mode'} =~ /\A(?:enforce|diagnostic)\z/
    or die "rss-guard: invalid observation failure mode\n";
$opt{'observation-budget-strikes'} =~ /\A[1-9][0-9]*\z/ && $opt{'observation-budget-strikes'} <= 10
    or die "rss-guard: observation budget strikes must be between 1 and 10\n";
for my $key (qw(max-rss-kib interval-ms timeout-seconds term-grace-seconds)) {
    $opt{$key} =~ /^\d+$/ or die "rss-guard: invalid $key\n";
}
# Compiler policy is unchanged. An explicitly admitted parallel test tree has
# a separate aggregate budget: one parent reserve plus the ordinary compile
# target per worker. This does not raise any nested compiler guard's limit.
# Widened 2026-10-13 on positive evidence: stage2 full-CLI artifact builds
# (AOT emission, threads=4) measured peak_rss_kib=6842388 against the old
# 6835937 ceiling (watchdog receipts, stage2-compiler-tests campaigns). 8 GiB
# keeps ~1.2 GiB headroom over the measured peak. Keep in sync with
# scripts/bootstrap/lib/tree-rss-policy.shs (same constant, same rationale).
# Second widening 2026-10-13 (cycle 25 receipt: compiler_cli > 8 GiB at
# 2 threads). Keep in sync with tree-rss-policy.shs.
# Third widening 2026-10-13 (cycle-31 group-scoped cli peak 10.5 GiB at
# 73% HIR). Keep in sync with tree-rss-policy.shs.
# Fourth widening 2026-10-13 (cycle-33 1-thread cli peak 12591996 KiB).
# Keep in sync with tree-rss-policy.shs.
# Fifth widening 2026-10-16 (cycle-44 peak 16792808 KiB at 8 compiler jobs;
# cycle-46 peak 16777468 KiB at 4 jobs -- the plateau is baseline-dominated
# by the resident compiler daemon + shared LLVM, not per-job, so lowering
# jobs cannot fit the 16 GiB ceiling). 24 GiB leaves ~7 GiB headroom over
# the measured plateau. Keep in sync with tree-rss-policy.shs.
# Sixth widening 2026-10-16: serialized single-build probe (cycle 49) -- one
# full cli closure build (1500+ SCV modules) exceeded 24 GiB; widening to
# 48 GiB to measure the true single-build plateau before final evidence-based
# tightening. Keep in sync with tree-rss-policy.shs.
# Seventh widening 2026-11-15: release/1.0.0 MSVC receipt-authorized full run
# (corridor tip 189dabae8e3) killed at the 48 GiB ceiling with the tree
# plateaued at peak_rss_kib=51551038 (50.34 GiB, MIR 1832/3148) -- measured
# plateau, not a leak; 64 GiB Hyper-V balloon host under-reports free memory,
# so ~1.7 GiB headroom is real. 52 GiB admits the plateau. Evidence:
# doc/08_tracking/bug/rss_static_ceiling_52gib_request_2026-11-14.md.
# Keep in sync with tree-rss-policy.shs.
# Eighth widening 2026-11-15: 52 GiB rung brackets the measured 50.34 GiB
# plateau (recorded at MIR 1832/3148, before codegen). Codegen historically
# adds the final peak growth; the host is single-tenant (system ~11 GiB,
# balloon releases on demand), so 56 GiB is the next evidence-based rung.
# Keep in sync with tree-rss-policy.shs.
my $compiler_ceiling_kib = 58720256;
my $worker_target_kib = 976562;
my $budget_ceiling_kib = $compiler_ceiling_kib;
$opt{'budget-scope'} =~ /\A(?:compiler|aggregate-tests)\z/
    or die "rss-guard: invalid budget scope\n";
if ($opt{'budget-scope'} eq 'aggregate-tests') {
    $explicit{'max-rss-kib'} && $explicit{'aggregate-workers'}
        or die "rss-guard: aggregate tests require explicit cap and worker count\n";
    $opt{'rss-cap-mode'} eq 'enforce'
        or die "rss-guard: aggregate tests require enforced RSS cap\n";
    $opt{'aggregate-workers'} =~ /\A[0-9]{1,3}\z/
        && $opt{'aggregate-workers'} >= 1 && $opt{'aggregate-workers'} <= 128
        or die "rss-guard: aggregate workers must be between 1 and 128\n";
    $budget_ceiling_kib += $opt{'aggregate-workers'} * $worker_target_kib;
} elsif ($explicit{'aggregate-workers'}) {
    die "rss-guard: aggregate worker count requires aggregate-tests scope\n";
}
# A parallel compiler tree holds one in-flight module per worker, so its real
# peak grows with --threads. Measured on the seed->stage2 build (Windows Job
# Object, sum of member working sets / job commit): 19 jobs 2.85/3.21 GiB,
# 40 jobs 4.03-4.41/4.61-4.77 GiB, 80 jobs >5.67 GiB (killed at the old cap).
# Job commit >= working-set sum, so this is not a sampling artifact. The fixed
# ceiling therefore applies only while the owner declares no worker count.
# A declared count raises the HARD ceiling to reserve + jobs * per-job
# ceiling, never above 3/4 of host physical RAM, and not at all when host RAM
# cannot be read. These default constants are not configurable. An explicit
# --compiler-ceiling-kib is a separate enforced compiler-only admission below:
# it requires fresh real host total/available evidence and an explicit cap.
# Ordinary host-config tree_rss_* knobs still fit under the default ceiling.
my $compiler_jobs = 0;
my $jobs_reserve_kib = 3145728;
my $jobs_per_job_ceiling_kib = 1048576;
my $host_total_kib = 0;
# Where host_total_kib came from: undeclared (no worker count, never read),
# proc-meminfo, sysctl, unknown (unreadable: the ceiling does not move) or
# fixture. The receipt records it so a widened ceiling is always attributable.
my $host_total_source = 'undeclared';
my $ceiling_request_kib = 0;
my $ceiling_previous_kib = $compiler_ceiling_kib;
my $available_kib = 0;
my $available_source = 'unknown';
my $ceiling_admission = 'default';
sub ceiling_receipt {
    return "compiler_ceiling_request_kib=$ceiling_request_kib\n" .
        "compiler_ceiling_previous_kib=$ceiling_previous_kib\n" .
        "compiler_ceiling_admitted_kib=" . ($ceiling_admission eq 'refused' ? 0 : $budget_ceiling_kib) . "\n" .
        "compiler_available_kib=$available_kib\ncompiler_available_source=$available_source\n" .
        "compiler_ceiling_admission=$ceiling_admission\n";
}
# Recorded verbatim so a receipt says which policy layer chose the cap.
for my $key (qw(cap-source cap-bound)) {
    $opt{$key} //= 'unspecified';
    $opt{$key} =~ /\A[a-z][a-z-]{0,31}\z/ or die "rss-guard: invalid $key\n";
}
sub read_meminfo_total {
    my ($path) = @_;
    open(my $fh, '<', $path) or return 0;
    while (my $line = <$fh>) {
        return $1 if $line =~ /\AMemTotal:\s+([1-9][0-9]{0,17})\s+kB\s*\z/;
    }
    return 0;
}

# The elevated policy never reads a fixture path. Tests exercise this parser
# separately; the admission call below supplies only the real host file.
sub read_headroom_facts {
    my ($path) = @_;
    open(my $fh, '<', $path) or return;
    my (%values, %seen);
    while (my $line = <$fh>) {
        next unless $line =~ /\A(MemTotal|MemAvailable|MemFree):/;
        my $key = $1;
        return if $seen{$key}++;
        $line =~ /\A\Q$key\E:\s+([1-9][0-9]{0,14})\s+kB\s*\z/ or return;
        $values{$key} = $1;
    }
    close($fh) or return;
    my $source = exists($values{MemAvailable}) ? 'MemAvailable' : 'MemFree';
    return unless $values{MemTotal} && $values{$source} && $values{$source} <= $values{MemTotal};
    return if exists($values{MemFree}) && $values{MemFree} > $values{MemTotal};
    return ($values{MemTotal}, $values{$source}, "$source:");
}
# SIMPLE_PROCESS_TREE_RSS_MEMINFO_PATH substitutes host RAM and can therefore
# raise the hard ceiling. It is a TEST hook only: it needs the explicit
# SIMPLE_PROCESS_TREE_RSS_TEST_FIXTURE=1 switch, it is refused outright while
# the cap is enforced (a fake host must never size a real limit), and the
# receipt says host_total_source=fixture. A stray variable is a refusal, not
# something to ignore: silently falling back would hide a poisoned environment.
sub host_total_kib {
    my $fixture = $ENV{SIMPLE_PROCESS_TREE_RSS_MEMINFO_PATH};
    if (defined $fixture) {
        $host_total_source = 'fixture';
        ($ENV{SIMPLE_PROCESS_TREE_RSS_TEST_FIXTURE} // '') eq '1'
            or refuse_policy('SIMPLE_PROCESS_TREE_RSS_MEMINFO_PATH is a test-only host memory fixture' .
                ' and requires SIMPLE_PROCESS_TREE_RSS_TEST_FIXTURE=1');
        $opt{'rss-cap-mode'} eq 'monitor'
            or refuse_policy('a host memory fixture is refused while the RSS cap is enforced' .
                ' (use --rss-cap-mode=monitor in tests)');
        return read_meminfo_total($fixture);
    }
    my $total = read_meminfo_total('/proc/meminfo');
    if ($total) { $host_total_source = 'proc-meminfo'; return $total }
    for my $name (qw(hw.memsize hw.physmem)) {
        my $bytes = `sysctl -n $name 2>/dev/null` // '';
        if ($bytes =~ /\A([1-9][0-9]{0,18})\s*\z/) {
            $host_total_source = 'sysctl';
            return int($1 / 1024);
        }
    }
    $host_total_source = 'unknown';
    return 0;
}
# A policy refusal happens before any workload exists. Publish the reason to
# the receipt as well as stderr so a file-reading stage diagnosis can say why.
sub refuse_policy {
    my ($reason) = @_;
    $ceiling_admission = 'refused' if $explicit{'compiler-ceiling-kib'};
    if (defined $opt{receipt} && open(my $fh, '>', "$opt{receipt}.tmp.$$")) {
        print {$fh} "status=policy-refused\nexit_status=125\nmax_rss_kib=$opt{'max-rss-kib'}\n" .
            "budget_scope=$opt{'budget-scope'}\nbudget_ceiling_kib=$budget_ceiling_kib\n" .
            "compiler_jobs=$compiler_jobs\nhost_total_kib=$host_total_kib\n" .
            "host_total_source=$host_total_source\n" .
            "cap_source=$opt{'cap-source'}\ncap_bound=$opt{'cap-bound'}\nrefusal_reason=$reason\n" . ceiling_receipt();
        close($fh) && rename("$opt{receipt}.tmp.$$", $opt{receipt});
    }
    print STDERR "rss-guard: $reason\n";
    exit 125;
}
if ($explicit{'compiler-jobs'}) {
    $opt{'budget-scope'} eq 'compiler'
        or die "rss-guard: compiler job count requires compiler scope\n";
    $opt{'compiler-jobs'} =~ /\A[0-9]{1,3}\z/
        && $opt{'compiler-jobs'} >= 1 && $opt{'compiler-jobs'} <= 128
        or die "rss-guard: compiler jobs must be between 1 and 128\n";
    $compiler_jobs = $opt{'compiler-jobs'} + 0;
    $host_total_kib = host_total_kib();
    my $scaled = $jobs_reserve_kib + $compiler_jobs * $jobs_per_job_ceiling_kib;
    my $host_max = int($host_total_kib / 4) * 3;
    $scaled = $host_max if $scaled > $host_max;
    $budget_ceiling_kib = $scaled if $scaled > $budget_ceiling_kib;
}
$ceiling_previous_kib = $budget_ceiling_kib;
if ($explicit{'compiler-ceiling-kib'}) {
    $ceiling_admission = 'refused';
    $opt{'compiler-ceiling-kib'} =~ /\A[1-9][0-9]{0,14}\z/
        or refuse_policy('compiler ceiling must be canonical positive decimal (at most 15 digits)');
    $ceiling_request_kib = $opt{'compiler-ceiling-kib'};
    $opt{'budget-scope'} eq 'compiler' && $opt{'rss-cap-mode'} eq 'enforce' &&
        $explicit{'compiler-jobs'} && $compiler_jobs > 0 && $explicit{'max-rss-kib'} &&
        $opt{'max-rss-kib'} =~ /\A[1-9][0-9]{0,14}\z/
        or refuse_policy('compiler ceiling requires enforced compiler scope and explicit real jobs and cap');
    for my $name (qw(BOOTSTRAP_TREE_RSS_MEMINFO_PATH BOOTSTRAP_TREE_RSS_TEST_FIXTURE
                     SIMPLE_PROCESS_TREE_RSS_MEMINFO_PATH SIMPLE_PROCESS_TREE_RSS_TEST_FIXTURE)) {
        !exists($ENV{$name}) or refuse_policy('compiler ceiling refuses memory fixture hooks');
    }
    my @facts = read_headroom_facts('/proc/meminfo');
    @facts == 3 or refuse_policy('real host headroom is unavailable or contradictory');
    ($host_total_kib, $available_kib, $available_source) = @facts;
    $host_total_source = 'proc-meminfo';
    my $total_bound = int($host_total_kib / 4) * 3;
    my $available_bound = int($available_kib / 4) * 3;
    $ceiling_request_kib > $ceiling_previous_kib &&
        $ceiling_request_kib <= $total_bound && $ceiling_request_kib <= $available_bound &&
        $opt{'max-rss-kib'} <= $ceiling_request_kib
        or refuse_policy("compiler ceiling refused (requested=$ceiling_request_kib previous=$ceiling_previous_kib total_bound=$total_bound available_bound=$available_bound)");
    $budget_ceiling_kib = $ceiling_request_kib;
    $ceiling_admission = 'elevated';
}
$opt{'max-rss-kib'} > 0 && $opt{'max-rss-kib'} <= $budget_ceiling_kib
    or refuse_policy("cap $opt{'max-rss-kib'} KiB must be between 1 and $budget_ceiling_kib KiB" .
        " for $opt{'budget-scope'} (compiler_jobs=$compiler_jobs host_total_kib=$host_total_kib" .
        " host_total_source=$host_total_source)");
$opt{'interval-ms'} > 0 && $opt{'interval-ms'} <= 100
    or die "rss-guard: sample interval must be between 1 and 100 ms\n";
# An ENFORCED cap is also the children's shard-admission hint
# (src/app/cli/shard_mem_clamp.spl reads SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB
# and keeps 40% of it for the parent). Exporting it here, at the one place
# every enforcing owner goes through, means no wrapper can enforce a tree cap
# that its native-build children cannot see. A smaller inherited hint (an
# enclosing cap) is kept. An aggregate test tree hints the per-worker target,
# not the aggregate. A transcribed lane's explicit-env value still wins in
# its own child. Monitor mode enforces nothing and sets nothing.
if ($opt{'rss-cap-mode'} eq 'enforce') {
    my $hint = $opt{'budget-scope'} eq 'aggregate-tests'
        ? $worker_target_kib : $opt{'max-rss-kib'};
    my $inherited = $ENV{SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB} // '';
    $hint = $inherited
        if $inherited =~ /\A[1-9][0-9]{0,17}\z/ && $inherited < $hint;
    $ENV{SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB} = $hint;
}
my $leader = 0;
my %known;
my %groups;
my $identity_lost = 0;
my ($peak_phys_footprint, $peak_single_phys_footprint, $phys_footprint_samples) = (undef, undef, 0);
my ($peak, $samples, $child_status, $interrupted);
$peak = $samples = $interrupted = 0;
# Summed RSS counts a shared/copy-on-write page once per process (R9 run3:
# peak_kib=45326808 summed vs a 34.5 GB cgroup peak). Summed RSS stays the
# cheap per-sample trigger; a kill additionally needs a deduplicated charge
# (confirm_charge) at or over the cap. Sources, in order: the dedicated cgroup,
# smaps_rollup Pss, else summed RSS (fail closed).
my ($charge_source, $charge_last, $peak_charge) = ('none', 0, 0);
my ($charge_confirmations, $charge_vetoes, $charge_confirm_max_ms) = (0, 0, 0);
my $charge_error = '';
my %charge_source_allowed = (cgroup => 1, pss => 1);
if (defined $ENV{SIMPLE_RSS_WATCHDOG_TEST_CHARGE_SOURCES}) {
    ($ENV{SIMPLE_RSS_WATCHDOG_TEST_MODE} // '') eq '1'
        or die "rss-guard: charge source restriction requires private test mode\n";
    my $sources = $ENV{SIMPLE_RSS_WATCHDOG_TEST_CHARGE_SOURCES};
    $sources =~ /\A(?:none|(?:cgroup|pss)(?:,(?:cgroup|pss))*)\z/
        or die "rss-guard: invalid charge source restriction\n";
    %charge_source_allowed = map { $_ => 1 } grep { $_ ne 'none' } split /,/, $sources;
}
my $started = checked_monotonic_startup_time();
my $last = {};
my $ps_pid = 0;
my ($previous_sample, $sample_gap_max_ms) = (0, 0);
my ($session_helper, $helper_sha, $helper_source_sha, $helper_fd);
my ($session_id, $session_checks, $helper_failed, $helper_installed) = (0, 0, 0, 0);
my $session_root_confirmed = 0;
my ($session_admission, $parent_admission_sha) = ('', '');
my %unexpected_sid;
my $sample_started_at;
my (%observation_current, %observation_report);
my ($observation_phase, $observation_phase_started, $observation_cpu_started);
# The cadence is a scheduling target, not a deadline for a host-wide process
# observation. Keep slow but valid samples bounded separately from that target.
# Up to 60s for bootstrap owners: a CPU-bound Linux Stage 2 producer completed
# 4494 valid observations at 1.25 GiB RSS, then one /proc walk was descheduled
# for 30.78s. The caller remains responsible for explicitly selecting this
# wider bound; ordinary watchdog users retain the one-second default.
# FreeBSD's host-wide ps observer can exceed one second under bootstrap load.
# Match the existing product-builder budget without changing sample cadence,
# RSS ceilings, or an explicit caller-selected observation budget.
sub resolve_observation_budget_ms {
    my ($platform, $override) = @_;
    my $budget = $override // ($platform eq 'freebsd' ? 5000 : 1000);
    $budget =~ /^\d+$/ && $budget >= 1000 && $budget <= 60000
        or die "rss-guard: observation budget must be between 1000 and 60000 ms\n";
    return $budget;
}
my $observation_budget_ms = resolve_observation_budget_ms(
    $^O, $ENV{SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS});
my $observation_budget_strikes = 0 + $opt{'observation-budget-strikes'};
my ($sample_duration_max_ms, $sample_overruns, $sample_budget_exceeded) = (0, 0, 0);
my ($consecutive_sample_budget_exceeded, $sample_budget_consecutive_max) = (0, 0);
my $released = 0;
my ($observer_path, $observer_fd, $observer_sha, $observer_source_sha, $observer_policy_sha);
my ($observer_read, $observer_write, $observer_pid);
my $observer_buffer = '';
my ($observer_starts, $observer_errors, $observer_last_pid) = (0, 0, 0);
# Windows (MSYS/Cygwin perl): MSYS PIDs are not Windows PIDs and POSIX
# sessions/process groups do not exist for native processes, so `ps` sampling
# and getsid() isolation cannot work. The compiled helper instead owns a named
# Job Object (--supervise): membership is kernel-enforced (no breakaway), RSS is
# the summed working set of the job's members, and kill-on-limit terminates the
# whole job. Native MSWin32 perl has no MSYS path/fork layer and fails closed.
my $windows = $^O =~ /\A(?:msys|cygwin|MSWin32)\z/ ? 1 : 0;
# MSYS/Cygwin File::Basename uses POSIX separators, even when native Windows
# callers supplied __FILE__ with backslashes. Normalize only on Windows:
# backslashes remain valid literal filename characters on POSIX hosts.
my $watchdog_source_file = __FILE__;
$watchdog_source_file =~ s{\\}{/}g if $windows;
my $watchdog_source_dir = dirname($watchdog_source_file);
my $freebsd = $^O eq 'freebsd';
my ($reaper_read, $reaper_write, $reaper_buffer, $reaper_payload) = (undef, undef, '', 0);
my ($reaper_identity, $reaper_cross_session) = ('', 0);
my $reaper_retained = 0;
my $reaper_owner_wait_status = -1;
# The POSIX workload gets its own session, so controller death need not signal
# it. Reparenting proves controller loss; PID reuse cannot restore that relation.
# Windows uses Job Objects, and native MSWin32 Perl does not provide getppid.
my $controller_pid = $windows ? 0 : getppid();
my $observer_backend = $windows ? 'win32-job-object' :
    $freebsd ? 'freebsd-reaper-sysctl' :
    $^O eq 'darwin' ? 'darwin-sysctl-libproc' :
    $^O eq 'linux' && -r '/proc/self/stat' &&
    ($ENV{SIMPLE_PROCESS_TREE_OBSERVER} // '') ne 'ps' ? 'linux-proc' : 'ps';
my $proc_page_kib = $observer_backend eq 'linux-proc' ?
    POSIX::sysconf(POSIX::_SC_PAGESIZE()) / 1024 : 0;
my $containment_scope = $windows ? 'win32-job-object-no-breakaway' :
    $freebsd ? 'freebsd-reaper-descendants' :
    'observed-descendants-and-process-groups';
my $extra_receipt = '';
my $session_dir;
my ($independent_cgroup_identity, $independent_max_bytes);
my ($independent_checks, $independent_oom_kills) = (0, 0);

# This narrow opt-in accepts only the root-provisioned common parent. A worker
# leaf alone does not bound the outer supervisor. No configurable filesystem or
# proof fixture is accepted by production; tests inject into a private copy.
sub bounded_read {
    my ($path, $protected, $allow_vanished) = @_;
    my $fh;
    if (!sysopen($fh, $path, O_RDONLY | O_NOFOLLOW)) {
        return undef if $allow_vanished && ($! == ENOENT || $! == ESRCH);
        die "cannot read $path";
    }
    my @info = stat($fh);
    @info && (!$protected || ($info[4] == 0 && !($info[2] & 0022)))
        or die "unprotected cgroup control: $path";
    my $text = '';
    while (1) {
        my $n = sysread($fh, my $chunk, 4096);
        if (!defined($n)) {
            return undef if $allow_vanished && ($! == ENOENT || $! == ESRCH);
            die "cannot read $path";
        }
        last unless $n;
        $text .= $chunk;
        length($text) <= 262144 or die "oversized proof: $path";
    }
    close($fh) or die "cannot close $path";
    $text =~ s/\s+\z//;
    return $text;
}

sub independent_oom_count {
    my $events = bounded_read("$opt{'independent-cgroup'}/memory.events", 1);
    my @counts = $events =~ /^oom_kill ([0-9]+)$/mg;
    @counts == 1 or die "missing cgroup oom_kill counter";
    return $counts[0] + 0;
}

sub protected_cgroup_directory {
    my ($path) = @_;
    my @info = lstat($path);
    @info && -d _ && !-l _ && $info[4] == 0 && !($info[2] & 0022)
        or die "unprotected cgroup directory: $path";
    return "$info[0]:$info[1]";
}

sub verify_independent_cgroup {
    my ($all) = @_;
    my $path = $opt{'independent-cgroup'} // '';
    $^O eq 'linux' && $observer_backend eq 'linux-proc' && $> != 0 &&
        $opt{'rss-cap-mode'} eq 'enforce' && $opt{'timeout-seconds'} > 0
        or die "diagnostic observations require nonroot Linux /proc, enforced RSS and a timeout";
    $path =~ m{\A/sys/fs/cgroup/(simple-bootstrap-stage3\.[0-9a-f]{32})\z}
        or die "diagnostic observations require a private bounded parent cgroup";
    my $relative = "/$1";
    my $mounts = bounded_read('/proc/self/mountinfo', 0);
    $mounts =~ m{^\d+ \d+ \d+:\d+ / /sys/fs/cgroup [^\n]+ - cgroup2 [^\n]+$}m
        or die "independent guard is not the real cgroup2 root mount";
    for my $directory ('/sys', '/sys/fs', '/sys/fs/cgroup', $path,
                       "$path/supervisor", "$path/worker") {
        protected_cgroup_directory($directory);
    }
    my $identity = protected_cgroup_directory($path);
    !defined($independent_cgroup_identity) || $identity eq $independent_cgroup_identity
        or die "independent cgroup identity changed";
    # Moving outside this direct child requires write access to the common
    # ancestor's cgroup.procs. That root control must not be delegated. Domain
    # cgroups exclude threaded migration. No workload-owned child directories.
    bounded_read('/sys/fs/cgroup/cgroup.procs', 1);
    # cgroup.type exists only on non-root cgroups. The real mount root was
    # verified above; its protected cgroup.procs is the migration boundary.
    for my $directory ($path, "$path/supervisor", "$path/worker") {
        bounded_read("$directory/cgroup.type", 1) eq 'domain'
            or die "independent containment requires domain cgroups";
    }
    bounded_read("$path/cgroup.subtree_control", 1) =~ /(?:\A|\s)memory(?:\s|\z)/
        or die "independent parent memory controller disabled";
    bounded_read("$path/memory.oom.group", 1) eq '1'
        or die "independent parent requires OOM group enforcement";
    my $maximum = bounded_read("$path/memory.max", 1);
    $maximum =~ /\A[1-9][0-9]{0,14}\z/ && $maximum <= $opt{'max-rss-kib'} * 1024
        or die "independent parent limit is absent or exceeds RSS policy";
    !defined($independent_max_bytes) || $maximum == $independent_max_bytes
        or die "independent parent limit changed";
    my $credentials = bounded_read('/proc/self/status', 0);
    for my $kind ('CapEff', 'CapPrm') {
        $credentials =~ /^\Q$kind\E:\s+0+$/m
            or die "diagnostic supervisor must have no retained capabilities";
    }
    my @pids = ($$);
    push @pids, members($all) if $all;
    for my $pid (@pids) {
        my $is_self = ($pid == $$);
        my $membership = bounded_read("/proc/$pid/cgroup", 0, !$is_self);
        if (!defined($membership)) {
            next if !$is_self;
            die "cannot read /proc/$pid/cgroup";
        }
        next if !$is_self && $membership eq '' && proc_task_exited($pid);
        $membership =~ /\A0::\Q$relative\E\/(?:supervisor|worker)\z/
            or die "process $pid is outside the independent parent";
    }
    $independent_oom_kills = independent_oom_count();
    $independent_checks || !$independent_oom_kills
        or die "independent parent already has OOM kills";
    $independent_cgroup_identity = $identity;
    $independent_max_bytes = $maximum;
    ++$independent_checks;
}

sub verify_observer {
    my @path = lstat($observer_path);
    my @pinned = stat($observer_fd);
    @path && @pinned && !-l $observer_path && $path[0] == $pinned[0] &&
        $path[1] == $pinned[1] && hash_handle($observer_fd) eq $observer_sha
        or die "process observer identity/hash changed";
}

sub stop_observer {
    if ($observer_pid) {
        kill 'KILL', $observer_pid;
        waitpid($observer_pid, 0);
        $observer_pid = 0;
    }
    close($observer_read) if $observer_read;
    close($observer_write) if $observer_write;
    undef $observer_read; undef $observer_write;
    $observer_buffer = '';
}

sub observer_line {
    while (1) {
        my $newline = index($observer_buffer, "\n");
        if ($newline >= 0) {
            $newline <= 128 or die "oversized process observer row";
            return substr($observer_buffer, 0, $newline + 1, '');
        }
        length($observer_buffer) <= 128 or die "oversized process observer row";
        my $bytes = sysread($observer_read, my $chunk, 4096);
        defined($bytes) or die "process observer read failed";
        return undef unless $bytes;
        $observer_buffer .= $chunk;
    }
}

sub start_observer {
    verify_observer();
    $observer_pid = open2($observer_read, $observer_write, $observer_path);
    $observer_last_pid = $observer_pid;
    ++$observer_starts;
}

sub install_observer {
    return unless $^O eq 'darwin';
    my $source = abs_path($watchdog_source_dir . '/macos-process-observer.c');
    open(my $fh, '<', $source) or die "cannot read process observer source";
    $observer_source_sha = hash_handle($fh);
    my $policy = abs_path($watchdog_source_dir . '/macos-observer-denial-policy.h');
    open(my $policy_fh, '<', $policy) or die "cannot read process observer denial policy";
    $observer_policy_sha = hash_handle($policy_fh);
    $observer_path = dirname($session_helper) . '/macos-process-observer';
    my $compiler = $ENV{CC} || 'cc';
    my $builder = fork();
    defined($builder) or die "cannot fork observer compiler";
    if (!$builder) {
        setpgid(0, 0) == 0 or POSIX::_exit(89);
        exec {$compiler} $compiler, '-O2', $source, '-o', $observer_path or POSIX::_exit(127);
    }
    my $deadline = monotonic_time() + 30;
    while (1) {
        my $done = waitpid($builder, WNOHANG);
        if ($done == $builder) { $? == 0 or die "process observer compilation failed"; last }
        if (monotonic_time() >= $deadline) {
            kill 'KILL', -$builder; kill 'KILL', $builder; waitpid($builder, 0);
            die "process observer compilation timed out";
        }
        sleep 0.02;
    }
    hash_handle($fh) eq $observer_source_sha or die "process observer source changed during compilation";
    hash_handle($policy_fh) eq $observer_policy_sha
        or die "process observer denial policy changed during compilation";
    close($fh);
    close($policy_fh);
    chmod(0500, $observer_path) == 1 or die "cannot protect process observer";
    sysopen($observer_fd, $observer_path, O_RDONLY | O_NOFOLLOW) or die "cannot pin process observer";
    -f $observer_fd or die "process observer is not a regular file";
    $observer_sha = hash_handle($observer_fd);
    start_observer();
    # Admit the executable while no workload exists. Subsequent exchanges use
    # the normal observation budget and never exec a new observer to continue.
    local $SIG{ALRM} = sub { die "process observer admission timed out" };
    alarm 5;
    print {$observer_write} "M\n" or die "process observer admission write failed";
    my ($count, $complete) = (0, 0);
    while (my $line = observer_line()) {
        if ($line eq "E\n") { $complete = 1; last }
        $line =~ /\AM [1-9][0-9]* [0-9]+ [0-9]+ [01] [0-9]+:[0-9]+\n\z/
            or die "malformed process observer admission";
        ++$count;
        $count <= 131072 or die "oversized process observer table";
    }
    alarm 0;
    $count && $complete or die "process observer admission failed";
    verify_observer();
}

sub detail_eof {
    my ($pid, $all) = @_;
    my $group = $all->{$pid}{group};
    my $anchor = $groups{$group} // 'none';
    my $current = exists($all->{$group}) ? $all->{$group}{identity} : 'absent';
    warn "rss-guard: selection pid=$pid root=$leader session=$session_id group=$group retained_anchor=$anchor current_anchor=$current\n";
    my %seen;
    my $ancestor = $pid;
    for (1..32) {
        last if $seen{$ancestor}++ || !exists($all->{$ancestor});
        my $row = $all->{$ancestor};
        warn "rss-guard: ancestry pid=$ancestor ppid=$row->{parent} pgid=$row->{group} identity=$row->{identity}\n";
        last if $ancestor == $leader;
        $ancestor = $row->{parent};
    }
    die "incomplete process detail for PID $pid identity=$all->{$pid}{identity}";
}

sub native_snapshot {
    my ($metadata_only) = @_;
    verify_session_helper() unless $helper_failed || $metadata_only;
    verify_observer();
    start_observer() unless $observer_pid; # Cleanup only after an observation failure.
    local $SIG{ALRM} = sub { die "process observation timed out" };
    alarm($observation_budget_ms / 1000);
    print {$observer_write} "M\n" or die "process observer write failed";
    my (%all, $complete);
    my $rows = 0;
    while (my $line = observer_line()) {
        if ($line eq "E\n") { $complete = 1; last }
        $line =~ /\AM ([1-9][0-9]*) ([0-9]+) ([0-9]+) ([01]) ([0-9]+:[0-9]+)\n\z/
            or die "malformed process metadata";
        my ($pid, $parent, $group, $zombie, $identity) = ($1, $2, $3, $4, $5);
        ++$rows <= 131072 && $pid <= 2147483647 && $parent <= 2147483647 && $group <= 2147483647
            or die "oversized process observer table or PID";
        !exists($all{$pid}) or die "duplicate process metadata";
        $all{$pid} = {parent => 0+$parent, group => 0+$group, zombie => 0+$zombie,
                      identity => $identity, rss => 0};
    }
    $complete && %all or die "incomplete process metadata";
    for my $pid ($metadata_only ? () : members(\%all)) {
        my $request = $opt{'max-phys-footprint-kib'} ? 'F' : 'R';
        print {$observer_write} "$request $pid $all{$pid}{identity}\n" or die "process observer write failed";
        my $line = observer_line();
        detail_eof($pid, \%all) unless defined($line);
        if ($line eq "R $pid gone\n") { $all{$pid}{zombie} = 1; next }
        my ($rss, $sid);
        if ($opt{'max-phys-footprint-kib'}) {
            $line =~ /\AR $pid ([0-9]+) ([1-9][0-9]*) ([0-9]+)\n\z/
                or die "malformed process footprint detail";
            ($rss, $sid) = (0+$1, 0+$2);
            $3 <= 1099511627776 or die "invalid process footprint size";
            $all{$pid}{phys_footprint} = 0+$3;
        } else {
            $line =~ /\AR $pid ([0-9]+) ([1-9][0-9]*)\n\z/ or die "malformed process detail";
            ($rss, $sid) = (0+$1, 0+$2);
        }
        $all{$pid}{rss} = $rss;
        ++$session_checks;
        $session_root_confirmed = 1 if $pid == $leader && $sid == $session_id;
        $unexpected_sid{$pid} = $sid if $sid != $session_id &&
            ($session_root_confirmed || $all{$leader}{group} == $leader);
    }
    verify_observer();
    verify_session_helper() unless $helper_failed || $metadata_only;
    alarm 0;
    return \%all;
}

sub hash_handle {
    my ($fh) = @_;
    seek($fh, 0, 0) or die "cannot seek session helper";
    return Digest::SHA->new(256)->addfile($fh)->hexdigest;
}

sub verify_session_helper {
    my @path = lstat($session_helper);
    my @pinned = stat($helper_fd);
    if (!@path || !@pinned || -l $session_helper || $path[0] != $pinned[0] ||
        $path[1] != $pinned[1] || hash_handle($helper_fd) ne $helper_sha) {
        $helper_failed = 1;
        die "session helper identity/hash changed";
    }
}

sub observe_sessions {
    my ($budget, @pids) = @_;
    verify_session_helper();
    return {} unless @pids;
    $budget > 0 or die "session observation exceeded observation budget";
    my %expected = map { $_ => 1 } @pids;
    my %result;
    my $observer = open(my $fh, '-|', $session_helper, '--sid', @pids);
    defined($observer) or die "cannot start session observer";
    local $SIG{ALRM} = sub { kill 'KILL', $observer; die "session observation timed out" };
    alarm($budget);
    while (my $line = <$fh>) {
        $line =~ /\A([0-9]+) ([0-9]+)\n\z/ or die "malformed session observation";
        my ($pid, $sid) = ($1, $2);
        delete($expected{$pid}) or die "unexpected/repeated session PID";
        $result{$pid} = $sid;
        ++$session_checks;
    }
    close($fh) or die "session observer failed";
    alarm 0;
    !%expected or die "incomplete session observation";
    verify_session_helper();
    return \%result;
}

sub install_session_helper {
    my $has_id = exists($ENV{SIMPLE_BOOTSTRAP_SESSION_ID});
    my $has_exec = exists($ENV{SIMPLE_BOOTSTRAP_SESSION_EXEC});
    if ($opt{'session-mode'} eq 'new') {
        !$has_id && !$has_exec or die "new session refuses inherited session contract";
    } else {
        $has_id && $has_exec or die "incomplete inherited session contract";
    }
    my $source = abs_path($watchdog_source_dir . '/../bootstrap/bootstrap-session-exec.c');
    defined($source) or die "missing session helper source";
    open(my $source_fh, '<', $source) or die "cannot read session helper source";
    $helper_source_sha = hash_handle($source_fh);
    # File::Basename under MSYS/Cygwin otherwise treats a native receipt's
    # backslashes as filename characters and puts session files in cwd.
    my $receipt_path = $opt{receipt};
    $receipt_path =~ s{\\}{/}g if $windows && defined($receipt_path);
    my $directory = defined($receipt_path) ?
        tempdir('simple-rss-session-XXXXXXXX', DIR => dirname($receipt_path), CLEANUP => 0) :
        tempdir('simple-rss-session-XXXXXXXX', TMPDIR => 1, CLEANUP => 0);
    $directory = abs_path($directory);
    $session_dir = $directory;
    if ($windows) {
        install_cached_windows_helper($source, $source_fh);
        $helper_installed = 1;
        return;
    }
    $session_helper = "$directory/bootstrap-session-exec";
    my $helper_cc = $ENV{CC} || 'clang';
    run_compiler(posix_helper_compile_command($helper_cc, $^O, compiler_identity($helper_cc)),
        $source, '-o', $session_helper);
    hash_handle($source_fh) eq $helper_source_sha or die "session helper source changed during compilation";
    close($source_fh);
    chmod(0500, $session_helper) == 1 or die "cannot protect session helper";
    sysopen($helper_fd, $session_helper, O_RDONLY | O_NOFOLLOW) or die "cannot pin session helper";
    -f $helper_fd or die "session helper is not a regular file";
    $helper_sha = hash_handle($helper_fd);
    # Cold Darwin executable admission can exceed two seconds under host load.
    # No workload exists yet: allow one bounded warmup, while snapshot() keeps
    # a separate bounded observation deadline after workload creation.
    posix_session_admission();
}

# Never GCC (toolchain = clang + lld): the POSIX helper is compiled by $CC (the
# bootstrap's admitted clang path) or `clang`, never a bare `cc`, which is GCC
# on some hosts. ELF hosts link with lld: mold reserves an 8 GiB address-space
# arena and fails under a 6 GiB per-process VM cap. Mach-O keeps the system ld.
# doc/08_tracking/bug/rss_watchdog_session_helper_cc_gcc_mold_vm_cap_2026-12-15.md
sub posix_helper_compile_command {
    my ($compiler, $os, $identity) = @_;
    $identity =~ /clang/i or die "session helper compiler $compiler is not clang: $identity";
    return ($compiler, '-O2', ($os eq 'darwin' ? () : ('-fuse-ld=lld')));
}

sub compiler_identity {
    my ($compiler) = @_;
    local $/;
    open(my $version, '-|', $compiler, '--version') or die "cannot query session helper compiler $compiler";
    my $identity = <$version> // '';
    close($version) or die "session helper compiler identity query failed: $compiler";
    return $identity;
}

sub run_compiler {
    my @compile = @_;
    my $builder = fork();
    defined($builder) or die "cannot fork helper compiler";
    if (!$builder) {
        setpgid(0, 0) == 0 or POSIX::_exit(89);
        exec {$compile[0]} @compile or POSIX::_exit(127);
    }
    my $deadline = monotonic_time() + 30;
    while (1) {
        my $done = waitpid($builder, WNOHANG);
        if ($done == $builder) { $? == 0 or die "session helper compilation failed"; last }
        if (monotonic_time() >= $deadline) {
            # The direct compiler child is still unreaped and anchors its group.
            kill 'KILL', -$builder;
            kill 'KILL', $builder;
            waitpid($builder, 0);
            die "session helper compilation timed out";
        }
        sleep 0.02;
    }
}

sub posix_session_admission {
    my $own_sid = observe_sessions(5, $$)->{$$};
    $own_sid > 0 or die "cannot determine supervisor session";
    if ($opt{'session-mode'} eq 'inherit') {
        $ENV{SIMPLE_BOOTSTRAP_SESSION_ID} =~ /\A[1-9][0-9]*\z/ &&
            $ENV{SIMPLE_BOOTSTRAP_SESSION_ID} == $own_sid &&
            $ENV{SIMPLE_BOOTSTRAP_SESSION_EXEC} =~ m{\A/} &&
            -f $ENV{SIMPLE_BOOTSTRAP_SESSION_EXEC} or die "invalid inherited session contract";
        my $parent_helper = $ENV{SIMPLE_BOOTSTRAP_SESSION_EXEC};
        sysopen(my $admission, "$parent_helper.admission.env", O_RDONLY | O_NOFOLLOW)
            or die "missing inherited session admission";
        my @admission_stat = stat($admission);
        -f $admission && $admission_stat[4] == $< && ($admission_stat[2] & 0777) == 0400
            or die "unsafe inherited session admission";
        $parent_admission_sha = hash_handle($admission);
        seek($admission, 0, 0) or die "cannot read inherited session admission";
        my %admitted;
        while (my $line = <$admission>) {
            $line =~ /\A([a-z_]+)=([^\n]*)\n\z/ or die "malformed inherited session admission";
            !exists($admitted{$1}) or die "duplicate inherited session admission field";
            $admitted{$1} = $2;
        }
        ($admitted{schema} || '') eq 'simple-bootstrap-session-v1' &&
            ($admitted{status} || '') eq 'active' &&
            ($admitted{session_id} || '') eq "$own_sid" &&
            ($admitted{session_helper} || '') eq $parent_helper &&
            ($admitted{session_helper_source_sha} || '') eq $helper_source_sha &&
            ($admitted{root_pid} || '') =~ /\A[1-9][0-9]*\z/
            or die "inherited session admission mismatch";
        sysopen(my $parent_binary, $parent_helper, O_RDONLY | O_NOFOLLOW)
            or die "cannot pin inherited session helper";
        -f $parent_binary && hash_handle($parent_binary) eq ($admitted{session_helper_sha} || '')
            or die "inherited session helper hash mismatch";
        my $parent_sid = observe_sessions(2, $admitted{root_pid})->{$admitted{root_pid}};
        $parent_sid == $own_sid or die "inherited root is absent or escaped";
        hash_handle($admission) eq $parent_admission_sha or die "inherited admission changed";
        $session_id = $own_sid;
    }
    $helper_installed = 1;
}

sub win_path {
    my ($path) = @_;
    my $converted = defined(&Cygwin::posix_to_win_path) ? Cygwin::posix_to_win_path($path) : undef;
    defined($converted) && $converted =~ /\A[A-Za-z]:[\\\/]/ or die "cannot convert $path to a Windows path";
    return $converted;
}

# Toolchain policy: clang-cl (or the clang driver) with LLD only; never cl,
# link.exe or gcc. The object file is placed in the build directory, not cwd.
sub windows_compile_flags {
    $^O ne 'MSWin32' or die "native MSWin32 perl is unsupported; run the guard under MSYS/Git-for-Windows perl";
    my $compiler = $ENV{CC} || 'clang-cl';
    my ($name) = $compiler =~ m{([^/\\]+)\z};
    -f '/usr/bin/sh.exe' or die "MSYS shell /usr/bin/sh.exe is missing";
    (my $shell = win_path('/usr/bin/sh.exe')) =~ tr{\\}{/};
    $shell !~ /["\\]/ or die "unsupported MSYS shell path $shell";
    my @defines = ('-D_CRT_SECURE_NO_WARNINGS', "-DSIMPLE_BOOTSTRAP_SESSION_SHELL=L\"$shell\"");
    return ($compiler, 'cl', '-nologo', '-O2', '-fuse-ld=lld', @defines)
        if ($name // '') =~ /\Aclang-cl(?:\.exe)?\z/i;
    return ($compiler, 'gnu', '-O2', '-fuse-ld=lld', @defines)
        if ($name // '') =~ /\A(?:[A-Za-z0-9_]+-w64-mingw32-)?clang(?:-[0-9]+)?(?:\.exe)?\z/i;
    die "Windows session helper requires clang-cl or clang (CC=$compiler; cl/gcc are not permitted)";
}

sub windows_target_compile_flags {
    my ($style, $identity) = @_;
    return () if $style eq 'cl';
    my ($target) = $identity =~ /^Target:\s*(\S+)/m;
    defined($target) or die "compiler identity has no target";
    # The clang driver also supports MSVC targets. Only the MinGW CRT needs
    # -municode to select wmain; driver spelling alone does not identify it.
    return ('-municode') if $target =~ /(?:-windows-gnu|-mingw32)(?:\z|-)/i;
    return () if $target =~ /-windows-msvc(?:\z|[0-9.-])/i;
    die "unsupported Windows session helper compiler target: $target";
}

# Publish a queried compiler identity without replacing a concurrent winner.
# A same-directory hard link is atomic and fails if the destination exists on
# both Windows and POSIX; rename is unsuitable because POSIX rename replaces.
sub publish_compiler_identity_memo {
    my ($identity_file, $identity, $before_publish, $force_publish_failure) = @_;
    defined($identity) && $identity =~ /clang/i
        or die "compiler identity publication rejected non-clang payload\n";
    my ($memo, $temporary);
    my $created = 0;
    for my $attempt (0 .. 99) {
        $temporary = "$identity_file.new.$$.$attempt";
        if (sysopen($memo, $temporary, O_WRONLY | O_CREAT | O_EXCL, 0600)) { $created = 1; last }
        next if $!{EEXIST};
        die "cannot create compiler identity temporary $temporary: $!\n";
    }
    $created or die "cannot allocate unique compiler identity temporary for $identity_file\n";
    binmode($memo, ':raw') or do {
        my $error = "$!";
        close($memo);
        unlink($temporary);
        die "cannot set compiler identity temporary raw mode $temporary: $error\n";
    };
    my $wrote = print {$memo} $identity;
    my $write_error = "$!";
    my $closed = close($memo);
    my $close_error = "$!";
    if (!$wrote || !$closed) {
        unlink($temporary) or die "cannot clean compiler identity temporary $temporary after write/close failure: $!\n";
        !$wrote and die "cannot write compiler identity temporary $temporary: $write_error\n";
        die "cannot close compiler identity temporary $temporary: $close_error\n";
    }

    $before_publish->() if $before_publish;
    my $published = $force_publish_failure ? 0 : link($temporary, $identity_file);
    my $publish_error = $force_publish_failure ? 'injected publication failure' : "$!";
    if (!$published) {
        my $winner_matches = 0;
        my $target_state = 'destination is absent';
        my @target = lstat($identity_file);
        if (@target) {
            $target_state = 'destination is not a regular non-symlink file';
            if (-f $identity_file && !-l $identity_file) {
                if (sysopen(my $winner, $identity_file, O_RDONLY | O_NOFOLLOW)) {
                    if (binmode($winner, ':raw')) {
                        my @winner_stat = stat($winner);
                        if (@winner_stat && -f $winner && $winner_stat[7] == length($identity)) {
                            local $/;
                            my $winner_identity = <$winner>;
                            my $winner_closed = close($winner);
                            $winner_matches = $winner_closed && defined($winner_identity) &&
                                $winner_identity eq $identity && $winner_identity =~ /clang/i;
                            $target_state = $winner_matches ? '' : 'destination bytes differ from queried identity';
                        } else {
                            close($winner);
                            $target_state = 'destination size or file type differs from queried identity';
                        }
                    } else {
                        close($winner);
                        $target_state = "cannot read destination in raw mode: $!";
                    }
                } else {
                    $target_state = "cannot open destination for identity readback: $!";
                }
            }
        }
        if ($winner_matches) {
            unlink($temporary) or die "cannot clean losing compiler identity temporary $temporary: $!\n";
            return 1;
        }
        my $cleanup_error = unlink($temporary) ? '' : "; cannot clean own temporary: $!";
        die "cannot publish compiler identity $identity_file: $publish_error; $target_state$cleanup_error\n";
    }
    unlink($temporary) or die "cannot remove published compiler identity temporary $temporary: $!\n";
    return 1;
}

sub wait_for_identity_test_barrier {
    my ($barrier_dir, $label) = @_;
    $label =~ /\A[A-Za-z0-9_-]+\z/ or die "invalid private identity test barrier label\n";
    my $ready = "$barrier_dir/$label.ready";
    sysopen(my $marker, $ready, O_WRONLY | O_CREAT | O_EXCL, 0600)
        or die "cannot create private identity test barrier marker $ready: $!\n";
    print {$marker} "ready\n" or die "cannot write private identity test barrier marker $ready: $!\n";
    close($marker) or die "cannot close private identity test barrier marker $ready: $!\n";
    for (1 .. 3000) {
        return 1 if -f "$barrier_dir/go";
        sleep(0.01);
    }
    die "timed out waiting for private identity test barrier\n";
}

# Build once, reuse on every guard start. The cache key covers everything that
# determines the binary: source sha, compiler identity (--version, which also
# names the target), compiler path, flags (including the baked-in shell path)
# and the host. An entry is published by an atomic directory rename, and a
# cached binary whose hash differs from its sidecar fails closed.
sub install_cached_windows_helper {
    my ($source, $source_fh) = @_;
    my ($compiler, $style, @flags) = windows_compile_flags();
    my $cache = $ENV{SIMPLE_BOOTSTRAP_SESSION_HELPER_CACHE} ||
        abs_path($watchdog_source_dir . '/../..') . '/.simple/storage/cache/bootstrap-session-helper';
    $cache =~ m{\A/} or die "session helper cache must be POSIX-absolute";
    # The native Job supervisor starts an MSYS shell for the workload. These
    # shell-owned paths must survive the preceding MSYS-to-native launch:
    # nested guards require a POSIX helper cache, and bootstrap authority
    # checks require the external output allowlist in canonical POSIX form.
    # Keep other variables/argv subject to normal native path conversion.
    for my $variable (qw(SIMPLE_BOOTSTRAP_SESSION_HELPER_CACHE
                         SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT)) {
        next unless exists $ENV{$variable};
        my $excluded = $ENV{MSYS2_ENV_CONV_EXCL} // '';
        my $name = "$variable=";
        $ENV{MSYS2_ENV_CONV_EXCL} = length($excluded) ? "$excluded;$name" : $name
            unless ";$excluded;" =~ /;\Q$name\E;/;
    }
    make_path($cache);
    -d $cache or die "cannot create session helper cache $cache";
    # `clang-cl --version` costs ~180 ms, most of a warm guard start. Memoize
    # it per compiler executable (resolved path, size, mtime, inode).
    my $resolved = $compiler =~ m{[/\\]} ? $compiler :
        (grep { -f $_ } map { ("$_/$compiler", "$_/$compiler.exe") } split(/:/, $ENV{PATH} // ''))[0];
    defined($resolved) && (my @compiler_stat = stat($resolved)) or die "cannot resolve compiler $compiler";
    my $identity_file = "$cache/identity-" . Digest::SHA::sha256_hex(join("\0", $resolved,
        @compiler_stat[0, 1, 7, 9])) . '.txt';
    my $identity;
    if (open(my $memo, '<', $identity_file)) { local $/; $identity = <$memo>; close($memo) }
    if (!defined($identity) || $identity !~ /clang/i) {
        local $/;
        open(my $version, '-|', $compiler, '--version') or die "cannot query compiler identity";
        $identity = <$version> // '';
        close($version) or die "compiler identity query failed";
        $identity =~ /clang/i or die "compiler identity is not clang: $identity";
        publish_compiler_identity_memo($identity_file, $identity);
    }
    push @flags, windows_target_compile_flags($style, $identity);
    my $key = Digest::SHA::sha256_hex(join("\0", 'simple-session-helper-cache-v1', $helper_source_sha,
        $identity, $compiler, $style, @flags, $^O, $Config{archname}));
    my $entry = "$cache/$key";
    my $binary = "$entry/bootstrap-session-exec.exe";
    if (!-d $entry) {
        my $build = abs_path(tempdir(".build-XXXXXXXX", DIR => $cache, CLEANUP => 0));
        my $output = win_path($build) . '\\bootstrap-session-exec.exe';
        run_compiler($compiler, @flags, win_path($source),
            ($style eq 'cl' ? ('-Fo' . win_path($build) . '\\bootstrap-session-exec.obj') : ()),
            '-o', $output);
        hash_handle($source_fh) eq $helper_source_sha or die "session helper source changed during compilation";
        unlink("$build/bootstrap-session-exec.obj");
        open(my $built, '<:raw', "$build/bootstrap-session-exec.exe") or die "compiled session helper is missing";
        my $sha = hash_handle($built);
        close($built);
        open(my $sidecar, '>', "$build/bootstrap-session-exec.exe.sha256") or die "cannot write helper sidecar";
        print {$sidecar} "$sha\n";
        close($sidecar) or die "cannot write helper sidecar";
        chmod(0500, "$build/bootstrap-session-exec.exe") == 1 or die "cannot protect session helper";
        if (!rename($build, $entry)) {
            -d $entry or die "cannot publish session helper cache entry";
            remove_tree($build); # a concurrent guard published the same key first
        }
    }
    close($source_fh);
    sysopen($helper_fd, $binary, O_RDONLY | O_NOFOLLOW) or die "cannot pin cached session helper";
    -f $helper_fd or die "cached session helper is not a regular file";
    $helper_sha = hash_handle($helper_fd);
    open(my $sidecar, '<', "$binary.sha256") or die "cached session helper has no sidecar";
    my $expected = <$sidecar> // '';
    close($sidecar);
    chomp $expected;
    $expected =~ /\A[0-9a-f]{64}\z/ && $expected eq $helper_sha
        or die "cached session helper hash does not match its sidecar ($binary)";
    $session_helper = $binary;
}

sub windows_job_workload {
    my $directory = $session_dir;
    my ($spec, $stats) = ("$directory/workload.spec", "$directory/workload.stats");
    open(my $fh, '>:raw', $spec) or die "cannot write workload spec";
    print {$fh} join("\0", $session_helper, @ARGV), "\0" or die "cannot write workload spec";
    close($fh) or die "cannot write workload spec";
    open(my $winpid_fh, '<', "/proc/$$/winpid") or die "cannot read supervisor Windows PID";
    my $winpid = <$winpid_fh> // '';
    close($winpid_fh);
    chomp $winpid;
    $winpid =~ /\A[1-9][0-9]*\z/ or die "invalid supervisor Windows PID";
    my @command = ($session_helper, '--supervise', '--spec', win_path($spec),
        '--stats', win_path($stats),
        '--rss-cap-mode', $opt{'rss-cap-mode'}, '--max-rss-kib', $opt{'max-rss-kib'},
        '--interval-ms', $opt{'interval-ms'}, '--observation-budget-ms', $observation_budget_ms,
        '--timeout-seconds', $opt{'timeout-seconds'}, '--parent-winpid', $winpid,
        ($opt{'session-mode'} eq 'inherit' ? ('--inherit') : ()));
    verify_session_helper();
    local $SIG{TERM} = sub { $interrupted = 143 };
    local $SIG{INT} = sub { $interrupted = 130 };
    local $SIG{HUP} = sub { $interrupted = 129 };
    my $supervisor = fork();
    defined($supervisor) or die "cannot fork job supervisor";
    if (!$supervisor) {
        $SIG{PIPE} = $workload_sigpipe;
        exec {$command[0]} @command or POSIX::_exit(127);
    }
    my ($stop_at, $forced) = (0, 0);
    while (waitpid($supervisor, WNOHANG) != $supervisor) {
        if ($interrupted && !$stop_at) {
            # The helper polls this each sample and terminates the whole job.
            if (open(my $stop, '>', "$stats.stop")) { close($stop) }
            $stop_at = monotonic_time();
        }
        if ($stop_at && monotonic_time() - $stop_at > 5) {
            kill 'KILL', $supervisor; waitpid($supervisor, 0); $forced = 1; last;
        }
        sleep 0.05;
    }
    my $helper_exit = $? >> 8;
    verify_session_helper();
    my %result;
    if (!$forced && open(my $in, '<', $stats)) {
        while (my $line = <$in>) {
            $line =~ /\A([a-z_]+)=([^\n]*)\n\z/ or die "malformed job supervisor stats";
            $result{$1} = $2;
        }
        close($in);
    }
    if (!%result) {
        warn "rss-guard: job supervisor produced no stats (exit $helper_exit)\n";
        return ($forced ? 'rss-containment-unverified' : 'session-helper-install-failed', 89, 0);
    }
    for my $key (qw(exit_status root_pid session_id peak_rss_kib samples sample_gap_max_ms
                    sample_duration_max_ms sample_duration_max_us sample_duration_total_us
                    sample_overruns peak_job_commit_kib quiescent)) {
        ($result{$key} // '') =~ /\A-?[0-9]+\z/ or die "job supervisor stats missing $key";
    }
    ($result{status} // '') =~ /\A[a-z-]+\z/ or die "job supervisor stats missing status";
    ($leader, $session_id, $peak, $samples) = @result{qw(root_pid session_id peak_rss_kib samples)};
    ($sample_gap_max_ms, $sample_duration_max_ms, $sample_overruns) =
        @result{qw(sample_gap_max_ms sample_duration_max_ms sample_overruns)};
    $session_checks = $samples;
    $extra_receipt = "peak_job_commit_kib=$result{peak_job_commit_kib}\n" .
        "sample_duration_max_us=$result{sample_duration_max_us}\n" .
        "sample_duration_total_us=$result{sample_duration_total_us}\n" .
        "root_exit_raw=" . ($result{root_exit_raw} // '') . "\n" .
        "abnormal_exit_ntstatus=" . ($result{abnormal_exit_ntstatus} // '') . "\n" .
        # W21 (2026-11-22): every Windows stop terminates the Job the same
        # way, but only a timeout is a timeout. An RSS-cap kill used to read
        # timeout_signal=job-terminate as well and was diagnosed as a hang.
        "termination=job-terminate\n" .
        "timeout_signal=" . ($result{status} eq 'timeout' ? 'job-terminate' : 'none') . "\n";
    my $code = $result{status} eq 'interrupted' && $interrupted ? $interrupted : $result{exit_status};
    return ($result{status}, $code, $result{quiescent});
}

sub publish_session_admission {
    $session_admission = "$session_helper.admission.env";
    my $temporary = "$session_admission.tmp.$$";
    open(my $fh, '>', $temporary) or die "cannot create session admission";
    print $fh "schema=simple-bootstrap-session-v1\nstatus=active\nroot_pid=$leader\n" .
        "session_id=$session_id\nsession_helper=$session_helper\n" .
        "session_helper_sha=$helper_sha\nsession_helper_source_sha=$helper_source_sha\n";
    close($fh) && chmod(0400, $temporary) && rename($temporary, $session_admission)
        or die "cannot publish session admission";
}

# comm in Linux /proc/PID/stat can contain newlines. Read the complete record,
# retaining a hard allocation bound and the caller's strict field validation.
sub read_proc_stat_record {
    my ($fh) = @_;
    my $record = '';
    while (1) {
        my $count = read($fh, my $chunk, 65537 - length($record));
        if (!defined($count)) {
            # A task may exit after /proc/PID/stat was opened. Discard even
            # a partial record; every other read error remains fatal.
            return undef if $! == ESRCH || $! == ENOENT;
            die "cannot read /proc stat record: $!";
        }
        last unless $count;
        $record .= $chunk;
        length($record) <= 65536 or die "oversized /proc stat record";
    }
    return $record;
}

# The private native owner proves kernel membership and supplies metadata. The
# ordinary Perl loop below still owns budgets, timeout/grace and receipt policy.
sub reaper_line {
    my ($deadline) = @_;
    while (1) {
        if ($reaper_buffer =~ s/\A([^\n]*\n)//) {
            my $line = $1;
            length($line) <= 256 or die "oversized reaper line";
            if ($line =~ /\AERROR /) {
                $line =~ /\AERROR 1 ([1-9][0-9]*) (?:sample|stop) [a-z-]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+ (?:-1|[01]) (?:-1|[0-9]+)\n\z/
                    or die "malformed native reaper failure";
                $1 == $leader or die "native reaper failure owner changed";
                die "native reaper failure: $line";
            }
            return $line;
        }
        length($reaper_buffer) <= 256 or die "oversized reaper line";
        my $remaining = $deadline - monotonic_time();
        $remaining > 0 or die "reaper protocol deadline exceeded";
        my $ready = '';
        vec($ready, fileno($reaper_read), 1) = 1;
        my $count = select($ready, undef, undef, $remaining);
        next if !defined($count) && $! == EINTR;
        defined($count) && $count > 0 or die "reaper observation unavailable";
        my $n = sysread($reaper_read, my $data, 4096);
        next if !defined($n) && $! == EINTR;
        defined($n) && $n > 0 or die "reaper channel closed";
        $reaper_buffer .= $data;
    }
}

sub reaper_command {
    my ($command) = @_;
    my $written = syswrite($reaper_write, $command, 1);
    defined($written) && $written == 1 or die "reaper command failed: $!";
}

sub reaper_snapshot {
    verify_session_helper();
    my $deadline = monotonic_time() + $observation_budget_ms / 1000;
    reaper_command('S');
    my $header = reaper_line($deadline);
    $header =~ /\ASAMPLE 1 ([1-9][0-9]*) ([1-9][0-9]*) (-1|[0-9]+) ([1-9][0-9]*)\n\z/
        or die "malformed reaper sample";
    my ($owner, $payload, $raw, $count) = ($1, $2, $3, $4);
    $owner == $leader && $payload != $owner && $count <= 16385 && $raw <= 65535
        or die "invalid reaper sample identity/count";
    !$reaper_payload || $reaper_payload == $payload or die "reaper payload changed";
    $reaper_payload = $payload;
    my %all;
    my $cross_session = 0;
    for (1..$count) {
        my $line = reaper_line($deadline);
        $line =~ /\A([1-9][0-9]*) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+) ([01]) ([0-9]+) ([0-9]+)\n\z/
            or die "malformed reaper metadata";
        my ($pid, $parent, $group, $sid, $rss, $zombie, $seconds, $micros) = ($1,$2,$3,$4,$5,$6,$7,$8);
        !exists($all{$pid}) && $micros < 1000000 && $rss <= 1099511627776
            or die "invalid/repeated reaper metadata";
        $all{$pid} = { parent => 0+$parent, group => 0+$group, session => 0+$sid,
            rss => 0+$rss, zombie => 0+$zombie, identity => "$seconds.$micros" };
        ++$cross_session if $sid != $session_id;
        ++$session_checks;
    }
    reaper_line($deadline) eq "END\n" or die "incomplete reaper sample";
    exists($all{$leader}) && !$all{$leader}{zombie} && $all{$leader}{session} == $session_id &&
        $all{$leader}{group} == $leader or die "reaper owner escaped";
    !$reaper_identity || $reaper_identity eq $all{$leader}{identity} or die "reaper owner identity changed";
    $reaper_identity = $all{$leader}{identity};
    $session_root_confirmed = 1;
    $reaper_cross_session = $cross_session if $cross_session > $reaper_cross_session;
    if ($raw >= 0) {
        !defined($child_status) || $child_status == $raw or die "reaper payload status changed";
        $child_status = 0+$raw;
    } elsif (defined $child_status) { die "reaper payload became live after completion" }
    verify_session_helper();
    ++$samples;
    my $duration = (monotonic_time() - $sample_started_at) * 1000;
    record_sample_duration($duration, "reaper observation exceeded budget");
    return \%all;
}

sub reaper_quiesce {
    my $quiet = eval {
        reaper_command('Q');
        my $line = reaper_line(monotonic_time() + 3);
        $line =~ /\AQUIET ([01]) (-1|[0-9]+) ([1-9][0-9]*) ([0-9]+) ([0-9]+)\n\z/
            or die "invalid reaper cleanup response";
        my ($clean, $raw, $owner, $seconds, $micros) = ($1, $2, $3, $4, $5);
        $owner == $leader && $micros < 1000000 or die "invalid cleanup owner identity";
        !$reaper_identity || $reaper_identity eq "$seconds.$micros" or die "cleanup owner identity changed";
        $reaper_identity = "$seconds.$micros";
        $raw <= 65535 or die "invalid reaper wait status";
        !defined($child_status) || $child_status == $raw or die "inconsistent reaper wait status";
        $child_status = 0+$raw if $raw >= 0;
        $clean && $raw >= 0;
    };
    warn "rss-guard: reaper cleanup failed: $@\n" if $@;
    close($reaper_write) if $reaper_write; # EOF also requests native cleanup
    close($reaper_read) if $reaper_read;
    my $until = monotonic_time() + 3;
    my $reaped = 0;
    while (monotonic_time() < $until) {
        my $got = waitpid($leader, WNOHANG);
        if ($got == $leader) {
            $reaper_owner_wait_status = $?;
            $reaped = 1;
            $quiet = 0 if $reaper_owner_wait_status != 0;
            last;
        }
        if ($got < 0) { $reaped = -1; $quiet = 0; last }
        sleep 0.02;
    }
    my $verified = $quiet && $reaped == 1 ? 1 : 0;
    $reaper_retained = $verified ? 0 : 1;
    # Killing the owner would abandon its descendants. An unresponsive owner
    # is an explicit containment failure, not a reason to assert quiescence.
    # Owner exit also proves nothing without the matching QUIET 1 receipt:
    # descendants can survive owner death. Retain their unresolved reservation.
    return $verified;
}

# Linux can expose a fully dead or detached task after stat was opened: its
# process group and session are -1 (and for detached zombies in do_task_stat
# once !pid_alive(task), state 'Z' with ppid=0, pgid=-1, sid=-1, rss=0). Such a
# task owns no RSS and has no live identity. Keep malformed records, nonzero-RSS
# zombies, nonzero-parent zombies, and negative IDs on live tasks fail-closed.
sub parse_proc_stat_record {
    my ($pid, $line, $page_kib) = @_;
    my ($state, $parent, $group, $session, $threads, $start, $vsize, $rss) =
        $line =~ /\A\Q$pid\E \(.*\) (\S) (\d+) (-?\d+) (-?\d+) (?:\S+ ){13}(\d+) \S+ (\d+) (\d+) (-?\d+) /s;
    my $malformed = sub {
        die "malformed /proc/$pid/stat (bytes=" . length($line) .
            " prefix_hex=" . unpack('H*', substr($line, 0, 256)) . ")\n";
    };
    $malformed->() unless defined($state);
    if ($state eq 'X' || $state eq 'x') {
        $malformed->() unless $rss == 0;
        return undef;
    }
    if ($state eq 'Z' && $parent == 0 && $group == -1 && $session == -1) {
        $malformed->() unless $rss == 0;
        return undef;
    }
    # The same !pid_alive triple on a task still reporting S/D/R: it is past
    # exit and auto-reaped, its mm already gone (observed: "(sleep) S 0 -1 -1",
    # vsize=0, rss=0). Only that exact empty shape is dead; any memory fails closed.
    if ($parent == 0 && $group == -1 && $session == -1 && $vsize == 0 && $rss == 0) {
        return undef;
    }
    $malformed->() if $group < 0 || $session < 0;
    return { parent => 0+$parent, group => 0+$group, session => 0+$session,
             threads => 0+$threads, rss => $rss * $page_kib,
             zombie => ($state eq 'Z' ? 1 : 0), identity => "t$start" };
}

# The kernel samples a task's memory before its IDs. A task released in between
# reports parent 0 and IDs -1 beside its old memory (seen: "(clang-23) R 0 -1 -1",
# rss 97 MiB). It has already left the PID table, so opening the path again
# settles it: gone, or a new record. A shape that stays fails closed in the parser.
# When a thread-group leader exits while sibling threads keep running, Linux
# reports state Z and rss 0 in /proc/<pid>/stat with num_threads > 1; read a
# live sibling under task/<tid>/stat so the shared mm RSS and liveness remain visible.
sub observe_proc_task {
    my ($path, $pid, $page_kib) = @_;
    for my $attempt (1 .. 3) {
        open(my $stat, '<', $path) or return undef;  # exited since readdir
        my $line = read_proc_stat_record($stat);
        close($stat);
        return undef unless defined($line) && length($line);  # exited after open
        next if $attempt < 3 && $line =~ /\A\Q$pid\E \(.*\) \S 0 -1 -1 /s;
        my $record = parse_proc_stat_record($pid, $line, $page_kib);
        return $record unless defined($record) && $record->{zombie} && $record->{threads} > 1;
        my $task_dir = $path;
        return $record unless $task_dir =~ s{/stat\z}{/task};
        my $tdh;
        if (!opendir($tdh, $task_dir)) {
            return undef if $! == ENOENT || $! == ESRCH;
            return $record;
        }
        my @tids = grep { /\A[0-9]+\z/ && $_ ne $pid } readdir($tdh);
        closedir($tdh);
        for my $tid (@tids) {
            open(my $tstat, '<', "$task_dir/$tid/stat") or next;
            my $tline = read_proc_stat_record($tstat);
            close($tstat);
            next unless defined($tline) && length($tline);
            next if $tline =~ /\A\Q$tid\E \(.*\) \S 0 -1 -1 /s;
            my $trec = parse_proc_stat_record($tid, $tline, $page_kib);
            next unless defined($trec) && !$trec->{zombie};
            return { %$record, rss => $trec->{rss}, zombie => 0 };
        }
        return $record if $attempt == 3;
    }
}

# A completed, validated sample may be slow on a busy host. Monitor mode
# records the measurement gap without converting telemetry into cancellation.
# Broken/incomplete observations still fail at their original validation sites.
sub record_sample_duration {
    my ($duration_ms, $failure, $all) = @_;
    $sample_duration_max_ms = $duration_ms if $duration_ms > $sample_duration_max_ms;
    ++$sample_overruns if $duration_ms > $opt{'interval-ms'};
    if ($duration_ms <= $observation_budget_ms) {
        $consecutive_sample_budget_exceeded = 0;
        return;
    }
    ++$sample_budget_exceeded;
    ++$consecutive_sample_budget_exceeded;
    $sample_budget_consecutive_max = $consecutive_sample_budget_exceeded
        if $consecutive_sample_budget_exceeded > $sample_budget_consecutive_max;
    if ($opt{'observation-failure-mode'} eq 'diagnostic') {
        $all or die "diagnostic waiver requires a complete process snapshot";
        verify_independent_cgroup($all);
        warn "rss-guard: $failure; bounded diagnostic measurement incomplete, workload continues\n"
            if $sample_budget_exceeded == 1;
        return;
    }
    if ($opt{'rss-cap-mode'} eq 'monitor') {
        warn "rss-guard: $failure; monitor measurement incomplete, workload continues\n"
            if $sample_budget_exceeded == 1;
        return;
    }
    if ($released && $consecutive_sample_budget_exceeded < $observation_budget_strikes) {
        warn "rss-guard: $failure (strike $consecutive_sample_budget_exceeded/$observation_budget_strikes; ${duration_ms} ms vs ${observation_budget_ms} ms budget)\n";
        return;
    }
    die "$failure: one sample took ${duration_ms} ms, budget ${observation_budget_ms} ms "
        . "(consecutive $consecutive_sample_budget_exceeded/$observation_budget_strikes). "
        . "The /proc walk was descheduled (a cgroup memory.high reclaim throttle or CPU starvation); "
        . "raise the cgroup MemoryHigh (Stage 3: SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB) or SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS (at most 60000)\n";
}

sub observation_phase {
    my ($next, $completed) = @_;
    return unless defined $observation_phase;
    my $now = monotonic_time();
    $observation_current{"${observation_phase}_ms"} += ($now - $observation_phase_started) * 1000;
    $observation_current{phases_completed} .= "$observation_phase," if $completed // 1;
    $observation_phase_started = $now;
    $observation_phase = $next;
}

sub observation_receipt {
    return "observation_diagnostics=unavailable\n" unless %observation_report;
    return "observation_diagnostics=linux-proc-v1\n" . join('', map {
        "observation_$_=$observation_report{$_}\n"
    } sort keys %observation_report);
}

sub observation_cpu_time {
    my ($user, $system) = times;
    return undef unless defined($user) && defined($system) && $user >= 0 && $system >= 0;
    return $user + $system;
}

sub snapshot {
    my ($metadata_only) = @_;
    $sample_started_at = monotonic_time();
    return snapshot_body($metadata_only) unless $observer_backend eq 'linux-proc';
    %observation_current = (proc_ms => 0, membership_ms => 0, helper_ms => 0,
        sessions_ms => 0, budget_check_ms => 0, phases_completed => '',
        process_count => 0, process_count_complete => 0, selected_count => 'unavailable',
        retained_group_count => scalar(keys %groups));
    $observation_phase = 'proc';
    $observation_phase_started = $sample_started_at;
    $observation_cpu_started = observation_cpu_time();
    my $all = eval { snapshot_body($metadata_only) };
    my $failure = $@;
    my $last_phase = $observation_phase;
    observation_phase('complete', $all ? 1 : 0);
    my $cpu = observation_cpu_time();
    $observation_current{cpu_ms} = defined($cpu) && defined($observation_cpu_started) &&
        $cpu >= $observation_cpu_started ? ($cpu - $observation_cpu_started) * 1000 : 'unavailable';
    $observation_current{elapsed_ms} = ($observation_phase_started - $sample_started_at) * 1000;
    $observation_current{complete} = $all ? 1 : 0;
    $observation_current{last_phase} = $last_phase;
    # Freeze the first failure before cleanup invokes further snapshots.
    if ((!%observation_report || $observation_report{complete}) &&
        (!$all || $observation_current{elapsed_ms} > ($observation_report{elapsed_ms} // -1))) {
        %observation_report = %observation_current;
    }
    undef $observation_phase;
    die $failure unless $all;
    return $all;
}

sub snapshot_body {
    my ($metadata_only) = @_;
    return reaper_snapshot() if $freebsd;
    if ($^O eq 'darwin') {
        my $all = eval { native_snapshot($metadata_only) };
        if (!$all) {
            my $failure = $@;
            alarm 0;
            ++$observer_errors;
            stop_observer();
            die $failure;
        }
        ++$samples unless $metadata_only;
        my $duration_ms = (monotonic_time() - $sample_started_at) * 1000;
        record_sample_duration($duration_ms, "process observation exceeded observation budget")
            unless $metadata_only;
        return $all;
    }
    if ($observer_backend eq 'linux-proc') {
        # Forking ps per sample costs ~0.5-5s on slow hosts (riscv64 TCG guest:
        # 4985ms under load, exit 89). /proc/<pid>/stat carries the same columns;
        # starttime (field 22) is the reuse-proof identity, rss (24) is in pages.
        my %all;
        opendir(my $proc, '/proc') or die "cannot open /proc";
        for my $pid (grep { /\A[0-9]+\z/ } readdir($proc)) {
            my $record = observe_proc_task("/proc/$pid/stat", $pid, $proc_page_kib);
            next unless defined($record);  # exited, or fully dead after stat was opened
            $all{$pid} = $record;
            ++$observation_current{process_count};
        }
        closedir($proc);
        $observation_current{process_count_complete} = 1;
        %all or die "empty /proc listing";
        return finish_snapshot(\%all, $metadata_only);
    }
    local $ENV{LC_ALL} = 'C';
    # List form bypasses shell pipelines, so a failing ps cannot be hidden by awk.
    # One -o per column: FreeBSD ps treats everything after the first '=' in a
    # single -o argument as that column's header text, so 'pid=,ppid=,...'
    # printed a non-empty header row and only the pid column (exit 89).
    $ps_pid = open(my $ps, '-|', 'ps', '-ax', '-o', 'pid=', '-o', 'ppid=', '-o', 'pgid=',
                   '-o', 'rss=', '-o', 'stat=', '-o', 'lstart=');
    defined($ps_pid) or die "cannot start ps";
    my %all;
    local $SIG{ALRM} = sub { kill 'KILL', $ps_pid; die "ps timed out" };
    alarm($observation_budget_ms / 1000);
    while (my $line = <$ps>) {
        $line =~ /^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\S+)\s+(.+?)\s*$/
            or die "malformed ps row";
        my ($pid, $parent, $group, $rss, $state, $identity) = ($1,$2,$3,$4,$5,$6);
        $all{$pid} = { parent => 0+$parent, group => 0+$group, rss => 0+$rss,
                     zombie => scalar($state =~ /^Z/), identity => $identity };
    }
    close($ps) or die "ps failed";
    alarm 0;
    %all or die "empty ps output";
    return finish_snapshot(\%all, $metadata_only);
}

sub finish_snapshot {
    my ($all, $metadata_only) = @_;
    return $all if $metadata_only;
    ++$samples;
    observation_phase('membership');
    if ($leader && defined($session_helper) && !$helper_failed &&
        ($session_root_confirmed || (exists($all->{$leader}) && $all->{$leader}{group} == $leader))) {
        my @live = members($all);
        $observation_current{selected_count} = scalar(@live) if defined $observation_phase;
        my $remaining = $observation_budget_ms / 1000 - (monotonic_time() - $sample_started_at);
        # /proc already carries each PID's session (stat field 6): spawning the
        # getsid helper per sample is what cost ~1s per sample under TCG.
        # The helper's integrity is still verified every sample: swapping the
        # session-exec binary mid-run must fail closed on either backend.
        my $sids = $observer_backend eq 'linux-proc' ?
            do { observation_phase('helper');
                 verify_session_helper();
                 observation_phase('sessions');
                 +{ map { ++$session_checks; ($_ => $all->{$_}{session}) } @live } } :
            observe_sessions($remaining, @live);
        $session_root_confirmed = 1 if ($sids->{$leader} || 0) == $session_id;
        for my $id (keys %$sids) {
            $unexpected_sid{$id} = $sids->{$id} if $sids->{$id} && $sids->{$id} != $session_id;
        }
    }
    observation_phase('budget_check');
    my $duration_ms = (monotonic_time() - $sample_started_at) * 1000;
    record_sample_duration($duration_ms, "process observation exceeded observation budget", $all);
    return $all;
}

sub members {
    my ($all) = @_;
    return grep { !$all->{$_}{zombie} } keys %$all if $freebsd;
    # Per-task group scoping (SIMPLE_PROCESS_TREE_RSS_SCOPE_GROUP=1 via
    # run-process-group-timeout.shs --scope-group=1): a serialized artifact
    # build shares the campaign session with co-resident sibling builds
    # (tool_build_concurrency=2), and whole-session/descendant accounting
    # counted their trees into THIS build's cap -- the cycle-27 ratchet
    # (mcp_build receipt peak=cap+476 KiB with a 2.07 GiB own tree; lsp_build
    # killed at 64 s the same way). Scoped to the leader's process group, the
    # watchdog measures and kills only the build it guards; forked children
    # share the leader's group, so group equality covers the whole build. The
    # top-level campaign watchdog never sets this flag and keeps whole-tree
    # accounting, so total-tree containment (and the session-escape check) is
    # unchanged. See doc/08_tracking/bug/session_escape_check_flags_nested_
    # tool_builds_2026-10-13.md for why the new-session alternative was
    # abandoned.
    if ($opt{'scope-group'}) {
        my %selected;
        my $scope = exists $all->{$leader} ? $all->{$leader}{group} : -1;
        for my $pid (keys %$all) {
            $selected{$pid} = 1 if $pid == $leader || $all->{$pid}{group} == $scope;
        }
        delete $selected{$$};
        for my $pid (keys %selected) { $known{$pid} = $all->{$pid}{identity}; }
        return grep { !$all->{$_}{zombie} } keys %selected;
    }
    for my $group (keys %groups) {
        my @current = grep { $all->{$_}{group} == $group } keys %$all;
        my $anchor = exists($all->{$group}) &&
            $all->{$group}{identity} eq $groups{$group};
        my $continuity = grep { exists($known{$_}) &&
            $known{$_} eq $all->{$_}{identity} } @current;
        if ((!$anchor && !$continuity) ||
            (exists($all->{$group}) && $all->{$group}{identity} ne $groups{$group})) {
            $identity_lost = 1 if @current;
            delete $groups{$group};
        }
    }
    my %selected;
    for my $pid (keys %$all) {
        $selected{$pid} = 1 if $pid == $leader || $all->{$pid}{group} == $leader ||
            $groups{$all->{$pid}{group}} ||
            (exists($known{$pid}) && $known{$pid} eq $all->{$pid}{identity});
    }
    my $changed = 1;
    while ($changed) {
        $changed = 0;
        for my $pid (keys %$all) {
            if (!$selected{$pid} && $selected{$all->{$pid}{parent}}) {
                $selected{$pid} = 1; $changed = 1;
            }
        }
    }
    delete $selected{$$};
    for my $pid (keys %selected) {
        $known{$pid} = $all->{$pid}{identity};
        # Retain observed session/group leaders as well as PIDs. A member may
        # fork between measurement and STOP; its child's group survives reparent.
        $groups{$pid} = $all->{$pid}{identity} if $all->{$pid}{group} == $pid;
    }
    return grep { !$all->{$_}{zombie} } keys %selected;
}

sub reap {
    return if $freebsd; # native owner forwards payload status; quiesce waits owner
    return if defined $child_status;
    my $got = waitpid($leader, WNOHANG);
    $child_status = $? if $got == $leader;
}

sub signal_verified {
    my ($signal, $all) = @_;
    if ($freebsd) {
        $signal eq 'TERM' or die "unsupported reaper signal operation";
        reaper_command('T');
        reaper_line(monotonic_time() + $observation_budget_ms / 1000) eq "TERM 1\n"
            or die "reaper TERM failed";
        return members($all);
    }
    my @live = members($all);
    # A negative group signal requires a still-observed leader identity. When
    # a group leader is gone, signal only individually validated descendants.
    for my $group (keys %groups) {
        next unless exists($all->{$group}) &&
            $all->{$group}{identity} eq $groups{$group};
        kill $signal, -$group;
    }
    kill $signal, @live if @live;
    return @live;
}

sub quiesce {
    return reaper_quiesce() if $freebsd;
    my $empty = 0;
    for (1..100) {
        # Darwin sysctl birth identities suffice for cleanup. A denied RSS or
        # getsid detail must not prevent fresh validation of retained groups.
        my $all = eval { snapshot(1) };
        if (!$all) {
            alarm 0;
            # The direct child is not reaped until all signaling is finished,
            # so its PID anchors this group even when measurement is unavailable.
            # No cached escaped PID or PGID is safe to signal without validation.
            kill 'KILL', -$leader;
            kill 'KILL', $leader;
            return 0;
        }
        my @live = signal_verified('STOP', $all);
        if (@live) {
            # Discover children forked just before STOP while their parents
            # remain alive/frozen, before KILL can reparent them.
            my $frozen = eval { snapshot(1) };
            if (!$frozen) {
                alarm 0;
                kill 'KILL', -$leader;
                kill 'KILL', $leader;
                return 0;
            }
            signal_verified('KILL', $frozen);
        }
        $empty = @live ? 0 : $empty + 1;
        return !$identity_lost if $empty >= 3;
        sleep 0.02;
    }
    return 0;
}

# Same selected live members as RSS; sequential observations share the bounded
# sample window, not an atomic snapshot. Peak is max of CURRENT tree sums.
sub observe_phys_footprint {
    my ($all, @live) = @_;
    return 0 unless $opt{'max-phys-footprint-kib'};
    my $sum = 0;
    for my $pid (@live) {
        defined($all->{$pid}{phys_footprint})
            or die "missing live process footprint";
        my $current = $all->{$pid}{phys_footprint};
        $sum += $current;
        $peak_single_phys_footprint = $current
            if !defined($peak_single_phys_footprint) || $current > $peak_single_phys_footprint;
    }
    ++$phys_footprint_samples;
    $peak_phys_footprint = $sum
        if !defined($peak_phys_footprint) || $sum > $peak_phys_footprint;
    return $sum >= $opt{'max-phys-footprint-kib'};
}

sub read_small_file {
    my ($path) = @_;
    open(my $fh, '<', $path) or return undef;
    local $/;
    my $text = <$fh>;
    close($fh);
    return $text;
}

# Dedicated cgroup v2: every live member is charged to the watchdog's own
# cgroup, and that cgroup holds nothing else except the watchdog, its ancestor
# chain (launcher shells, outer watchdogs: an overcount, never an undercount),
# zombies, and children forked by a member since the snapshot. memory.stat
# anon + shmem charges each page once. File pages are excluded: they are
# reclaimable and charged to whichever cgroup first read them (a scoped
# compiler measured file_mapped=0 with its binary text resident). undef =
# not dedicated or unreadable.
# A task gone from /proc, released mid-read (IDs 0 -1 -1, see observe_proc_task)
# or in state X / single-threaded Z holds no memory. A thread-group leader in
# state Z with num_threads > 1 still has live sibling threads sharing its mm.
# comm may contain ") Z ", so anchor on the LAST ")" like parse_proc_stat_record.
sub proc_task_exited {
    my ($pid) = @_;
    my $stat = read_small_file("/proc/$pid/stat");
    return 1 if !defined($stat) || $stat =~ /\A\d+ \(.*\) \S 0 -1 -1 /s;
    my ($state, $threads) = $stat =~ /\A\d+ \(.*\) (\S) (?:\S+ ){16}(\d+) /s;
    return 0 if defined($state) && $state eq 'Z' && defined($threads) && $threads > 1;
    return defined($state) && ($state eq 'Z' || $state eq 'X') ? 1 : 0;
}

sub cgroup_charge_kib {
    my ($all, @live) = @_;
    return undef unless $^O eq 'linux';
    my ($path) = (read_small_file('/proc/self/cgroup') // '') =~ m{^0::(/[^\n]*)$}m;
    return undef if !defined($path) || $path eq '/';
    my $dir = "/sys/fs/cgroup$path";
    my $procs = read_small_file("$dir/cgroup.procs");
    return undef unless defined $procs;
    my %in = map { $_ => 1 } grep { /\A[0-9]+\z/ } split /\s+/, $procs;
    for my $pid (@live) {
        next if $in{$pid};
        # Exited since the snapshot (gone, or a zombie already uncharged).
        next if proc_task_exited($pid);
        return undef;  # alive and charged elsewhere: cgroup would undercount
    }
    my %member = map { $_ => 1 } @live;
    my %allowed = %member;
    my %seen;
    for (my $pid = $$; $pid > 0 && exists($all->{$pid}) && !$seen{$pid}++; $pid = $all->{$pid}{parent}) {
        $allowed{$pid} = 1;
    }
    for my $pid (keys %in) {
        next if $allowed{$pid};
        if (exists $all->{$pid}) {
            next if $all->{$pid}{zombie};
            return undef;
        }
        my $stat = read_small_file("/proc/$pid/stat");
        next if !defined($stat) || $stat =~ /\A\d+ \(.*\) \S 0 -1 -1 /s;  # exited: holds no memory
        my ($parent) = $stat =~ /\A\d+ \(.*\) \S (\d+) /s;
        return undef unless defined($parent) && $member{$parent};
    }
    my $memory = read_small_file("$dir/memory.stat");
    return undef unless defined $memory;
    my ($anon) = $memory =~ /^anon (\d+)$/m;
    my ($shmem) = $memory =~ /^shmem (\d+)$/m;
    # Dirty/writeback file pages (e.g. a linker writing its output through
    # mmap) are not quickly reclaimable, so they stay charged.
    my ($dirty) = $memory =~ /^file_dirty (\d+)$/m;
    my ($writeback) = $memory =~ /^file_writeback (\d+)$/m;
    return undef unless defined($anon) && defined($shmem) && defined($dirty) && defined($writeback);
    return int(($anon + $shmem + $dirty + $writeback) / 1024);
}

# Pss splits each shared page among its sharers. ~56 ms per 8 GiB process,
# so it is read only to confirm a summed-RSS breach, never per sample.
sub pss_charge_kib {
    my (@live) = @_;
    return undef unless $^O eq 'linux';
    my $sum = 0;
    for my $pid (@live) {
        my $rollup = read_small_file("/proc/$pid/smaps_rollup");
        if (!defined($rollup) || $rollup eq '') {
            my $stat = read_small_file("/proc/$pid/stat");
            if (defined($stat)) {
                my ($state, $threads) = $stat =~ /\A\d+ \(.*\) (\S) (?:\S+ ){16}(\d+) /s;
                if (defined($state) && $state eq 'Z' && defined($threads) && $threads > 1 &&
                    opendir(my $tdh, "/proc/$pid/task")) {
                    for my $tid (grep { /\A[0-9]+\z/ && $_ ne $pid } readdir($tdh)) {
                        my $cand = read_small_file("/proc/$pid/task/$tid/smaps_rollup");
                        if (defined($cand) && $cand ne '') {
                            $rollup = $cand;
                            last;
                        }
                    }
                    closedir($tdh);
                }
            }
        }
        if (!defined($rollup) || $rollup eq '') {
            next if proc_task_exited($pid);  # exited since the snapshot
            return undef;
        }
        # Match the cgroup source: clean file pages are reclaimable and not
        # charged; anon + shmem + dirty file pages are. min(Pss_File, Pss_Dirty)
        # bounds dirty file pages from above, so this never undercounts.
        # Kernels without the split fields fall back to full Pss.
        my ($anon) = $rollup =~ /^Pss_Anon:\s+(\d+) kB$/m;
        my ($file) = $rollup =~ /^Pss_File:\s+(\d+) kB$/m;
        my ($shmem) = $rollup =~ /^Pss_Shmem:\s+(\d+) kB$/m;
        my ($dirty) = $rollup =~ /^Pss_Dirty:\s+(\d+) kB$/m;
        if (defined($anon) && defined($file) && defined($shmem) && defined($dirty)) {
            $sum += $anon + $shmem + ($file < $dirty ? $file : $dirty);
            next;
        }
        my ($pss) = $rollup =~ /^Pss:\s+(\d+) kB$/m;
        return undef unless defined $pss;
        $sum += $pss;
    }
    return $sum;
}

# Called only when summed RSS is at or over the enforced cap. Returns true when
# the deduplicated charge is also over it. Without an accurate source the
# summed RSS itself decides, exactly as before.
sub charge_over_cap {
    my ($all, $rss, @live) = @_;
    my $confirm_started = monotonic_time();
    my ($kib, $source);
    if ($charge_source_allowed{cgroup}) {
        $kib = eval { cgroup_charge_kib($all, @live) };
        charge_error('cgroup', $@) if $@;
    }
    $source = 'cgroup' if defined $kib;
    if (!defined($kib) && $charge_source_allowed{pss}) {
        $kib = eval { pss_charge_kib(@live) };
        charge_error('pss', $@) if $@;
        $source = 'pss' if defined $kib;
    }
    ($kib, $source) = ($rss, 'summed-rss') unless defined $kib;
    my $cost_ms = (monotonic_time() - $confirm_started) * 1000;
    $charge_confirm_max_ms = $cost_ms if $cost_ms > $charge_confirm_max_ms;
    ++$charge_confirmations;
    ($charge_source, $charge_last) = ($source, $kib);
    $peak_charge = $kib if $kib > $peak_charge;
    return 1 if $kib >= $opt{'max-rss-kib'};
    ++$charge_vetoes;
    return 0;
}

# A source that dies falls through like an unreadable one, but is recorded.
sub charge_error {
    my ($source, $error) = @_;
    $error =~ s/\s+/ /g;
    $charge_error = "$source: $error";
}

sub charge_receipt {
    return "charge_source=$charge_source\ncharge_metric=" .
        ($charge_source eq 'cgroup' ? 'cgroup_memory_stat_anon_shmem_file_dirty_writeback' :
         $charge_source eq 'pss' ? 'smaps_rollup_pss_anon_shmem_dirtyfile_sum' :
         $charge_source eq 'summed-rss' ? 'proc_rss_tree_sum' : 'unconfirmed') . "\n" .
        "charge_last_kib=$charge_last\npeak_charge_kib=$peak_charge\n" .
        "charge_confirmations=$charge_confirmations\ncharge_vetoes=$charge_vetoes\n" .
        sprintf("charge_confirm_max_ms=%.1f\n", $charge_confirm_max_ms) .
        "charge_error=$charge_error\n";
}

sub phys_footprint_receipt {
    return "phys_footprint_cap_enforced=0\nphys_footprint_metric=disabled\n"
        unless $opt{'max-phys-footprint-kib'};
    return "phys_footprint_cap_enforced=1\nmax_phys_footprint_kib=$opt{'max-phys-footprint-kib'}\n" .
        "peak_phys_footprint_kib=" . (defined($peak_phys_footprint) ? $peak_phys_footprint : 'unavailable') . "\n" .
        "peak_single_phys_footprint_kib=" . (defined($peak_single_phys_footprint) ? $peak_single_phys_footprint : 'unavailable') . "\n" .
        "phys_footprint_samples=$phys_footprint_samples\n" .
        "phys_footprint_metric=darwin_ri_phys_footprint_current_tree_sum\n" .
        "phys_footprint_sample_semantics=sequential_current_values_within_bounded_observation_window\n";
}

sub receipt {
    my ($status, $code, $quiet, $primary_status, $primary_code) = @_;
    $primary_status //= $status;
    $primary_code //= $code;
    if ($freebsd) {
        $extra_receipt .= "reaper_pid=$leader\nreaper_birth=$reaper_identity\n" .
            "payload_pid=$reaper_payload\ncross_session_owned_peak=$reaper_cross_session\n" .
            "reaper_reservation_retained=$reaper_retained\n" .
            "reaper_owner_wait_status=$reaper_owner_wait_status\n";
    }
    my $body = "status=$status\nexit_status=$code\nroot_pid=$leader\n" .
        "primary_status=$primary_status\nprimary_exit_status=$primary_code\n" .
        "max_rss_kib=$opt{'max-rss-kib'}\npeak_rss_kib=$peak\nsamples=$samples\n" .
        phys_footprint_receipt() . charge_receipt() .
        "budget_scope=$opt{'budget-scope'}\nbudget_ceiling_kib=$budget_ceiling_kib\n" .
        "aggregate_workers=" . ($opt{'aggregate-workers'} // 0) . "\n" .
        "compiler_jobs=$compiler_jobs\nhost_total_kib=$host_total_kib\n" .
        "host_total_source=$host_total_source\n" . ceiling_receipt() .
        "cap_source=$opt{'cap-source'}\ncap_bound=$opt{'cap-bound'}\n" .
        "interval_ms=$opt{'interval-ms'}\nsample_gap_max_ms=$sample_gap_max_ms\n" .
        "observation_budget_ms=$observation_budget_ms\n" .
        "observation_budget_strikes=$observation_budget_strikes\n" .
        "sample_duration_max_ms=$sample_duration_max_ms\nsample_overruns=$sample_overruns\n" .
        "sample_budget_exceeded=$sample_budget_exceeded\n" .
        "sample_budget_consecutive_max=$sample_budget_consecutive_max\n" .
        "measurement_budget_complete=" .
        ($sample_budget_exceeded ? 0 : 1) . "\n" .
        "observation_failure_mode=$opt{'observation-failure-mode'}\n" .
        "independent_cgroup=" . ($opt{'independent-cgroup'} // '') . "\n" .
        "independent_cgroup_checks=$independent_checks\n" .
        "independent_memory_max_bytes=" . ($independent_max_bytes // 'unavailable') . "\n" .
        "independent_oom_kills=$independent_oom_kills\n" .
        observation_receipt() .
        "observer_backend=$observer_backend\nobserver_path=" . ($observer_path // '') . "\n" .
        "observer_sha256=" . ($observer_sha // '') . "\n" .
        "observer_source_sha256=" . ($observer_source_sha // '') . "\n" .
        "observer_policy_header_sha256=" . ($observer_policy_sha // '') . "\n" .
        "observer_starts=$observer_starts\nobserver_errors=$observer_errors\n" .
        "observer_restarts=" . ($observer_starts ? $observer_starts - 1 : 0) . "\n" .
        "observer_last_pid=$observer_last_pid\n" .
        "containment_scope=$containment_scope\n" .
        "hard_memory_limit=0\nquiescent=$quiet\n" .
        "rss_cap_mode=$opt{'rss-cap-mode'}\nrss_cap_enforced=" .
        ($opt{'rss-cap-mode'} eq 'enforce' ? 1 : 0) . "\n" .
        "rss_limit_kib=" . ($opt{'rss-cap-mode'} eq 'enforce' ? $opt{'max-rss-kib'} : 'unlimited') . "\n" .
        "session_id=$session_id\nsession_checks=$session_checks\n" .
        "session_mode=$opt{'session-mode'}\nsession_admission=$session_admission\n" .
        "scope_group=$opt{'scope-group'}\n" .
        "parent_session_admission_sha256=$parent_admission_sha\n" .
        "ordinary_compile_rss_target_bytes=1000000000\n" .
        "session_helper=" . ($session_helper // '') . "\n" .
        "session_helper_sha256=" . ($helper_sha // '') . "\n" .
        "session_helper_source_sha256=" . ($helper_source_sha // '') . "\n" .
        "session_helper_integrity=" . ($helper_failed ? 'failed' : $helper_installed ? 'verified' : 'unverified') . "\n" .
        "unexpected_session_pids=" . join(',', sort {$a <=> $b} keys %unexpected_sid) . "\n" . $extra_receipt;
    print STDERR $body if $code == 88 || $code == 89 || $code == 90;
    # W21 (2026-11-22): one explicit verdict line after the ~100-line body, so
    # a cap kill is never read as an anonymous job-terminate / exit 88.
    # Consumers grep '^rss-guard: (rss|phys-footprint)-cap-exceeded cap_kib='.
    if ($status eq 'rss-cap-exceeded' || $status eq 'phys-footprint-cap-exceeded') {
        my ($cap_kib, $peak_kib) = $status eq 'rss-cap-exceeded'
            ? ($opt{'max-rss-kib'}, $peak)
            : ($opt{'max-phys-footprint-kib'}, $peak_phys_footprint // 'unavailable');
        print STDERR "rss-guard: $status cap_kib=$cap_kib peak_kib=$peak_kib " .
            ($status eq 'rss-cap-exceeded' ? "charge_source=$charge_source charge_kib=$charge_last " : '') .
            "(process tree killed by the enforced RSS cap, not a timeout; " .
            "cap_source=$opt{'cap-source'} cap_bound=$opt{'cap-bound'})\n";
    }
    if (defined $opt{receipt}) {
        my $tmp = "$opt{receipt}.tmp.$$";
        open(my $fh, '>', $tmp) or die "rss-guard: cannot write receipt\n";
        print $fh $body;
        close($fh) && rename($tmp, $opt{receipt}) or die "rss-guard: cannot publish receipt\n";
    }
}

# Workload startup boundary (identity unit tests exercise functions above it).
if ($opt{'observation-failure-mode'} eq 'diagnostic') {
    if (!eval { verify_independent_cgroup(); 1 }) {
        my $failure = $@;
        $failure =~ s/\s+/ /g;
        refuse_policy($failure);
    }
} elsif ($explicit{'independent-cgroup'}) {
    refuse_policy('independent cgroup requires explicit diagnostic observation mode');
}
if (!eval { install_session_helper(); install_observer(); 1 }) {
    alarm 0;
    stop_observer();
    warn "rss-guard: session installation failed: $@\n";
    receipt('session-helper-install-failed', 89, 1);
    exit 89;
}
if ($windows) {
    my @outcome = eval { windows_job_workload() };
    if (!@outcome) {
        warn "rss-guard: job supervision failed: $@\n";
        @outcome = ($helper_failed ? 'session-helper-invalid' : 'rss-measurement-failed', 89, 0);
    }
    my ($status, $code, $quiet) = @outcome;
    receipt($status, $code, $quiet);
    exit $code;
}
if (getppid() != $controller_pid) {
    stop_observer();
    receipt('controller-exited', 143, 1);
    exit 143;
}
$started = monotonic_time();
pipe(my $gate_read, my $gate_write) or die "rss-guard: pipe failed\n";
my $reaper_reply_write;
if ($freebsd) {
    pipe($reaper_read, $reaper_reply_write) or die "rss-guard: reaper pipe failed\n";
    $reaper_write = $gate_write;
}
$leader = fork();
defined($leader) or die "rss-guard: fork failed\n";
if ($leader == 0) {
    $SIG{PIPE} = $workload_sigpipe;
    close($observer_read) if $observer_read;
    close($observer_write) if $observer_write;
    close $gate_write;
    close $reaper_read if $freebsd;
    if ($session_id) { setpgid(0, 0) == 0 or POSIX::_exit(89) }
    else { defined(setsid()) && getpgrp() == $$ or POSIX::_exit(89) }
    $ENV{SIMPLE_BOOTSTRAP_RSS_CAP_MODE} = $opt{'rss-cap-mode'};
    $ENV{SIMPLE_BOOTSTRAP_SESSION_ID} = $session_id || $$;
    $ENV{SIMPLE_BOOTSTRAP_SESSION_EXEC} = $session_helper;
    if ($freebsd) {
        fcntl($gate_read, F_SETFD, 0) && fcntl($reaper_reply_write, F_SETFD, 0)
            or POSIX::_exit(89);
        exec {$session_helper} $session_helper, '--reaper-owner', fileno($gate_read),
            fileno($reaper_reply_write), $observation_budget_ms, '--', @ARGV or POSIX::_exit(127);
    }
    if ($observer_path) {
        $ENV{SIMPLE_BOOTSTRAP_PROCESS_OBSERVER} = $observer_path;
        $ENV{SIMPLE_BOOTSTRAP_PROCESS_OBSERVER_SHA256} = $observer_sha;
    }
    my $go;
    sysread($gate_read, $go, 1) == 1 && $go eq 'G' or POSIX::_exit(89);
    close $gate_read;
    exec { $ARGV[0] } @ARGV or POSIX::_exit(127);
}
close $gate_read;
close $reaper_reply_write if $freebsd;
$session_id ||= $leader;
$SIG{TERM} = sub { $interrupted = 143 };
$SIG{INT} = sub { $interrupted = 130 };
$SIG{HUP} = sub { $interrupted = 129 };
$SIG{PIPE} = 'IGNORE';
my ($status, $code) = ('complete', 0);
$released = 0;
while (1) {
    my $sample_started = monotonic_time();
    my $gap = $previous_sample ? ($sample_started - $previous_sample) * 1000 : 0;
    $sample_gap_max_ms = $gap if $gap > $sample_gap_max_ms;
    $previous_sample = $sample_started;
    my $all = eval { snapshot() };
    if (!$all) {
        alarm 0;
        warn "rss-guard: measurement failed: $@\n";
        ($status, $code) = ($helper_failed ? 'session-helper-invalid' : 'rss-measurement-failed', 89); last;
    }
    $last = $all;
    if ($independent_oom_kills) { ($status, $code) = ('independent-memory-oom', 137); last }
    if (%unexpected_sid) { ($status, $code) = ('bootstrap-session-escaped', 90); last }
    my @live = members($all);
    my $rss = 0; $rss += $all->{$_}{rss} for @live;
    $peak = $rss if $rss > $peak;
    my $footprint_breach = eval { observe_phys_footprint($all, @live) };
    if ($@) { ($status, $code) = ('phys-footprint-measurement-failed', 89); last }
    if ($opt{'rss-cap-mode'} eq 'enforce' && $rss >= $opt{'max-rss-kib'} &&
        charge_over_cap($all, $rss, @live)) {
        ($status, $code) = ('rss-cap-exceeded', 88); last;
    }
    if ($footprint_breach) { ($status, $code) = ('phys-footprint-cap-exceeded', 88); last }
    my $controller_lost = getppid() != $controller_pid;
    if (!$released && $controller_lost) {
        $interrupted = 143;
        ($status, $code) = ('controller-exited', 143); last;
    }
    if (!$released) {
        # Both successful sampling and confirmed session isolation are required
        # before releasing exec. A child failure cannot launch unguarded work.
        if (exists($all->{$leader}) && $all->{$leader}{group} == $leader && $session_root_confirmed) {
            if (!eval { publish_session_admission(); 1 }) {
                ($status, $code) = ('session-admission-failed', 89); last;
            }
            syswrite($gate_write, 'G', 1) == 1 or do {
                ($status, $code) = ('rss-startup-failed', 89); last;
            };
            close $gate_write unless $freebsd;
            $released = 1;
        } elsif (monotonic_time() - $started >= 2) {
            ($status, $code) = ('rss-startup-failed', 89); last;
        }
    }
    if ($interrupted) { ($status, $code) = ('interrupted', $interrupted); last }
    if ($opt{'timeout-seconds'} && monotonic_time() - $started >= $opt{'timeout-seconds'}) {
        ($status, $code) = ('timeout', 124); last;
    }
    # Keep the direct child unreaped as the root PGID identity anchor. A
    # zombie is completion evidence; obtain its exact wait status after cleanup.
    last if ($freebsd && defined($child_status)) || (exists($all->{$leader}) && $all->{$leader}{zombie});
    # Preserve an already completed workload's result above. Only an active
    # workload loses its authority when its controller exits; use the same
    # TERM/grace/quiescence path as explicit cancellation.
    if ($controller_lost) {
        $interrupted = 143;
        ($status, $code) = ('controller-exited', 143); last;
    }
    my $remaining = $opt{'interval-ms'} / 1000 - (monotonic_time() - $sample_started);
    sleep($remaining) if $remaining > 0;
}
close $gate_write unless $released || $freebsd;
# Cleanup may fail closed after an RSS breach or timeout. Preserve the cause
# that triggered cleanup so its final containment verdict cannot erase it.
my ($primary_status, $primary_code) = $status eq 'complete' ? () : ($status, $code);
if ($code == 124 || $interrupted) {
    # Preserve the timeout wrapper's TERM/grace contract for artifact flushing.
    # RSS breaches use immediate STOP/KILL because allocations must stop.
    my $term_snapshot = eval { snapshot() };
    if ($term_snapshot && eval { signal_verified('TERM', $term_snapshot); 1 }) { }
    else { alarm 0; ($status, $code) = ('rss-measurement-failed', 89) }
    my $grace_end = monotonic_time() + $opt{'term-grace-seconds'};
    while (monotonic_time() < $grace_end) {
        my $all = eval { snapshot() };
        if (!$all) { alarm 0; ($status, $code) = ('rss-measurement-failed', 89); last }
        my @live = members($all);
        last unless @live;
        my $rss = 0; $rss += $all->{$_}{rss} for @live;
        $peak = $rss if $rss > $peak;
        my $footprint_breach = eval { observe_phys_footprint($all, @live) };
        if ($@) { ($status, $code) = ('phys-footprint-measurement-failed', 89); last }
        if ($opt{'rss-cap-mode'} eq 'enforce' && $rss >= $opt{'max-rss-kib'} &&
            charge_over_cap($all, $rss, @live)) { ($status, $code) = ('rss-cap-exceeded', 88); last }
        if ($footprint_breach) { ($status, $code) = ('phys-footprint-cap-exceeded', 88); last }
        sleep 0.02;
    }
}
my $quiet = quiesce();
stop_observer();
for (1..100) { reap(); last if defined $child_status; sleep 0.02 }
if ($status eq 'complete' && defined $child_status) {
    $code = ($child_status & 127) ? 128 + ($child_status & 127) : $child_status >> 8;
    ($primary_status, $primary_code) = ($status, $code);
}
$quiet = 0 unless defined $child_status;
if (!$quiet && $code != 89) { ($status, $code) = ('rss-containment-unverified', 89) }
if ($opt{'observation-failure-mode'} eq 'diagnostic') {
    my $checked = eval { $independent_oom_kills = independent_oom_count(); 1 };
    if (!$checked) { ($status, $code) = ('independent-guard-unverified', 89) }
    elsif ($independent_oom_kills && !$code) { ($status, $code) = ('independent-memory-oom', 137) }
    elsif ($status eq 'complete' && $sample_budget_exceeded) { $status = 'diagnostic-incomplete' }
}
receipt($status, $code, $quiet, $primary_status, $primary_code);
exit $code;
