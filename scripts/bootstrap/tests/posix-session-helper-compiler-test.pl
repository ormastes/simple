use strict;
use warnings;
use Test::More;
# The POSIX RSS-watchdog session helper is built by clang + lld, never `cc`
# (GCC on some hosts) and never mold (8 GiB address-space reservation).
# doc/08_tracking/bug/rss_watchdog_session_helper_cc_gcc_mold_vm_cap_2026-12-15.md
my $watchdog = 'scripts/resource/process-tree-rss-watchdog.pl';
open my $f, '<', $watchdog or die $!;
my $source = do { local $/; <$f> };
for my $name ('posix_helper_compile_command', 'compiler_identity') {
    my ($fn) = $source =~ /(sub \Q$name\E \{.*?\n\})/s;
    die "missing $name" unless $fn;
    eval $fn; die $@ if $@;
}
my ($install) = $source =~ /(sub install_session_helper \{.*?\n\})/s;
die 'missing install_session_helper' unless $install;
unlike($install, qr/\|\|\s*'cc'/, 'no bare cc fallback');
like($install, qr/\$ENV\{CC\} \|\| 'clang'/, 'CC (admitted clang) or clang');
like($install, qr/run_compiler\(posix_helper_compile_command\(/, 'helper argv comes from the clang selector');

is_deeply([posix_helper_compile_command('/opt/llvm/bin/clang', 'linux', "clang version 23.1.0\n")],
    ['/opt/llvm/bin/clang', '-O2', '-fuse-ld=lld'], 'linux: admitted clang + lld');
is_deeply([posix_helper_compile_command('clang', 'freebsd', "FreeBSD clang version 19.1.7\n")],
    ['clang', '-O2', '-fuse-ld=lld'], 'freebsd: clang + lld');
is_deeply([posix_helper_compile_command('clang', 'darwin', "Apple clang version 17.0.0\n")],
    ['clang', '-O2'], 'darwin: Mach-O keeps the system linker');
ok(!eval { posix_helper_compile_command('cc', 'linux', "cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0\n"); 1 },
    'GCC identity refused');
like($@, qr/not clang/, 'GCC refusal names the rule');

my $helper_source = 'scripts/bootstrap/bootstrap-session-exec.c';
my $clang = $ENV{CC} || 'clang';
SKIP: {
    skip 'not an ELF POSIX host', 3 if $^O eq 'darwin' || $^O =~ /\A(?:msys|cygwin|MSWin32)\z/;
    my $identity = eval { compiler_identity($clang) };
    skip "no clang ($clang)", 3 unless defined $identity && $identity =~ /clang/i;
    my @argv = posix_helper_compile_command($clang, $^O, $identity);
    my $dir = "build/tmp/posix-session-helper-compiler-test.$$";
    system('mkdir', '-p', $dir) == 0 or die 'mkdir';
    # The Stage 3 per-process VM cap (SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB=6144).
    is(system('sh', '-c', 'ulimit -v 6291456 && exec "$@"', 'sh', @argv, $helper_source, '-o', "$dir/vm"), 0,
        'links under a 6 GiB virtual-memory cap');
    ok(-x "$dir/vm", 'helper produced under the VM cap');
    SKIP: {
        skip 'systemd-run --user unavailable', 1
            unless system('sh', '-c', 'command -v systemd-run >/dev/null && systemd-run --user --scope -q true >/dev/null 2>&1') == 0;
        is(system('systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=6G', @argv, $helper_source, '-o', "$dir/cg"), 0,
            'links under a 6 GiB cgroup memory cap');
    }
    system('rm', '-rf', $dir);
}
done_testing();
