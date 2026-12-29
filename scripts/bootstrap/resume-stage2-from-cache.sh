#!/bin/sh
# Resume Stage 2 in a fresh output through the canonical bootstrap while cloning
# its content-addressed native cache. This wrapper deliberately does not
# reproduce sanity, receiver, transcript, or admission-receipt logic: a second
# implementation of those contracts can silently certify a different command.
set -eu
umask 077

usage() {
    echo "usage: $0 OUTPUT_DIR" >&2
    exit 64
}

resume_fail() {
    echo "resume-stage2: refusal: $1" >&2
    exit 1
}

canonical_directory() {
    [ -d "$1" ] && [ ! -L "$1" ] || return 1
    resume_physical=$(CDPATH= cd -- "$1" && pwd -P) || return 1
    [ "$resume_physical" = "$1" ] || return 1
    printf '%s\n' "$resume_physical"
}

regular_file() {
    [ -f "$1" ] && [ ! -L "$1" ]
}

transcript_executable() {
    awk '
        /^executable:[0-9]+:/ {
            declared=$0
            sub(/^executable:/, "", declared)
            sub(/:.*/, "", declared)
            payload=$0
            sub(/^executable:[0-9]+:/, "", payload)
            if (length(payload) != declared) exit 2
            count++
            value=payload
        }
        END { if (count != 1) exit 1; print value }
    ' "$1"
}

transcript_explicit_env_names() {
    awk '
        /^explicit-env:[0-9]+:/ {
            declared=$0
            sub(/^explicit-env:/, "", declared)
            sub(/:.*/, "", declared)
            payload=$0
            sub(/^explicit-env:[0-9]+:/, "", payload)
            if (length(payload) != declared ||
                payload !~ /^[A-Z_][A-Z0-9_]*=/) exit 2
            name=payload
            sub(/=.*/, "", name)
            if (seen[name]++) exit 2
            names = names (names == "" ? "" : " ") name
        }
        END { if (names == "") exit 1; print names }
    ' "$1"
}

transcript_frontend_env_names() {
    # run_transcribed prepends these owner-controlled rows after the builder's
    # canonical env check. Recognize the complete policy, never arbitrary names.
    resume_frontend_names=$(transcript_explicit_env_names "$1") || return 1
    case " $resume_frontend_names " in
        *' SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB '*|*' SIMPLE_HIR_SHARD_WORKER_KB '*|\
        *' SIMPLE_PARSE_SHARD_WORKER_KB '*|*' SIMPLE_PARSE_SHARD_MAX '*|*' SIMPLE_SHARD_MEM_CLAMP '*) ;;
        *) return 0 ;;
    esac
    resume_frontend_budget=$(bootstrap_stage3_transcript_explicit_env_value \
        "$1" SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB) || return 1
    case "$resume_frontend_budget" in ''|*[!0-9]*) return 1 ;; esac
    case "$2" in
        *-pc-windows-msvc|*-pc-windows-gnu)
            # Use the producer's scheduling-share validation and fixed values.
            # Its default maximum is distinct from the enclosing RSS ceiling.
            resume_frontend_rows=$(bootstrap_stage3_windows_frontend_environment \
                3000000 monitor "$resume_frontend_budget") || return 1
            for resume_frontend_row in $resume_frontend_rows; do
                resume_frontend_name=${resume_frontend_row%%=*}
                [ "$(bootstrap_stage3_transcript_explicit_env_value "$1" "$resume_frontend_name")" = \
                    "${resume_frontend_row#*=}" ] || return 1
            done
            printf '%s\n' 'SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB SIMPLE_HIR_SHARD_WORKER_KB SIMPLE_PARSE_SHARD_WORKER_KB SIMPLE_PARSE_SHARD_MAX SIMPLE_SHARD_MEM_CLAMP'
            ;;
        *) printf '%s\n' SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB ;;
    esac
}

[ "$#" = 1 ] || usage
case "$1" in
    /*) ;;
    *) echo "resume-stage2: OUTPUT_DIR must be absolute" >&2; exit 64 ;;
esac
case "$1" in *'
'*) resume_fail "OUTPUT_DIR contains a newline" ;; esac

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
root=$(CDPATH= cd -- "$script_dir/../.." && pwd -P)
output=$(canonical_directory "$1") ||
    resume_fail "output directory is missing, symlinked, or non-canonical"
case "$output" in
    "$root"/build/*) ;;
    *) resume_fail "output directory must be below the worktree build directory" ;;
esac

facade="$root/scripts/check/lib/bootstrap-stage3-provenance.shs"
canonical_bootstrap="$root/scripts/bootstrap/bootstrap-from-scratch.sh"
regular_file "$facade" || resume_fail "Stage 3 provenance facade is missing"
regular_file "$canonical_bootstrap" || resume_fail "canonical bootstrap is missing"
BOOTSTRAP_STAGE3_FACADE_PATH=$facade
BOOTSTRAP_STAGE3_VERSION_ROOT=$root
export BOOTSTRAP_STAGE3_FACADE_PATH BOOTSTRAP_STAGE3_VERSION_ROOT
. "$facade"
PORTABLE_LOCK_ATOMIC_HELPER_PATH="$root/scripts/check/lib/portable-hardlink-lock.pl"
export PORTABLE_LOCK_ATOMIC_HELPER_PATH
. "$root/scripts/check/lib/portable-process-lock.shs"
. "$script_dir/stage2-cache-clone.shs"

# Use the canonical output lock while reading the prior run. A live bootstrap
# must not mutate its cache or transcript midway through validation/copying.
source_lock_root="$(dirname -- "$output")/.simple-bootstrap-locks"
source_lock_name="output-$(bootstrap_stage3_args_sha256 "$output")"
portable_lock_acquire "$source_lock_root" "$source_lock_name" 0 ||
    resume_fail "source output is owned by another bootstrap"
source_lock=$PORTABLE_LOCK_HANDLE
trap 'portable_lock_release "$source_lock"' EXIT
trap 'exit 1' HUP INT TERM

platform=$(bootstrap_stage3_host_platform) ||
    resume_fail "unsupported host platform"
# Match the canonical constructor and Stage 3 resume, independently of the
# transcript: accepting its spelling would permit a non-canonical output.
exe_suffix=
case "$platform" in
    *-pc-windows-msvc|*-pc-windows-gnu) exe_suffix=.exe ;;
esac
stage2_dir="$output/stage2/$platform"
stage3_dir="$output/stage3/$platform"
cache="$stage3_dir/stage2-native-cache"
runtime="$stage3_dir/stage2-runtime-authority"
transcript="$stage3_dir/stage2-command.transcript"
canonical="$stage2_dir/simple$exe_suffix"
admitted="$stage3_dir/stage2-admitted/simple$exe_suffix"
runtime_compiler="$runtime/simple$exe_suffix"

canonical_directory "$stage2_dir" >/dev/null ||
    resume_fail "Stage 2 directory is missing, symlinked, or non-canonical"
canonical_directory "$stage3_dir" >/dev/null ||
    resume_fail "Stage 3 directory is missing, symlinked, or non-canonical"
canonical_directory "$cache" >/dev/null ||
    resume_fail "stage2-native-cache is missing, symlinked, or non-canonical"
canonical_directory "$runtime" >/dev/null ||
    resume_fail "stage2-runtime-authority is missing, symlinked, or non-canonical"
regular_file "$transcript" || resume_fail "Stage 2 command transcript is missing"
regular_file "$runtime_compiler" || resume_fail "frozen runtime compiler is missing"
[ ! -e "$canonical" ] && [ ! -L "$canonical" ] ||
    resume_fail "canonical Stage 2 output already exists"
[ ! -e "$admitted" ] && [ ! -L "$admitted" ] ||
    resume_fail "an admitted Stage 2 output already exists"

# A cache resume is meaningful only when the prior run produced at least one
# content-addressed cache scope. Symlinks are not cache authority.
if find "$cache" -type l -print -quit | grep -q .; then
    resume_fail "stage2-native-cache contains a symlink"
fi
find "$cache" -type f -name .cache_scope -print -quit | grep -q . ||
    resume_fail "stage2-native-cache contains no completed scope"

target=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --target) ||
    resume_fail "target missing from transcript"
backend=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --backend) ||
    resume_fail "backend missing from transcript"
mode=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --mode) ||
    resume_fail "mode missing from transcript"
threads=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --threads) ||
    resume_fail "thread count missing from transcript"
transcript_cache=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --cache-dir) ||
    resume_fail "cache path missing from transcript"
transcript_runtime=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --runtime-path) ||
    resume_fail "runtime path missing from transcript"
transcript_output=$(bootstrap_stage3_transcript_argv_value_after "$transcript" -o) ||
    resume_fail "output path missing from transcript"
transcript_bundle=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --runtime-bundle) ||
    resume_fail "runtime bundle missing from transcript"
transcript_entry=$(bootstrap_stage3_transcript_argv_value_after "$transcript" --entry) ||
    resume_fail "entry missing from transcript"

[ "$target" = "$platform" ] || resume_fail "target differs from the host"
[ "$backend" = llvm ] || resume_fail "only the canonical LLVM Stage 2 lane is resumable"
[ "$mode" = dynload ] || resume_fail "only the canonical dynload lane is resumable"
case "$threads" in ''|*[!0-9]*|0) resume_fail "invalid transcript thread count" ;; esac
[ "$transcript_cache" = "$cache" ] || resume_fail "transcript cache path is not canonical"
[ "$transcript_runtime" = "$runtime" ] || resume_fail "transcript runtime path is not canonical"
[ "$transcript_output" = "$canonical" ] || resume_fail "transcript output path is not canonical"
[ "$transcript_bundle" = core-c-bootstrap ] || resume_fail "runtime bundle is not canonical"
[ "$transcript_entry" = src/app/cli/main.spl ] ||
    resume_fail "entry is not main.spl"
[ "$(transcript_executable "$transcript")" = "$runtime_compiler" ] ||
    resume_fail "transcript executable is not the frozen runtime compiler"

stage2_recorded_cold_init=$(bootstrap_stage3_stage2_transcript_cold_init "$transcript") ||
    resume_fail "transcript SCV cold-init control is invalid"
stage2_recorded_compiler_ceiling=$(bootstrap_stage3_transcript_compiler_ceiling "$transcript") ||
    resume_fail "transcript compiler RSS ceiling is invalid"
stage2_recorded_diagnostics=$(bootstrap_stage3_stage2_transcript_diagnostics "$transcript") ||
    resume_fail "transcript diagnostics are invalid"
stage2_diagnostic_names=
if [ -n "$stage2_recorded_diagnostics" ]; then
    stage2_diagnostic_names=$(bootstrap_stage3_env_assignment_names ${stage2_recorded_diagnostics}) ||
        resume_fail "transcript diagnostic names are invalid"
fi
# A snapshot request has exclusive ownership. Cache replay cannot reopen its
# evidence or change its path while claiming the old command identity. Use a new
# canonical constructor invocation with a fresh request instead.
case " $stage2_diagnostic_names " in
    *' SIMPLE_MEM_SNAPSHOT_FILE '*) resume_fail "snapshot diagnostics require a new exclusive constructor request" ;;
esac
if [ -n "$stage2_recorded_diagnostics" ]; then
    [ "${SIMPLE_M4_WORK_RECEIPT-1}" = 1 ] || resume_fail "ambient M4 receipt mode conflicts with transcript"
    SIMPLE_M4_WORK_RECEIPT=1
    export SIMPLE_M4_WORK_RECEIPT
else
    [ "${SIMPLE_M4_WORK_RECEIPT+x}" != x ] || resume_fail "legacy transcript cannot acquire ambient M4 receipts"
    unset SIMPLE_M4_WORK_RECEIPT
fi
[ "${SIMPLE_MEM_SNAPSHOT_FILE+x}${SIMPLE_EVIDENCE_RUN_ID+x}" = '' ] ||
    resume_fail "cache replay cannot acquire ambient snapshot diagnostics"
stage2_recorded_env_names=$(transcript_explicit_env_names "$transcript") ||
    resume_fail "transcript environment set is unavailable"
stage2_recorded_preflight_names=
case " $stage2_recorded_env_names " in
    *' SIMPLE_BOOTSTRAP_PREFLIGHT_CONTEXT_V1 '*)
        stage2_recorded_preflight_names=SIMPLE_BOOTSTRAP_PREFLIGHT_CONTEXT_V1 ;;
esac
expected_env_names=$(bootstrap_stage3_stage2_canonical_env_names "$platform" "$stage2_recorded_cold_init" "$stage2_recorded_compiler_ceiling" "$stage2_diagnostic_names" "$stage2_recorded_preflight_names") ||
    resume_fail "canonical environment set is unavailable"
stage2_recorded_frontend_names=$(transcript_frontend_env_names "$transcript" "$platform") ||
    resume_fail "transcript frontend policy is invalid"
if [ -n "$stage2_recorded_frontend_names" ]; then
    expected_env_names="$stage2_recorded_frontend_names $expected_env_names"
fi
[ "$stage2_recorded_env_names" = "$expected_env_names" ] ||
    resume_fail "transcript environment set is not canonical"
case "$platform:$stage2_recorded_frontend_names" in
    *-pc-windows-*:?*)
        stage2_recorded_frontend_budget=$(bootstrap_stage3_transcript_explicit_env_value \
            "$transcript" SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB) || resume_fail "frontend budget is missing"
        [ "${SIMPLE_BOOTSTRAP_FRONTEND_MEMORY_BUDGET_KIB-$stage2_recorded_frontend_budget}" = "$stage2_recorded_frontend_budget" ] ||
            resume_fail "ambient frontend budget conflicts with transcript"
        SIMPLE_BOOTSTRAP_FRONTEND_MEMORY_BUDGET_KIB=$stage2_recorded_frontend_budget
        export SIMPLE_BOOTSTRAP_FRONTEND_MEMORY_BUDGET_KIB
        ;;
esac
# Replay exactly the recorded policy; an ambient export cannot change it.
if [ "$stage2_recorded_cold_init" = 1 ]; then
    SIMPLE_SCV_INVENTORY_COLD_INIT=1
    export SIMPLE_SCV_INVENTORY_COLD_INIT
else
    unset SIMPLE_SCV_INVENTORY_COLD_INIT
fi
# Reuse the recorded ceiling only. A new ambient value must not change the
# recovered command's policy; a legacy transcript retains its absent binding.
if [ -n "$stage2_recorded_compiler_ceiling" ]; then
    [ "${SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB-$stage2_recorded_compiler_ceiling}" = "$stage2_recorded_compiler_ceiling" ] ||
        resume_fail "ambient compiler RSS ceiling conflicts with transcript"
    SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB=$stage2_recorded_compiler_ceiling
    export SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB
else
    [ "${SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB+x}" != x ] ||
        resume_fail "legacy transcript cannot acquire an ambient compiler RSS ceiling"
    unset SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB
fi

SIMPLE_ABI_POLICY=$(bootstrap_stage3_transcript_explicit_env_value "$transcript" SIMPLE_ABI_POLICY) ||
    resume_fail "ABI policy missing from transcript"
SIMPLE_PLUGIN_MANIFEST_POLICY=$(bootstrap_stage3_transcript_explicit_env_value "$transcript" SIMPLE_PLUGIN_MANIFEST_POLICY) ||
    resume_fail "plugin policy missing from transcript"
SIMPLE_KERNEL_K1_POLICY=$(bootstrap_stage3_transcript_explicit_env_value "$transcript" SIMPLE_KERNEL_K1_POLICY) ||
    resume_fail "K1 policy missing from transcript"
SIMPLE_COVERAGE_CUTOVER_STATE=$(bootstrap_stage3_transcript_explicit_env_value "$transcript" SIMPLE_COVERAGE_CUTOVER_STATE) ||
    resume_fail "coverage policy missing from transcript"
[ "$SIMPLE_ABI_POLICY" = v1 ] || resume_fail "ABI policy is not canonical"
[ "$SIMPLE_PLUGIN_MANIFEST_POLICY" = simple-sdn ] || resume_fail "plugin policy is not canonical"
[ "$SIMPLE_KERNEL_K1_POLICY" = llvm-cranelift ] || resume_fail "K1 policy is not canonical"
[ "$SIMPLE_COVERAGE_CUTOVER_STATE" = atomic-apk-only ] ||
    resume_fail "coverage policy is not canonical"
export SIMPLE_ABI_POLICY SIMPLE_PLUGIN_MANIFEST_POLICY
export SIMPLE_KERNEL_K1_POLICY SIMPLE_COVERAGE_CUTOVER_STATE

path_value=$(bootstrap_stage3_transcript_host_value "$transcript" PATH) ||
    resume_fail "PATH is missing from transcript"
case "$path_value" in /*) ;; *) resume_fail "transcript PATH is not absolute" ;; esac
printf '%s\n' "$path_value" | grep -Eq '(^|:)([^/]|$)' &&
    resume_fail "transcript PATH contains a non-absolute entry"
PATH=$path_value
export PATH

# Match the canonical bootstrap's non-overridable 10 GiB start floor. The
# delegated entrypoint repeats its own check after it has acquired ownership.
free_kib=$(df -Pk "$output" 2>/dev/null | awk 'END { print $4 }') ||
    resume_fail "free-space query failed"
case "$free_kib" in ''|*[!0-9]*) resume_fail "free-space query was invalid" ;; esac
[ "$free_kib" -ge 10485760 ] ||
    resume_fail "fewer than 10 GiB are free on the output filesystem"

# Only native cache files cross into the new output. Old sanity evidence,
# transcripts, runtime snapshots and rejected/admitted binaries stay behind.
bootstrap_stage2_clone_cache "$cache" "$root/build" \
    "$platform" "$source_lock" || resume_fail "native cache clone failed"
fresh_output=$BOOTSTRAP_STAGE2_CLONE_OUTPUT
portable_lock_release "$source_lock" || resume_fail "source lock release failed"
trap - EXIT HUP INT TERM
printf 'resume-stage2: fresh output: %s\n' "$fresh_output"

# The canonical entrypoint owns cache locking, fresh pre/post snapshots,
# transcribed execution, candidate hash stability, runtime/receiver checks,
# immutable private admission, and parent-receipt publication. It preserves
# content-addressed Stage 2 cache scopes unless explicitly passed --fresh-cache;
# this wrapper never passes that option.
resume_bls_helper="$script_dir/bootstrap-local-scheduler.shs"
if [ -n "${SIMPLE_LOCAL_SCHEDULER_DIR:-}" ] && [ -r "$resume_bls_helper" ]; then
    . "$resume_bls_helper"
    bls_acquire_phase_grant "$root" phase2_resume bootstrap_coarse "$threads" 12288 \
        "$fresh_output" "$fresh_output/phase2-resume-scheduler-grant.sdn" 60000 || exit $?
    if [ "${BLS_GRANT_HELD:-0}" -eq 1 ]; then
        if [ "$BLS_ADMITTED_JOBS" -lt "$threads" ]; then
            threads=$BLS_ADMITTED_JOBS
        fi
        trap 'bls_release_phase_grant 129 signal 0; exit 129' HUP
        trap 'bls_release_phase_grant 130 cancelled 0; exit 130' INT
        trap 'bls_release_phase_grant 143 cancelled 0; exit 143' TERM
        res_rc=0
        sh "$canonical_bootstrap" --full-bootstrap --backend="$backend" \
            --mode="$mode" --jobs="$threads" --stop-after-stage2 --output="$fresh_output" || res_rc=$?
        trap - HUP INT TERM
        res_term=exited
        [ "$res_rc" -eq 0 ] || res_term=error
        bls_release_phase_grant "$res_rc" "$res_term" 0
        exit "$res_rc"
    fi
fi
exec sh "$canonical_bootstrap" --full-bootstrap --backend="$backend" \
    --mode="$mode" --jobs="$threads" --stop-after-stage2 --output="$fresh_output"
