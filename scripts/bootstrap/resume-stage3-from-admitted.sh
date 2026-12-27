#!/bin/sh
set -eu

# Exit 2 means "ERROR — nothing was checked" and MUST always state the reason.
# A silent exit 2 here made a real Stage-2 refusal UNDIAGNOSABLE — see
# doc/08_tracking/bug/simpleos_stage2_bootstrap_sanity_exit2_without_diagnostic_2026-08-20.md
bootstrap_stage3_error() {
  printf 'ERROR — nothing was checked (%s)\n' "$1" >&2
  exit 2
}

root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd -P)
BOOTSTRAP_CACHE_PROCESS_HELPER_PATH="$root/scripts/check/lib/portable-hardlink-lock.pl"
. "$root/scripts/bootstrap/bootstrap-cache-lineage.shs"
source_output=${1:?usage: resume-stage3-from-admitted.sh OUTPUT_DIR}

# VERDICT-on-exit contract: every run of this script must end with exactly one
# `VERDICT — ` line, so a killed/died background run is diagnosable from its
# log alone instead of leaving nothing. bootstrap_resume_verdict_written guards
# against a double write; bootstrap_resume_stage is the coarse step tracker the
# trap reads. See doc/07_guide/tooling/bootstrap_options.md.
bootstrap_resume_verdict_written=0
bootstrap_resume_stage=init
bootstrap_resume_log=
bootstrap_resume_release_lock=1
bootstrap_resume_lock_owned=0
stage3_guard_unit=
stage3_guard_evidence=
stage3_containment_backend=systemd
bootstrap_resume_verdict() {
  bootstrap_resume_verdict_written=1
  line="VERDICT — $1"
  echo "$line" >&2
  if [ -n "${bootstrap_resume_log}" ]; then
    echo "$line" >>"${bootstrap_resume_log}" 2>/dev/null || true
  fi
}
bootstrap_resume_trap() {
  status=${2:-$?}
  sig=${1:-none}
  if [ "$stage3_containment_backend" = cgroupfs ] &&
     [ -n "${stage3_guard_unit:-}" ]; then
    bootstrap_stage3_memory_terminate_unit "$stage3_guard_unit" \
      "$stage3_guard_evidence" || bootstrap_resume_release_lock=0
  fi
  if [ "$sig" != none ]; then
    trap - HUP INT TERM
    case "$sig" in HUP) status=129 ;; INT) status=130 ;; TERM) status=143 ;; esac
    if [ -n "${stage3_guard_unit:-}" ]; then
      bootstrap_stage3_memory_signal_cleanup "$stage3_guard_unit" \
        "$stage3_guard_evidence" "${lock:-}" || true
      # The helper either removed the lock after verified shutdown or retained
      # it on failure. Never let the generic EXIT path override that decision.
      bootstrap_resume_release_lock=0
    fi
  fi
  if [ "${bootstrap_resume_verdict_written}" -eq 0 ]; then
    bootstrap_resume_verdict "ABORTED: stage=${bootstrap_resume_stage} exit=${status} signal=${sig} reason=${bootstrap_resume_stage}"
  fi
  if [ "${bootstrap_resume_lock_owned:-0}" -eq 1 ] &&
     [ "${bootstrap_resume_release_lock:-1}" -eq 1 ]; then
    rm -rf -- "$lock"
  elif [ "${bootstrap_resume_lock_owned:-0}" -eq 1 ] &&
       [ -n "${lock:-}" ] && { [ -e "$lock" ] || [ -L "$lock" ]; }; then
    # Marks a deliberate retention so stale-lock recovery never takes it.
    [ ! -d "$lock" ] || [ -L "$lock" ] || : >"$lock/retained" 2>/dev/null || true
    echo "ERROR: retaining ${lock:-output lock}: Stage 3 descendants were not proven stopped" >&2
  fi
  [ "$sig" = none ] || exit "$status"
}
trap 'bootstrap_resume_trap none' EXIT
trap 'bootstrap_resume_trap HUP' HUP
trap 'bootstrap_resume_trap INT' INT
trap 'bootstrap_resume_trap TERM' TERM

# systemd user services do not inherit the launcher's environment. Transfer
# this reserved watchdog policy as a typed worker argument, never command-env.
stage3_rss_cap_mode=${SIMPLE_BOOTSTRAP_RSS_CAP_MODE-enforce}
case "$stage3_rss_cap_mode" in enforce|monitor) ;; *)
  bootstrap_stage3_error 'invalid Stage 3 RSS cap mode' ;;
esac

# Transport this finite watchdog bound explicitly: systemd services do not
# inherit the controller environment. It is supervision metadata, not a
# compiler environment input or a change to historical parent transcripts.
# Match the watchdog's host-based defaults ($^O), not the compiler target.
stage3_observation_host=$(uname -s) || bootstrap_stage3_error 'cannot identify observation host'
case "$stage3_observation_host" in FreeBSD) stage3_observation_default_ms=5000 ;; *) stage3_observation_default_ms=1000 ;; esac
stage3_observation_budget_ms=${SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS-$stage3_observation_default_ms}
case "$stage3_observation_budget_ms" in
  ''|0*|*[!0-9]*) bootstrap_stage3_error 'invalid Stage 3 observation budget' ;;
esac
[ "${#stage3_observation_budget_ms}" -le 5 ] &&
  [ "$stage3_observation_budget_ms" -ge 1000 ] &&
  [ "$stage3_observation_budget_ms" -le 60000 ] ||
  bootstrap_stage3_error 'Stage 3 observation budget must be 1000..60000 ms'
SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS=$stage3_observation_budget_ms
export SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS

BOOTSTRAP_STAGE3_FACADE_PATH="$root/scripts/check/lib/bootstrap-stage3-provenance.shs"
BOOTSTRAP_STAGE3_VERSION_ROOT=$root
export BOOTSTRAP_STAGE3_FACADE_PATH BOOTSTRAP_STAGE3_VERSION_ROOT
. "$BOOTSTRAP_STAGE3_FACADE_PATH"
. "$root/scripts/bootstrap/bootstrap-cache-release-vector.shs"
. "$root/scripts/bootstrap/bootstrap-cache-lineage.shs"
BOOTSTRAP_CACHE_PROCESS_HELPER_PATH="$root/scripts/check/lib/portable-hardlink-lock.pl"
. "$root/scripts/check/lib/bootstrap-planner-admission-bound.shs"
. "$root/scripts/check/lib/bootstrap-stage3/memory-admission.shs"
# run_timeout bounds the Stage 3 sanity probes below. It used to live only in
# bootstrap-from-scratch.sh, which this script never sources (status 127).
. "$root/scripts/bootstrap/lib/run-timeout.shs"
. "$root/scripts/bootstrap/lib/stage3-hir-parallelism.shs"
bootstrap_stage3_resume_output_path "$source_output" "$root" \
  "${SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT:-}" ||
  bootstrap_stage3_error "OUTPUT_DIR is not a canonical allowlisted directory: $source_output"
output=$BOOTSTRAP_STAGE3_RESUME_OUTPUT
planner_admission=${SIMPLE_BOOTSTRAP_REASON_RECEIPT:-}
[ -n "$planner_admission" ] || {
  echo "bootstrap-policy-error: planner-admission-v2-required" >&2; exit 64;
}
bootstrap_planner_v2_verify "$planner_admission" "$root" || exit 64
[ "$(bootstrap_planner_v2_field target "$planner_admission")" = \
  //bootstrap:stage3 ] || exit 64

platform=$(bootstrap_stage3_host_platform)
exe_suffix=
archive_prefix=lib
archive_suffix=.a
case "$platform" in
  *-pc-windows-msvc) exe_suffix=.exe; archive_prefix=; archive_suffix=.lib ;;
  *-pc-windows-gnu) exe_suffix=.exe ;;
esac
stage3="$output/stage3/$platform"
stage2="$output/stage2/$platform/simple$exe_suffix"
admitted="$stage3/stage2-admitted/simple$exe_suffix"
stage2_admission="$stage3/stage2-admitted/admission.env"
runtime="$stage3/stage2-runtime-authority"
seed="$runtime/simple$exe_suffix"
stamp="$seed.inputs.sha256"
native_all="$runtime/${archive_prefix}simple_native_all${archive_suffix}"
backfill="$runtime/${archive_prefix}simple_compiler_backfill${archive_suffix}"
stage2_sanity="$stage3/stage2-sanity.env"
stage2_receiver="$stage3/stage2-receiver.env"
stage2_receiver_log="$stage3/stage2-receiver.log"
stage2_transcript="$stage3/stage2-command.transcript"
stage2_log="$output/logs/$platform/stage2-native-build.log"
candidate="$stage3/simple$exe_suffix"
manifest="$stage3/provenance.env"
stage3_transcript="$stage3/stage3-command.transcript"
stage3_log="$output/logs/$platform/stage3-native-build.log"
bootstrap_resume_log="$stage3_log"
bootstrap_resume_stage=stage2-verify
stage3_status="$stage3/stage3-native-build-status.env"
stage3_sanity="$stage3/stage3-sanity.env"
stage2_cache="$stage3/stage2-native-cache"
stage3_cache="$stage3/stage3-native-cache"
# These caches are compiler-capsule caches only. Full-CLI and test-runner
# closures must use separate producer-bound paths, conventionally:
#   build/bootstrap/tool_cache/<phase>/<compiler-sha>/{full-cli,test-runner}
# Never point two compiler generations at the same writable tool cache.
home="$stage3/stage3-home"
tmp="$stage3/stage3-tmp"
source_before="$stage3/source-inputs-before.txt"
source_after="$stage3/source-inputs-after.txt"
git_before="$stage3/git-state-before.env"
git_after="$stage3/git-state-after.env"
tool_before="$stage3/tool-authority-before.txt"
tool_after="$stage3/tool-authority-after.txt"
runtime_origin_before="$stage3/runtime-origin-before.txt"
runtime_origin_after="$stage3/runtime-origin-after.txt"
runtime_admitted="$stage3/runtime-admitted.txt"
lock="$output.lock"
archive="$stage3/attempts/recovery-threads1-$(date -u '+%Y%m%dT%H%M%S')-$$"
mkdir -p -- "$(dirname "$archive")" || bootstrap_stage3_error "could not create recovery attempts directory"
if [ -e "$archive" ] || [ -L "$archive" ]; then
  [ -d "$archive" ] && [ ! -L "$archive" ] ||
    bootstrap_stage3_error "recovery-threads1 must be a real directory: $archive"
else
  mkdir -- "$archive" ||
    bootstrap_stage3_error "could not create recovery-threads1: $archive"
fi
[ "$(bootstrap_stage3_canonical_path "$archive")" = "$archive" ] ||
  bootstrap_stage3_error "recovery-threads1 is not canonical: $archive"

# Seal the selected supervision setting in this invocation's immutable archive.
# The compiler argv/env digest remains unchanged: the watchdog reads this value
# before env-i constructs the admitted compiler environment.
stage3_observation_receipt="$archive/observation-budget.env"
[ ! -e "$stage3_observation_receipt" ] && [ ! -L "$stage3_observation_receipt" ] ||
  bootstrap_stage3_error 'observation budget receipt already exists'
{
  echo 'schema=simple-stage3-observation-budget-v1'
  echo 'status=selected-not-executed'
  echo "observation_budget_ms=$stage3_observation_budget_ms"
  echo 'transport=worker-positional-31'
  echo 'failure_mode=enforce'
} >"$stage3_observation_receipt" || bootstrap_stage3_error 'cannot record observation budget'
chmod 0400 "$stage3_observation_receipt" || bootstrap_stage3_error 'cannot seal observation budget'
bootstrap_stage3_hash_file "$stage3_observation_receipt" >"$archive/observation-budget.sha256" ||
  bootstrap_stage3_error 'cannot hash observation budget'
chmod 0400 "$archive/observation-budget.sha256" || bootstrap_stage3_error 'cannot seal observation budget hash'

# A self-hosted native-build controller can contain a crashed worker, print the
# worker's unsigned exit code, and still return shell status 0.  The recovery
# wrapper is the supervising parent, so it must classify both channels before
# any sanity or provenance receipt can be minted.
bootstrap_stage3_resume_effective_status() {
  bootstrap_stage3_resume_shell_status=$1
  bootstrap_stage3_resume_log=$2
  bootstrap_stage3_resume_candidate=$3
  bootstrap_stage3_resume_worker_status=absent
  bootstrap_stage3_resume_diagnostic_class=none
  bootstrap_stage3_resume_signal_identity=none
  case "$bootstrap_stage3_resume_shell_status" in
    ''|*[!0-9]*|*[0-9][0-9][0-9][0-9]*) return 125 ;;
  esac
  [ "$bootstrap_stage3_resume_shell_status" -le 255 ] || return 125
  { [ -f "$bootstrap_stage3_resume_log" ] &&
    [ ! -L "$bootstrap_stage3_resume_log" ]; } || return 125

  bootstrap_stage3_resume_worker_rows=$(grep -c \
    '^error: native-build worker exited with code ' \
    "$bootstrap_stage3_resume_log" || true)
  if [ "$bootstrap_stage3_resume_worker_rows" -ne 0 ]; then
    bootstrap_stage3_resume_worker_status=$(sed -n \
      's/^error: native-build worker exited with code \([0-9][0-9]*\)[.]$/\1/p' \
      "$bootstrap_stage3_resume_log" | tail -n 1)
    [ -n "$bootstrap_stage3_resume_worker_status" ] || \
      bootstrap_stage3_resume_worker_status=malformed
    bootstrap_stage3_resume_diagnostic_class=worker-nonzero-exit
    if [ "$bootstrap_stage3_resume_worker_status" = 4294967295 ]; then
      # Simple's process facade represents its signed -1 sentinel as u32 in
      # this compiled lane. It means signal OR wait failure, not a known
      # signal number; retain that distinction instead of inventing SIGSEGV.
      bootstrap_stage3_resume_diagnostic_class=worker-signal-or-wait-failure
      bootstrap_stage3_resume_signal_identity=unresolved-signal-or-wait-failure
    fi
  fi
  if grep -q '^timeout: .* dumped core$' "$bootstrap_stage3_resume_log"; then
    bootstrap_stage3_resume_diagnostic_class=worker-core-dump
    bootstrap_stage3_resume_signal_identity=core-dump-signal-unspecified
    return 1
  fi
  if [ "$bootstrap_stage3_resume_worker_rows" -ne 0 ]; then
    return 1
  fi
  if [ "$bootstrap_stage3_resume_shell_status" -ge 128 ]; then
    bootstrap_stage3_resume_diagnostic_class=shell-signal-exit
    bootstrap_stage3_resume_signal_identity=signal-number-$((bootstrap_stage3_resume_shell_status - 128))
  elif [ "$bootstrap_stage3_resume_shell_status" -ne 0 ]; then
    bootstrap_stage3_resume_diagnostic_class=shell-nonzero-exit
  fi
  [ "$bootstrap_stage3_resume_shell_status" -eq 0 ] || \
    return "$bootstrap_stage3_resume_shell_status"
  { [ -f "$bootstrap_stage3_resume_candidate" ] &&
    [ ! -L "$bootstrap_stage3_resume_candidate" ] &&
    [ -x "$bootstrap_stage3_resume_candidate" ]; } || {
      bootstrap_stage3_resume_diagnostic_class=missing-executable-candidate
      return 1
    }
  return 0
}

bootstrap_stage3_resume_write_status_receipt() {
  bootstrap_stage3_resume_receipt=$1
  bootstrap_stage3_resume_receipt_log=$2
  bootstrap_stage3_resume_receipt_transcript=$3
  bootstrap_stage3_resume_receipt_shell_status=$4
  bootstrap_stage3_resume_receipt_effective_status=$5
  bootstrap_stage3_resume_receipt_worker_status=$6
  bootstrap_stage3_resume_receipt_requested_route=$7
  bootstrap_stage3_resume_receipt_fallback_route=$8
  bootstrap_stage3_resume_receipt_diagnostic_class=$9
  shift 9
  bootstrap_stage3_resume_receipt_signal_identity=$1
  bootstrap_stage3_resume_receipt_tmp="${bootstrap_stage3_resume_receipt}.tmp.$$"
  [ ! -L "$bootstrap_stage3_resume_receipt" ] || return 125
  [ ! -e "$bootstrap_stage3_resume_receipt_tmp" ] &&
    [ ! -L "$bootstrap_stage3_resume_receipt_tmp" ] || return 125
  bootstrap_stage3_resume_receipt_result=fail
  [ "$bootstrap_stage3_resume_receipt_effective_status" -ne 0 ] ||
    bootstrap_stage3_resume_receipt_result=pass
  {
    echo schema=simple-bootstrap-stage3-native-build-status-v1
    echo status="$bootstrap_stage3_resume_receipt_result"
    echo shell_exit_status="$bootstrap_stage3_resume_receipt_shell_status"
    echo effective_exit_status="$bootstrap_stage3_resume_receipt_effective_status"
    echo worker_exit_status="$bootstrap_stage3_resume_receipt_worker_status"
    echo requested_route="$bootstrap_stage3_resume_receipt_requested_route"
    echo fallback_route="$bootstrap_stage3_resume_receipt_fallback_route"
    echo diagnostic_class="$bootstrap_stage3_resume_receipt_diagnostic_class"
    echo signal_identity="$bootstrap_stage3_resume_receipt_signal_identity"
    echo preflight_receipt_path="${SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT:?authoritative preflight receipt is required}"
    echo preflight_receipt_sha256="$(bootstrap_stage3_hash_file \
      "${SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT}")"
    echo log_sha256="$(bootstrap_stage3_hash_file \
      "$bootstrap_stage3_resume_receipt_log")"
    echo transcript_sha256="$(bootstrap_stage3_hash_file \
      "$bootstrap_stage3_resume_receipt_transcript")"
  } >"$bootstrap_stage3_resume_receipt_tmp" || {
    rm -f "$bootstrap_stage3_resume_receipt_tmp"
    return 125
  }
  mv "$bootstrap_stage3_resume_receipt_tmp" \
    "$bootstrap_stage3_resume_receipt" || {
    rm -f "$bootstrap_stage3_resume_receipt_tmp"
    return 125
  }
}

# A self-hosted native-build controller can contain a crashed worker, print the
# worker's unsigned exit code, and still return shell status 0.  The recovery
# wrapper is the supervising parent, so it must classify both channels before
# any sanity or provenance receipt can be minted.
bootstrap_stage3_resume_effective_status() {
  bootstrap_stage3_resume_shell_status=$1
  bootstrap_stage3_resume_log=$2
  bootstrap_stage3_resume_candidate=$3
  bootstrap_stage3_resume_worker_status=absent
  bootstrap_stage3_resume_diagnostic_class=none
  bootstrap_stage3_resume_signal_identity=none
  case "$bootstrap_stage3_resume_shell_status" in
    ''|*[!0-9]*|*[0-9][0-9][0-9][0-9]*) return 125 ;;
  esac
  [ "$bootstrap_stage3_resume_shell_status" -le 255 ] || return 125
  { [ -f "$bootstrap_stage3_resume_log" ] &&
    [ ! -L "$bootstrap_stage3_resume_log" ]; } || return 125

  bootstrap_stage3_resume_worker_rows=$(grep -c \
    '^error: native-build worker exited with code ' \
    "$bootstrap_stage3_resume_log" || true)
  if [ "$bootstrap_stage3_resume_worker_rows" -ne 0 ]; then
    bootstrap_stage3_resume_worker_status=$(sed -n \
      's/^error: native-build worker exited with code \([0-9][0-9]*\)[.]$/\1/p' \
      "$bootstrap_stage3_resume_log" | tail -n 1)
    [ -n "$bootstrap_stage3_resume_worker_status" ] || \
      bootstrap_stage3_resume_worker_status=malformed
    bootstrap_stage3_resume_diagnostic_class=worker-nonzero-exit
    if [ "$bootstrap_stage3_resume_worker_status" = 4294967295 ]; then
      # Simple's process facade represents its signed -1 sentinel as u32 in
      # this compiled lane. It means signal OR wait failure, not a known
      # signal number; retain that distinction instead of inventing SIGSEGV.
      bootstrap_stage3_resume_diagnostic_class=worker-signal-or-wait-failure
      bootstrap_stage3_resume_signal_identity=unresolved-signal-or-wait-failure
    fi
  fi
  if grep -q '^timeout: .* dumped core$' "$bootstrap_stage3_resume_log"; then
    bootstrap_stage3_resume_diagnostic_class=worker-core-dump
    bootstrap_stage3_resume_signal_identity=core-dump-signal-unspecified
    return 1
  fi
  if [ "$bootstrap_stage3_resume_worker_rows" -ne 0 ]; then
    return 1
  fi
  if [ "$bootstrap_stage3_resume_shell_status" -ge 128 ]; then
    bootstrap_stage3_resume_diagnostic_class=shell-signal-exit
    bootstrap_stage3_resume_signal_identity=signal-number-$((bootstrap_stage3_resume_shell_status - 128))
  elif [ "$bootstrap_stage3_resume_shell_status" -ne 0 ]; then
    bootstrap_stage3_resume_diagnostic_class=shell-nonzero-exit
  fi
  [ "$bootstrap_stage3_resume_shell_status" -eq 0 ] || \
    return "$bootstrap_stage3_resume_shell_status"
  { [ -f "$bootstrap_stage3_resume_candidate" ] &&
    [ ! -L "$bootstrap_stage3_resume_candidate" ] &&
    [ -x "$bootstrap_stage3_resume_candidate" ]; } || {
      bootstrap_stage3_resume_diagnostic_class=missing-executable-candidate
      return 1
    }
  return 0
}

bootstrap_stage3_resume_write_status_receipt() {
  bootstrap_stage3_resume_receipt=$1
  bootstrap_stage3_resume_receipt_log=$2
  bootstrap_stage3_resume_receipt_transcript=$3
  bootstrap_stage3_resume_receipt_shell_status=$4
  bootstrap_stage3_resume_receipt_effective_status=$5
  bootstrap_stage3_resume_receipt_worker_status=$6
  bootstrap_stage3_resume_receipt_requested_route=$7
  bootstrap_stage3_resume_receipt_fallback_route=$8
  bootstrap_stage3_resume_receipt_diagnostic_class=$9
  shift 9
  bootstrap_stage3_resume_receipt_signal_identity=$1
  bootstrap_stage3_resume_receipt_tmp="${bootstrap_stage3_resume_receipt}.tmp.$$"
  [ ! -L "$bootstrap_stage3_resume_receipt" ] || return 125
  [ ! -e "$bootstrap_stage3_resume_receipt_tmp" ] &&
    [ ! -L "$bootstrap_stage3_resume_receipt_tmp" ] || return 125
  bootstrap_stage3_resume_receipt_result=fail
  [ "$bootstrap_stage3_resume_receipt_effective_status" -ne 0 ] ||
    bootstrap_stage3_resume_receipt_result=pass
  {
    echo schema=simple-bootstrap-stage3-native-build-status-v1
    echo status="$bootstrap_stage3_resume_receipt_result"
    echo shell_exit_status="$bootstrap_stage3_resume_receipt_shell_status"
    echo effective_exit_status="$bootstrap_stage3_resume_receipt_effective_status"
    echo worker_exit_status="$bootstrap_stage3_resume_receipt_worker_status"
    echo requested_route="$bootstrap_stage3_resume_receipt_requested_route"
    echo fallback_route="$bootstrap_stage3_resume_receipt_fallback_route"
    echo diagnostic_class="$bootstrap_stage3_resume_receipt_diagnostic_class"
    echo signal_identity="$bootstrap_stage3_resume_receipt_signal_identity"
    echo preflight_receipt_path="${SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT:?authoritative preflight receipt is required}"
    echo preflight_receipt_sha256="$(bootstrap_stage3_hash_file \
      "${SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT}")"
    echo log_sha256="$(bootstrap_stage3_hash_file \
      "$bootstrap_stage3_resume_receipt_log")"
    echo transcript_sha256="$(bootstrap_stage3_hash_file \
      "$bootstrap_stage3_resume_receipt_transcript")"
  } >"$bootstrap_stage3_resume_receipt_tmp" || {
    rm -f "$bootstrap_stage3_resume_receipt_tmp"
    return 125
  }
  mv "$bootstrap_stage3_resume_receipt_tmp" \
    "$bootstrap_stage3_resume_receipt" || {
    rm -f "$bootstrap_stage3_resume_receipt_tmp"
    return 125
  }
}

for required in "$stage2" "$admitted" "$stage2_admission" "$seed" "$stamp" "$native_all" \
  "$stage2_sanity" "$stage2_receiver" "$stage2_receiver_log" \
  "$stage2_transcript" "$stage2_log" "$source_before" \
  "$git_before" \
  "$runtime_origin_before" "$runtime_origin_after" "$runtime_admitted" \
  "$tool_before"; do
  { [ -f "$required" ] && [ ! -L "$required" ]; } ||
    bootstrap_stage3_error "required Stage-2 input missing or is a symlink: $required"
  [ "$(bootstrap_stage3_canonical_file "$required")" = "$required" ] ||
    bootstrap_stage3_error "required Stage-2 input is not a canonical path: $required"
done
for required_dir in "$runtime" "$stage2_cache"; do
  { [ -d "$required_dir" ] && [ ! -L "$required_dir" ]; } ||
    bootstrap_stage3_error "required Stage-2 directory missing or is a symlink: $required_dir"
  [ "$(bootstrap_stage3_canonical_path "$required_dir")" = "$required_dir" ] ||
    bootstrap_stage3_error "required Stage-2 directory is not a canonical path: $required_dir"
done

stage2_sha=$(bootstrap_stage3_hash_file "$stage2")
admitted_sha=$(bootstrap_stage3_hash_file "$admitted")
[ "$stage2_sha" = "$admitted_sha" ] || exit 1
# A Stage 2 built with --defer-stage2-compiler-tests has not passed its
# compiler-test matrix: refuse until admit-built-stage2-compiler-tests.shs
# has published the PASS receipt for this exact candidate. A matrix that ran
# and was REJECTED (rejection.env, no deferred.env) is refused as well.
stage2_tests_rejection="$output/stage2-compiler-tests/$platform/rejection.env"
if [ -e "$stage2_tests_rejection" ] || [ -L "$stage2_tests_rejection" ]; then
  bootstrap_stage3_error "Stage 2 compiler-test matrix was REJECTED ($stage2_tests_rejection); do NOT resume Stage 3 from this output until the failure is understood and a Stage 2 passes its matrix"
fi
sh "$root/scripts/bootstrap/lib/verify-stage2-compiler-tests.shs" --if-deferred \
  "$output" "$platform" "$admitted" "$admitted_sha" >/dev/null ||
  bootstrap_stage3_error "Stage 2 compiler-test matrix was DEFERRED and is not admitted; run scripts/bootstrap/admit-built-stage2-compiler-tests.shs --output=$output first"
[ "$(bootstrap_stage3_manifest_value status "$stage2_sanity")" = pass ] || exit 1
[ "$(bootstrap_stage3_manifest_value candidate_sha256_after "$stage2_sanity")" = "$admitted_sha" ] || exit 1
stage2_backend=$(bootstrap_stage3_transcript_argv_value_after \
  "$stage2_transcript" --backend) || exit 1
stage2_threads=$(bootstrap_stage3_transcript_argv_value_after \
  "$stage2_transcript" --threads) || exit 1
stage2_compile_stack_mib=$(bootstrap_stage3_transcript_argv_value_after \
  "$stage2_transcript" --compile-stack-mib 2>/dev/null || true)
stage2_progress=$(bootstrap_stage3_transcript_explicit_env_value \
  "$stage2_transcript" SIMPLE_BUILD_PROGRESS_EVENTS) || exit 1
# The link-compat shim is host-conditional: bootstrap-from-scratch.sh points
# LIBRARY_PATH at build/bootstrap/stage3/<platform>/link-compat and records the
# shim digest whenever it builds one, and the empty/"absent" pair when it does
# not. Both values are part of the Stage-2 build-args vector the admission
# receipt commits to, so they must be READ BACK from the transcript exactly like
# the backend/threads/progress values above. They were hardcoded here as "" and
# "absent", which silently assumed a no-shim host: on any host that DOES build
# the shim, the reconstructed vector hashed differently from the recorded one
# and Stage 3 resume could never start -- and it failed as a bare `return 1`
# under `set -eu`, printing nothing at all.
stage2_library_path=$(bootstrap_stage3_transcript_explicit_env_value \
  "$stage2_transcript" LIBRARY_PATH) || exit 1
stage2_link_compat=$(bootstrap_stage3_transcript_explicit_env_value \
  "$stage2_transcript" SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256) || exit 1
case "$stage2_backend" in llvm|llvm-lib|cranelift) ;; *) exit 1 ;; esac
case "$stage2_threads" in ''|*[!0-9]*|0) exit 1 ;; esac
case "$stage2_compile_stack_mib" in ''|*[!0-9]*|0) stage2_compile_stack_mib='' ;; esac
# The Stage-2 build-args vector is reconstructed from the RECORDED transcript --
# every env VALUE and the argv verbatim -- not from a hand-written copy of
# bootstrap-from-scratch.sh:2827. The hand-written copy was stale in both halves
# and no Stage 3 resume could verify any Stage 2 the current engine produces:
#
#   env  -- it omitted SIMPLE_ABI_POLICY, SIMPLE_PLUGIN_MANIFEST_POLICY,
#           SIMPLE_KERNEL_K1_POLICY, SIMPLE_COVERAGE_CUTOVER_STATE,
#           SIMPLE_K1_COMPOSITION_SHA256_BEFORE, SIMPLE_FRONTEND_CACHE,
#           SIMPLE_FRONTEND_CACHE_DIR,
#           SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_WRITE and
#           SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT, all of which the engine
#           hashes;
#   argv -- it omitted the k1 composition `--source <repo>/src/compositions/
#           kernel_llvm_cranelift`, which the engine passes FIRST.
#
# Measured on the macOS Stage 2 admitted 2026-09-13: the hand-list computed
# e0b89ae21d0a…, the receipt recorded 126998d2176d…, and Stage 3 refused with
# `bootstrap-stage3-admission-mismatch: build_args_sha256`. Rebuilt from the
# transcript the two are identical. The env NAMES and their order stay pinned
# here (they are the engine's vector, and
# bootstrap_stage3_stage2_canonical_env_names is the allowlist); only the values
# and the argv come from the transcript, so a future engine change to a VALUE or
# to argv can no longer rot this reconstruction. The recorded digest remains the
# authority -- this makes the recomputation faithful, it does not relax it.
set --
while IFS= read -r stage2_transcript_line; do
  case "$stage2_transcript_line" in argv:*) ;; *) continue ;; esac
  stage2_transcript_argv=${stage2_transcript_line#argv:}
  stage2_transcript_argv=${stage2_transcript_argv#*:}
  set -- "$@" "$stage2_transcript_argv"
done <"$stage2_transcript"
[ "$#" -gt 0 ] || exit 1
[ "$1" = native-build ] || exit 1
stage2_env_value() {
  bootstrap_stage3_transcript_explicit_env_value "$stage2_transcript" "$1"
}
stage2_recorded_cold_init=$(bootstrap_stage3_stage2_transcript_cold_init "$stage2_transcript") || \
  bootstrap_stage3_error 'recorded Stage 2 SCV cold-init control is invalid'
stage2_preflight_context=$(bootstrap_stage3_stage2_transcript_preflight_context "$stage2_transcript") || \
  bootstrap_stage3_error 'recorded Stage 2 preflight context is invalid'
stage2_recorded_compiler_ceiling=$(bootstrap_stage3_transcript_compiler_ceiling "$stage2_transcript") || \
  bootstrap_stage3_error 'recorded Stage 2 compiler RSS ceiling is invalid'
stage2_recorded_diagnostics=$(bootstrap_stage3_stage2_transcript_diagnostics "$stage2_transcript") || \
  bootstrap_stage3_error 'recorded Stage 2 diagnostics are invalid'
# Preserve the original Stage 2 vector. Legacy admitted transcripts had no HIR
# controls; newer transcripts must carry the complete pair in the same order.
bootstrap_stage2_hir_env=
if stage2_hir_cache=$(stage2_env_value SIMPLE_HIR_CACHE); then
  stage2_hir_cache_dir=$(stage2_env_value SIMPLE_HIR_CACHE_DIR) || \
    bootstrap_stage3_error 'recorded Stage 2 HIR controls are incomplete'
  bootstrap_stage2_hir_env=1
elif grep -q '^explicit-env:[0-9][0-9]*:SIMPLE_HIR_CACHE' "$stage2_transcript"; then
  bootstrap_stage3_error 'recorded Stage 2 HIR controls are incomplete or malformed'
fi
resume_abi_policy=$(stage2_env_value SIMPLE_ABI_POLICY) || \
  bootstrap_stage3_error 'recorded ABI policy is absent'
[ "$resume_abi_policy" = v1 ] || bootstrap_stage3_error 'recorded ABI policy is unsupported'
if [ -n "${SIMPLE_ABI_POLICY:-}" ] && [ "$SIMPLE_ABI_POLICY" != "$resume_abi_policy" ]; then
  bootstrap_stage3_error 'caller ABI policy disagrees with the admitted transcript'
fi
SIMPLE_ABI_POLICY=$resume_abi_policy
export SIMPLE_ABI_POLICY
bootstrap_stage2_darwin_env=
case "$platform" in *apple-darwin*) bootstrap_stage2_darwin_env=1 ;; esac
# Windows twin of the Darwin block: bootstrap-from-scratch.sh hashes
# bootstrap_windows_{abi,cc,include,lib,libpath}_env between the Darwin tool
# vector and SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_WRITE, followed by
# bootstrap_windows_os_env (OS=..., always carried on Windows). Without them every
# Windows Stage 3 resume refused with `bootstrap-stage3-admission-mismatch:
# build_args_sha256`. CC is carried exactly when the engine recorded it (always
# on MSVC, only for an explicit MinGW driver on GNU).
bootstrap_stage2_windows_env=
bootstrap_stage2_msvc_env=
bootstrap_stage2_windows_cc=
case "$platform" in
  *windows-msvc*) bootstrap_stage2_windows_env=1 bootstrap_stage2_msvc_env=1 ;;
  *windows-gnu*) bootstrap_stage2_windows_env=1 ;;
esac
if [ -n "$bootstrap_stage2_windows_env" ] &&
   bootstrap_stage2_windows_cc_value=$(stage2_env_value CC); then
  bootstrap_stage2_windows_cc="CC=$bootstrap_stage2_windows_cc_value"
fi
stage2_args=$(bootstrap_stage3_args_sha256 \
  "SIMPLE_LLVM_BIN=$(stage2_env_value SIMPLE_LLVM_BIN)" \
  "SIMPLE_LLVM_PATH=$(stage2_env_value SIMPLE_LLVM_PATH)" \
  "MIMALLOC_EAGER_COMMIT=$(stage2_env_value MIMALLOC_EAGER_COMMIT)" \
  "MIMALLOC_ARENA_EAGER_COMMIT=$(stage2_env_value MIMALLOC_ARENA_EAGER_COMMIT)" \
  "MIMALLOC_PURGE_DELAY=$(stage2_env_value MIMALLOC_PURGE_DELAY)" \
  "MIMALLOC_PURGE_DECOMMITS=$(stage2_env_value MIMALLOC_PURGE_DECOMMITS)" \
  "LLVM_SYS_231_PREFIX=$(stage2_env_value LLVM_SYS_231_PREFIX)" \
  "PATH=$(stage2_env_value PATH)" \
  "RUST_LOG=$(stage2_env_value RUST_LOG)" \
  "LIBRARY_PATH=$stage2_library_path" \
  "SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256=$stage2_link_compat" \
  "SIMPLE_BOOTSTRAP=1" \
  "SIMPLE_ABI_POLICY=$(stage2_env_value SIMPLE_ABI_POLICY)" \
  "SIMPLE_PLUGIN_MANIFEST_POLICY=$(stage2_env_value SIMPLE_PLUGIN_MANIFEST_POLICY)" \
  "SIMPLE_KERNEL_K1_POLICY=$(stage2_env_value SIMPLE_KERNEL_K1_POLICY)" \
  "SIMPLE_COVERAGE_CUTOVER_STATE=$(stage2_env_value SIMPLE_COVERAGE_CUTOVER_STATE)" \
  "SIMPLE_K1_COMPOSITION_SHA256_BEFORE=$(stage2_env_value SIMPLE_K1_COMPOSITION_SHA256_BEFORE)" \
  "SIMPLE_NO_DEPRECATED_WARNINGS=1" \
  "SIMPLE_NATIVE_BUILD_RUST=1" \
  "SIMPLE_NO_STUB_FALLBACK=1" \
  "SIMPLE_BUILD_PROGRESS_EVENTS=$stage2_progress" \
  "SIMPLE_FRONTEND_CACHE=$(stage2_env_value SIMPLE_FRONTEND_CACHE)" \
  "SIMPLE_FRONTEND_CACHE_DIR=$(stage2_env_value SIMPLE_FRONTEND_CACHE_DIR)" \
  ${bootstrap_stage2_hir_env:+"SIMPLE_HIR_CACHE=$stage2_hir_cache"} \
  ${bootstrap_stage2_hir_env:+"SIMPLE_HIR_CACHE_DIR=$stage2_hir_cache_dir"} \
  ${bootstrap_stage2_darwin_env:+"CC=$(stage2_env_value CC)"} \
  ${bootstrap_stage2_darwin_env:+"CXX=$(stage2_env_value CXX)"} \
  ${bootstrap_stage2_darwin_env:+"AR=$(stage2_env_value AR)"} \
  ${bootstrap_stage2_darwin_env:+"LD=$(stage2_env_value LD)"} \
  ${bootstrap_stage2_darwin_env:+"LLVM_CONFIG=$(stage2_env_value LLVM_CONFIG)"} \
  ${bootstrap_stage2_darwin_env:+"SIMPLE_LLVM_REQUIRED_VERSION=$(stage2_env_value SIMPLE_LLVM_REQUIRED_VERSION)"} \
  ${bootstrap_stage2_windows_env:+"SIMPLE_WINDOWS_ABI=$(stage2_env_value SIMPLE_WINDOWS_ABI)"} \
  ${bootstrap_stage2_windows_env:+"SIMPLE_LINKER_FLAVOR=$(stage2_env_value SIMPLE_LINKER_FLAVOR)"} \
  ${bootstrap_stage2_windows_cc:+"$bootstrap_stage2_windows_cc"} \
  ${bootstrap_stage2_msvc_env:+"INCLUDE=$(stage2_env_value INCLUDE)"} \
  ${bootstrap_stage2_msvc_env:+"LIB=$(stage2_env_value LIB)"} \
  ${bootstrap_stage2_msvc_env:+"LIBPATH=$(stage2_env_value LIBPATH)"} \
  ${bootstrap_stage2_windows_env:+"OS=$(stage2_env_value OS)"} \
  "SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_WRITE=$(stage2_env_value SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_WRITE)" \
  "SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT=$(stage2_env_value SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT)" \
  "SIMPLE_BINARY=$(stage2_env_value SIMPLE_BINARY)" \
  ${stage2_recorded_cold_init:+"SIMPLE_SCV_INVENTORY_COLD_INIT=$stage2_recorded_cold_init"} \
  ${stage2_recorded_compiler_ceiling:+"SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB=$stage2_recorded_compiler_ceiling"} \
  ${stage2_preflight_context:+"SIMPLE_BOOTSTRAP_PREFLIGHT_CONTEXT_V1=$stage2_preflight_context"} \
  ${stage2_recorded_diagnostics} \
  "$@") || exit 1
bootstrap_stage3_verify_sanity_evidence_receipt \
  "$stage2_sanity" "$stage2_sanity" "$(dirname -- "$stage2_sanity")" \
  "$stage2" "$root"
bootstrap_stage3_verify_receiver_evidence_receipt \
  "$stage2_receiver" "$stage2_receiver" "$stage2" "$stage2" \
  "$runtime_admitted" "$runtime_admitted" "$stage2_receiver_log" "$stage2_receiver_log"
bootstrap_stage3_verify_stage2_admission_receipt \
  "$stage2_admission" "$stage2_admission" "$admitted" "$admitted" \
  "$source_before" "$source_before" "$runtime_admitted" "$runtime_admitted" \
  "$runtime" "$runtime" \
  "$tool_before" "$tool_before" "$stage2_args" "$stage2_sanity" "$stage2_sanity" \
  "$(dirname -- "$stage2_sanity")" "$stage2_receiver" "$stage2_receiver" \
  "$stage2_receiver_log" "$stage2_receiver_log" "$root"
resume_abi_receipt_sha=$(bootstrap_stage3_hash_file "$stage2_admission") || exit 1
# Parent admission authenticated the in-memory Stage 2 argv above. Transfer
# only its ordered sources and closure policy; never rediscover current policy.
. "$root/scripts/bootstrap/lib/stage3-source-policy.shs"
stage3_source_policy=$(bootstrap_stage3_source_policy stage2 "$@") ||
  bootstrap_stage3_error 'authenticated Stage 2 source policy is missing or malformed'
set --
while IFS= read -r stage3_policy_arg; do
  set -- "$@" "$stage3_policy_arg"
done <<EOF_STAGE3_SOURCE_POLICY
$stage3_source_policy
EOF_STAGE3_SOURCE_POLICY
# Parent admission above authenticates the context as part of build_args_sha256.
# Cargo feature selection cannot be inferred from backend or the current shell.
bootstrap_preflight_receipt=${SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT:-"$output/bootstrap-preflight.env"}
if [ -n "$stage2_preflight_context" ]; then
  . "$root/scripts/bootstrap/lib/preflight-configuration.shs"
  bootstrap_preflight_expected_config=$(bootstrap_preflight_configuration_from_parent_v1 \
    "$stage2_preflight_context" "$platform" "$stage2_backend" dynload) || {
    echo 'bootstrap-policy-error: admitted Stage 2 preflight context is incompatible' >&2
    exit 64
  }
else
  # Legacy parents contain no authenticated Cargo dimensions. Retain their
  # existing exact base-config contract; never adopt richer receipt bytes.
  bootstrap_preflight_expected_config="platform=${platform};backend=${stage2_backend};mode=dynload;lane=full-bootstrap"
fi
sh "$root/scripts/check/check-bootstrap-preflight.shs" \
  --seed="$seed" --expect-config="$bootstrap_preflight_expected_config" \
  --verify-receipt="$bootstrap_preflight_receipt" || {
  echo 'bootstrap-policy-error: admitted Stage 3 resume lacks current authoritative preflight evidence' >&2
  exit 64
}
SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT=$bootstrap_preflight_receipt
export SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT
path=$(bootstrap_stage3_transcript_host_value "$stage2_transcript" PATH)
cmp -s "$runtime_origin_before" "$runtime_origin_after"
cmp -s "$runtime_origin_after" "$runtime_admitted"
runtime_check="$archive/runtime-preflight.$$"
bootstrap_stage3_directory_snapshot "$runtime_check" "$runtime"
cmp -s "$runtime_admitted" "$runtime_check"
rm -f "$runtime_check"

# The Stage-2 source, Git, and tool files are immutable admission receipts.
# Compare fresh resume-time snapshots through separate temporary paths before
# acquiring the output lock or removing any prior recovery artifact; never
# overwrite the admitted records to manufacture a matching interval.
resume_source_check="$archive/source-preflight.$$"
resume_git_check="$archive/git-preflight.$$"
resume_tool_check="$archive/tool-preflight.$$"
bootstrap_stage3_source_snapshot "$resume_source_check" "$root"
bootstrap_stage3_git_state "$root" "$resume_git_check"
bootstrap_stage3_tool_authority_snapshot "$resume_tool_check" "$path" "$root"
# Each cmp IS the refusal: a bare 'cmp -s' under 'set -eu' aborts the script
# when the snapshots differ.  That enforcement is correct and is unchanged
# below -- what was missing is the reason.  Measured 2026-09-03: a resume whose
# only drift was a moved git HEAD ran its full ~13-minute preflight and exited 1
# having printed NOTHING, which is exactly the silent-exit failure this file's
# own header names as having made a real Stage-2 refusal undiagnosable.  Saying
# which of source/git/tool differs turns a blind 13-minute run into a one-line
# answer.  Same exit status and same abort point as before; only stderr gains a
# line.  CROSS-PLATFORM IMPACT: none, nothing here is OS-dependent.
cmp -s "$source_before" "$resume_source_check" || {
  echo "error: Stage-2 source snapshot changed since admission: $source_before differs from $resume_source_check" >&2
  exit 1
}
cmp -s "$git_before" "$resume_git_check" || {
  echo "error: Stage-2 git state changed since admission: $git_before differs from $resume_git_check (re-mint Stage 2 over the current tree)" >&2
  exit 1
}
cmp -s "$tool_before" "$resume_tool_check" || {
  echo "error: Stage-2 tool authority changed since admission: $tool_before differs from $resume_tool_check" >&2
  exit 1
}
rm -f "$resume_source_check" "$resume_git_check" "$resume_tool_check"

if [ -f "$manifest" ] && bootstrap_stage3_verify_manifest \
  "$manifest" "$manifest" "$root" "$candidate" "$candidate" \
  "${manifest}.authority-map.env" >/dev/null 2>&1; then
  echo "error: canonical Stage 3 already converged: $manifest" >&2
  exit 1
fi
# Recovers only a lock whose recorded owner is provably dead (W14).
. "$root/scripts/bootstrap/lib/output-lock.shs"
bootstrap_output_lock_acquire "$lock" || exit 1
bootstrap_resume_lock_owned=1
bootstrap_resume_stage=stage3-build
bootstrap_release_resume_cleanup() {
  resume_status=$?
  bootstrap_cache_release_all || resume_status=1
  for terminal in "$stage3_log" "$stage3_transcript" "$stage3_status" "$stage3_sanity" "$manifest"; do
    [ ! -f "$terminal" ] || cp -p "$terminal" "$archive/terminal.${terminal##*/}"
  done
  bootstrap_cache_freeze_attempt "$archive" || resume_status=1
  bootstrap_resume_trap none "$resume_status"
  exit "$resume_status"
}
trap bootstrap_release_resume_cleanup EXIT

# The writer publishes its map before the manifest. A terminated writer may
# therefore leave a complete map with no manifest. Identify that map by its
# sealed vector and the current candidate before moving it into this attempt.
prior_map="$manifest.authority-map.env"
if [ -e "$prior_map" ] || [ -L "$prior_map" ]; then
  [ -f "$prior_map" ] && [ ! -L "$prior_map" ] &&
    [ -f "$candidate" ] && [ ! -L "$candidate" ] &&
    prior_candidate_sha=$(bootstrap_stage3_hash_file "$candidate") &&
    prior_vector_sha=$(tail -n +5 "$prior_map" | bootstrap_stage3_hash_stream) &&
    [ "${#prior_candidate_sha}" = 64 ] && [ "${#prior_vector_sha}" = 64 ] &&
    [ "$(bootstrap_stage3_manifest_value schema "$prior_map")" = simple-stage3-bound-artifact-authority-map-v2 ] &&
    [ "$(bootstrap_stage3_manifest_value status "$prior_map")" = ready ] &&
    [ "$(bootstrap_stage3_manifest_value output_display "$prior_map")" = "$candidate" ] &&
    [ "$(bootstrap_stage3_manifest_value output_sha256 "$prior_map")" = "$prior_candidate_sha" ] &&
    [ "$(bootstrap_stage3_manifest_value map_vector_sha256 "$prior_map")" = "$prior_vector_sha" ] ||
    bootstrap_stage3_error "unclaimed prior Stage 3 authority map: $prior_map"
fi

bootstrap_stage3_prepare_unit_output "$candidate" "$stage3" "$archive" "${SIMPLE_LIB_UNITS_ACTIVATE:-0}" ||
  bootstrap_stage3_error "cannot prepare Stage 3 unit output: $stage3"

for old in "$candidate" "$stage3_transcript" "$stage3_log" "$stage3_status" "$stage3_sanity" "$manifest"; do
  if [ -e "$old" ]; then cp -p "$old" "$archive/$(basename "$old").before-resume"; fi
done
if [ -f "$prior_map" ]; then
  [ ! -e "$archive/prior-authority-map.env" ] && [ ! -L "$archive/prior-authority-map.env" ] ||
    bootstrap_stage3_error 'prior authority map archive destination exists'
  mv -- "$prior_map" "$archive/prior-authority-map.env" || bootstrap_stage3_error 'cannot archive prior authority map'
fi
rm -f "$candidate" "$stage3_transcript" "$stage3_log" "$stage3_status" "$stage3_sanity" "$manifest"
# Matching retries retain objects; explicit cleanup is guarded by lineage ownership.
bootstrap_cache_new_path_validate "$stage3_cache" || bootstrap_stage3_error 'noncanonical stage3 cache selection'
mkdir -p "$home" "$tmp" "$(dirname "$stage3_log")"

# Stage-2 authority files remain the immutable pre-build bindings. Fresh
# post-build evidence is written only to the distinct `*_after` paths below.
# Per-lane private caches: stage2 and stage3 run different compiler binaries over
# the same source tree, so each cache dir is fenced to its own lane and reuse of a
# foreign lane's dir is refused. Additive: old checkouts without the guard skip it.
# doc/05_design/compiler/incremental_build/per_lane_private_caches.md
cache_scope_guard="$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)/scripts/check/check-cache-scope-ownership.shs"
if [ -f "$stage2_cache/.cache_scope" ]; then
  [ "$(cat "$stage2_cache/.cache_scope")" = lane=stage2 ] || bootstrap_stage3_error 'foreign admitted Phase 2 cache scope'
fi

# Recovery starts a fresh evidence interval after the immutable Stage-2 checks.
bootstrap_stage3_source_snapshot "$source_before" "$root"
bootstrap_stage3_git_state "$root" "$git_before"
bootstrap_stage3_tool_authority_snapshot "$tool_before" "$path" "$root"
resume_cache_action=${RESUME_STAGE3_CACHE_ACTION:-reuse}
[ "${RESUME_STAGE3_FRESH_CACHE:-0}" != 1 ] || resume_cache_action=clean
resume_cache_options=$(bootstrap_cache_release_options_v1 stripped '' absent) || exit 1
resume_cache_persistence=$(bootstrap_cache_persistence_policy) || exit 1
resume_cache_admission=$(bootstrap_cache_abi_admission_options \
  "$stage2_admission" "$resume_abi_policy") || exit 1
resume_cache_options="$resume_cache_options
$resume_cache_persistence
$resume_cache_admission"
resume_cache_payload=$(bootstrap_cache_phase_inputs "$root" "$platform" "$stage2_backend" \
  dynload "$source_before" "$runtime_admitted" "$tool_before" "$resume_cache_options") ||
  bootstrap_stage3_error 'cannot bind current cache inputs'
resume_cache_inputs=$(printf '%s\n' "$resume_cache_payload" | bootstrap_stage3_hash_stream) || exit 1
bootstrap_cache_prepare "$stage3" "$stage3_cache" stage3 \
  "$(bootstrap_stage3_hash_file "$admitted")" "$resume_cache_inputs" bootstrap-main \
  "$resume_cache_action" || bootstrap_stage3_error 'cache mismatch or active writer; specify explicit stage3 invalidation'
script="$root/scripts/bootstrap/bootstrap-from-scratch.sh"
helper="$BOOTSTRAP_STAGE3_FACADE_PATH"
script_sha_before=$(bootstrap_stage3_hash_file "$script")
helper_sha_before=$(bootstrap_stage3_hash_file "$helper")
helper_bundle_before=$(bootstrap_stage3_helper_bundle_fingerprint)
seed_fingerprint=$(bootstrap_stage3_manifest_value inputs_fingerprint "$stamp")
progress="$output/bootstrap-build-progress.events"
stage3_attempt_ts=$(date -u '+%Y%m%dT%H%M%SZ') || stage3_attempt_ts=0
stage3_attempt_nonce="${stage3_attempt_ts}-$$"
stage3_attempt_seq=0
while [ "$stage3_attempt_seq" -lt 1000 ] && {
      [ -e "$stage3/memory-snapshot-v1.${stage3_attempt_nonce}.events" ] ||
      [ -L "$stage3/memory-snapshot-v1.${stage3_attempt_nonce}.events" ] ||
      [ -e "$stage3/phase-profile.${stage3_attempt_nonce}.events" ] ||
      [ -L "$stage3/phase-profile.${stage3_attempt_nonce}.events" ] ||
      [ -e "$stage3/memory-admission.${stage3_attempt_nonce}.env" ] ||
      [ -L "$stage3/memory-admission.${stage3_attempt_nonce}.env" ]; }; do
  stage3_attempt_seq=$((stage3_attempt_seq + 1))
  stage3_attempt_nonce="${stage3_attempt_ts}-$$-${stage3_attempt_seq}"
done
memory_snapshot="$stage3/memory-snapshot-v1.${stage3_attempt_nonce}.events"
phase_profile="$stage3/phase-profile.${stage3_attempt_nonce}.events"
memory_admission="$stage3/memory-admission.${stage3_attempt_nonce}.env"
evidence_run_id="stage3-${platform}-${stage3_attempt_nonce}"
[ ! -e "$memory_snapshot" ] && [ ! -L "$memory_snapshot" ] || exit 1
[ ! -e "$phase_profile" ] && [ ! -L "$phase_profile" ] || exit 1
[ ! -e "$memory_admission" ] && [ ! -L "$memory_admission" ] || exit 1

# The 2026-09-22 aarch64 recovery retained 37.3 GiB after its 841-surface
# parse, then became the global-OOM victim while peer native builds filled the
# user slice to 126.8 GiB.  Reserve enough host headroom for that observed
# working set and reject native-build/QEMU overlap before starting the runner.
: "${SIMPLE_BOOTSTRAP_STAGE3_HEADROOM_MIB:=49152}"
export SIMPLE_BOOTSTRAP_STAGE3_HEADROOM_MIB
# HEADROOM stays the launch floor; MemoryHigh and the live reserve default to
# it and can be set separately (memory-admission.shs).
bootstrap_stage3_memory_split_headroom ||
  bootstrap_stage3_error "invalid Stage 3 headroom, MemoryHigh or reserve MiB"
# This is deliberately distinct from required free host headroom.  It is a
# race-resistant per-process virtual-memory ceiling: even if a peer starts
# after the final process scan, this compiler cannot consume the whole user
# slice.  50 GiB is above the incident's 42.7-GiB virtual / 37.3-GiB resident
# working set, while still leaving host recovery margin.
: "${SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB:=51200}"
case "$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB" in
  ''|*[!0-9]*|0) bootstrap_stage3_error "invalid Stage 3 process max MiB" ;;
esac
stage3_process_max_kib=$((SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB * 1024))
# MemoryHigh above MemoryMax never throttles (earlier configurations relied
# on that, so warn rather than refuse).
[ "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" -le "$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB" ] ||
  echo "warning: Stage 3 MemoryHigh ${SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB} MiB exceeds MemoryMax ${SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB} MiB; it will not throttle" >&2
bootstrap_stage3_memory_admission_preflight "$memory_admission" ||
  bootstrap_stage3_error "Stage 3 memory headroom admission refused; see $memory_admission"
if [ "${SIMPLE_BOOTSTRAP_DAEMON_CONTROL:-0}" = "1" ]; then
  stage3_active_kib=${SIMPLE_BOOTSTRAP_DAEMON_ACTIVE_JOBS_KIB:-}
  if [ -z "$stage3_active_kib" ]; then
    if [ -f "$root/scripts/bootstrap/bootstrap-session-coordinator.shs" ]; then
      stage3_coord_out=$(sh "$root/scripts/bootstrap/bootstrap-session-coordinator.shs" daemon-workload-admit \
        --requested-mem-mib="$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB" \
        --exclude-session="${SIMPLE_BOOTSTRAP_COORD_SESSION_ID:-}" 2>/dev/null || true)
      stage3_coord_build=$(printf '%s\n' "$stage3_coord_out" | sed -n 's/.*|build_reserved_kib=\([0-9][0-9]*\).*/\1/p' | head -n 1)
      stage3_coord_test=$(printf '%s\n' "$stage3_coord_out" | sed -n 's/.*|test_reserved_kib=\([0-9][0-9]*\).*/\1/p' | head -n 1)
      if bootstrap_stage3_memory_is_bounded_kib "${stage3_coord_build:-}" &&
         bootstrap_stage3_memory_is_bounded_kib "${stage3_coord_test:-}"; then
        stage3_active_kib=$((stage3_coord_build + stage3_coord_test))
      else
        bootstrap_stage3_error "cross-phase coordinator active-workload query unavailable; see $memory_admission"
      fi
    else
      stage3_active_kib=0
    fi
  fi
  bootstrap_stage3_memory_admit_cross_phase_workload "$memory_admission" "$stage3_process_max_kib" "$stage3_active_kib" ||
    bootstrap_stage3_error "cross-phase memory admission refused; see $memory_admission"
else
  bootstrap_stage3_memory_require_exclusive_heavy "$memory_admission" "$stage3_process_max_kib" ||
    bootstrap_stage3_error "concurrent heavy process admission refused; see $memory_admission"
fi
stage3_guard_watch=disabled-platform
case "$platform" in
  *-linux-*)
    stage3_containment_backend=${SIMPLE_BOOTSTRAP_STAGE3_CONTAINMENT:-systemd}
    case "$stage3_containment_backend" in
    cgroupfs)
      stage3_cgroupfs_python=$(command -v python3) ||
        bootstrap_stage3_error 'cgroupfs Python unavailable'
      stage3_cgroupfs_python_sha=$(bootstrap_stage3_hash_file "$stage3_cgroupfs_python") ||
        bootstrap_stage3_error 'cgroupfs Python identity unavailable'
      stage3_cgroupfs_helper="$root/scripts/bootstrap/lib/stage3-cgroupfs.py"
      # This helper is executable bootstrap authority. Bind its bytes to the
      # admitted source HEAD, rather than accepting a fresh hash of a dirty file.
      stage3_cgroupfs_helper_blob=$(git -C "$root" rev-parse \
        HEAD:scripts/bootstrap/lib/stage3-cgroupfs.py) ||
        bootstrap_stage3_error 'cgroupfs helper is absent from admitted source'
      [ "$(git -C "$root" hash-object "$stage3_cgroupfs_helper")" = \
        "$stage3_cgroupfs_helper_blob" ] ||
        bootstrap_stage3_error 'cgroupfs helper differs from admitted source'
      stage3_cgroupfs_blob_snapshot=$(mktemp "$tmp/cgroupfs-source-blob.XXXXXX") ||
        bootstrap_stage3_error 'cgroupfs source snapshot unavailable'
      git -C "$root" cat-file blob "$stage3_cgroupfs_helper_blob" \
        >"$stage3_cgroupfs_blob_snapshot" || {
          rm -f "$stage3_cgroupfs_blob_snapshot"
          bootstrap_stage3_error 'cgroupfs source blob unavailable'
        }
      stage3_cgroupfs_helper_sha=$(bootstrap_stage3_hash_file \
        "$stage3_cgroupfs_blob_snapshot") ||
        bootstrap_stage3_error 'cgroupfs source blob hash unavailable'
      rm -f "$stage3_cgroupfs_blob_snapshot"
      stage3_guard_unit=${SIMPLE_BOOTSTRAP_STAGE3_CGROUPFS_WORKER:-}
      stage3_guard_evidence="$memory_admission"
      bootstrap_stage3_cgroupfs_call() {
        [ "$(bootstrap_stage3_hash_file "$stage3_cgroupfs_helper")" = \
          "$stage3_cgroupfs_helper_sha" ] || return 125
        [ "$(bootstrap_stage3_hash_file "$stage3_cgroupfs_python")" = \
          "$stage3_cgroupfs_python_sha" ] || return 125
        "$stage3_cgroupfs_python" -I "$stage3_cgroupfs_helper" "$1" \
          --group "$stage3_guard_unit" \
          --high "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" \
          --maximum "$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB"
      }
      bootstrap_stage3_cgroupfs_call validate >>"$memory_admission" ||
        bootstrap_stage3_error 'delegated cgroupfs containment unavailable'
      {
        echo "containment_python_path=$stage3_cgroupfs_python"
        echo "containment_python_sha256=$stage3_cgroupfs_python_sha"
        echo "containment_helper_source_blob=$stage3_cgroupfs_helper_blob"
      } >>"$memory_admission"
      # These functions are the existing watch/signal cleanup interface. The
      # default systemd definitions remain effective outside this explicit case.
      bootstrap_stage3_memory_terminate_unit() {
        [ "$1" = "$stage3_guard_unit" ] || return 125
        bootstrap_stage3_cgroupfs_call stop || return 125
        echo 'containment_kernel_shutdown=empty' >>"$2"
      }
      bootstrap_stage3_memory_unit_inactive() {
        [ "$1" = "$stage3_guard_unit" ] || return 125
        bootstrap_stage3_cgroupfs_call inactive
      }
      ;;
    systemd)
    command -v systemd-run >/dev/null 2>&1 &&
      command -v systemctl >/dev/null 2>&1 &&
      command -v timeout >/dev/null 2>&1 &&
      timeout -k 1 3 systemctl --user show-environment >/dev/null 2>&1 ||
      bootstrap_stage3_error 'systemd user cgroup containment unavailable'
    stage3_guard_watch=linux-proc-memavailable
    stage3_guard_unit="simple-bootstrap-stage3-$(date +%s)-$$.service"
    stage3_guard_evidence="$memory_admission"
    [ "$(timeout -k 1 3 systemctl --user show "$stage3_guard_unit" \
        --property=LoadState --value 2>/dev/null)" = not-found ] ||
      bootstrap_stage3_error 'Stage 3 cgroup unit name collision'
      ;;
    *) bootstrap_stage3_error 'unknown Stage 3 containment backend' ;;
    esac
    stage3_guard_watch=linux-proc-memavailable
    ;;
esac
{
  echo "required_host_headroom_mib=$SIMPLE_BOOTSTRAP_STAGE3_HEADROOM_MIB"
  echo "memory_high_mib=$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB"
  echo "runtime_reserve_mib=$SIMPLE_BOOTSTRAP_STAGE3_RUNTIME_RESERVE_MIB"
  echo "process_virtual_memory_max_mib=$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB"
  echo "runtime_headroom_watch=$stage3_guard_watch"
} >>"$memory_admission"

# See bootstrap_stage3_diagnostic_env in
# scripts/check/lib/bootstrap-stage3/authority.shs.  Computed once, word-split
# into both the args hash and the real invocation so they cannot diverge; empty
# unless an allowlisted print-only probe var is set to exactly 1.
stage3_diagnostic_env=$(bootstrap_stage3_diagnostic_env) || exit 1
# Direct fanout is explicit and bounded. The legacy thread environment still
# selects its coordinator route. The resolved thread count and route are bound
# into both the argument hash and the transcribed worker invocation below.
# Host-config defaults (env/--jobs still win; a host without the keys is
# unchanged): stage3_threads, stage3_tree_rss_cap_kib,
# mem_reserve_free_mib -> the env vars consumed below.
. "$root/scripts/bootstrap/lib/host-bootstrap-settings.shs"
bootstrap_host_apply_stage3_settings "$root"
bootstrap_host_apply_memory_reserve "$root"
# W27/W32/W36 shard knobs: mir_sharding, mir_shard_count, mir_shard_worker_kib
# and frontend_cache (on|off) fill an unset env var before the W24/W27
# pass-throughs below validate, hash and transcribe them. Invalid = hard error.
bootstrap_host_apply_matrix_settings "$root" || exit 64
bootstrap_caller_frontend_cache=
bootstrap_host_apply_frontend_cache_default "$root" || exit 64
if [ -n "$bootstrap_caller_frontend_cache" ]; then
  SIMPLE_FRONTEND_CACHE=$bootstrap_caller_frontend_cache
  export SIMPLE_FRONTEND_CACHE
fi
. "$root/scripts/bootstrap/lib/stage3-direct-parallel.shs"
bootstrap_stage3_resolve_parallel_policy || exit 1
stage3_threads=$bootstrap_stage3_policy_threads
stage3_requested_route=$bootstrap_stage3_policy_route
stage3_fallback_route=$bootstrap_stage3_policy_fallback
if [ -n "${SIMPLE_STAGE3_DIRECT_THREADS:-}" ] && [ "$stage3_threads" -gt 1 ]; then
  [ "$stage3_rss_cap_mode" = enforce ] ||
    bootstrap_stage3_error 'parallel direct Stage 3 requires enforced memory containment'
  [ -z "${SIMPLE_BOOTSTRAP_STAGE3_MEMORY_SAMPLE_FIXTURE:-}${SIMPLE_BOOTSTRAP_STAGE3_MEMORY_PLATFORM:-}" ] ||
    bootstrap_stage3_error 'parallel direct Stage 3 refuses memory probe overrides'
  bootstrap_stage3_admit_direct_memory "$stage3_threads" "$memory_admission" "$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB" ||
    bootstrap_stage3_error 'parallel direct Stage 3 memory admission refused'
  # The nested compiler watchdog has a separate tree cap. Admit its actual
  # policy, not just the outer process limit, before allowing fanout.
  case "$platform" in
    *-apple-darwin*)
      if [ -z "${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB:-}" ]; then
        SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=$(bootstrap_stage3_memory_darwin_default_cap_kib 2>/dev/null || printf '11534336\n')
      fi
      : "${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB:=11534336}"
      export SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB
      ;;
  esac
  . "$root/scripts/bootstrap/lib/tree-rss-policy.shs"
  bootstrap_tree_rss_resolve "$stage3_threads" "$root" ||
    bootstrap_stage3_error "$bootstrap_tree_rss_refusal"
  [ "$bootstrap_tree_rss_cap_kib" -ge "$bootstrap_stage3_direct_group_need_kib" ] ||
    bootstrap_stage3_error 'parallel direct Stage 3 tree RSS cap is below the worker budget'
  {
    echo "direct_parallel_threads=$stage3_threads"
    echo "direct_parallel_worker_budget_mib=9000"
    echo "direct_parallel_process_required_mib=$bootstrap_stage3_direct_process_need"
    echo "direct_parallel_host_required_kib=$bootstrap_stage3_direct_host_need_kib"
    echo "direct_parallel_tree_rss_cap_kib=$bootstrap_tree_rss_cap_kib"
  } >>"$memory_admission" || bootstrap_stage3_error 'cannot record direct Stage 3 memory admission'
fi
stage3_timeout_args=
case "${SIMPLE_NATIVE_FILE_TIMEOUT:-}" in
  '') ;;
  *[!0-9]*) exit 1 ;;
  *) stage3_timeout_args="--timeout $SIMPLE_NATIVE_FILE_TIMEOUT" ;;
esac
# Allocatable mission-critical mode for the Stage 3 recompile (step 1,
# 2026-08-28).  OPT-IN: `SIMPLE_STAGE3_MISSION_CRITICAL=1` pins the assurance
# profile to `critical` (driver_types.spl reads SIMPLE_SAFETY_PROFILE into
# CompileContext.assurance_policy; the safety pass DENIES at critical) and
# turns the WARNING PHASE on (driver_safety_severity.safety_pass_severity_phased
# drops that Deny to Warn), so the recompile stays green while every violation
# is printed.  Unset reproduces the pinned argv byte-for-byte.  Baked into both
# the args hash and the transcribed invocation, exactly like the threads knob
# above, because the child runs under `env -i`.  Flipping this to default-on is
# the "mission-critical default for phase 3" lane and is deliberately NOT done
# here: it changes the Stage 3 args hash for every existing admission receipt.
stage3_mc_env=
case "${SIMPLE_STAGE3_MISSION_CRITICAL:-}" in
  '') ;;
  1) stage3_mc_env="SIMPLE_SAFETY_PROFILE=critical SIMPLE_ASSURANCE_WARNING_PHASE=1" ;;
  *) echo "error: SIMPLE_STAGE3_MISSION_CRITICAL must be unset or exactly 1" >&2; exit 1 ;;
esac
# Build-start memory reserve (#8931). The env -i child never saw a caller
# SIMPLE_BUILD_MEMORY_RESERVE_BYTES (HOME is sandboxed and no hostname is
# passed, so host-config layers are absent too), so a Hyper-V dynamic-memory
# guest refused every Stage 3 start against the 24 GiB default. Same contract as
# the Stage 2 sanity pass-through (bootstrap-from-scratch.sh): absence is
# preserved, a malformed value is refused. Carried in the mc_env slot, so it is
# hashed into the args receipt and reconstructed by manifest-verify.shs. The
# compiler treats it as non-identity (native_build_environment_identity.spl).
if [ "${SIMPLE_BUILD_MEMORY_RESERVE_BYTES+x}" = x ]; then
  case "$SIMPLE_BUILD_MEMORY_RESERVE_BYTES" in
    ''|0*|*[!0-9]*|???????????????????*)
      echo "error: SIMPLE_BUILD_MEMORY_RESERVE_BYTES must be a positive integer of at most 18 digits" >&2; exit 1 ;;
  esac
  [ "$SIMPLE_BUILD_MEMORY_RESERVE_BYTES" -ge 1024 ] || {
    echo "error: SIMPLE_BUILD_MEMORY_RESERVE_BYTES must be at least 1024" >&2; exit 1; }
  stage3_mc_env="${stage3_mc_env:+$stage3_mc_env }SIMPLE_BUILD_MEMORY_RESERVE_BYTES=$SIMPLE_BUILD_MEMORY_RESERVE_BYTES"
fi
# One-time SCV compile-event-journal cold init for the Stage 3 recompile.
# OPT-IN, same shape as stage3_mc_env above.  The compiler's own admission
# (src/app/compiler_entrypoint/inventory_events.spl:207) fails closed on a
# checkout with no event cursor and PRESCRIBES
# `SIMPLE_SCV_INVENTORY_COLD_INIT=1` -- but the Stage 3 child runs under
# `env -i`, so an outer export never reached it and the prescribed remedy was
# unreachable (2026-09-14, F74 Stage 3 runs 3 and 4: identical
# `SCV-E-ADMISSION: compile-event-journal-missing` with the variable set).
# This is an explicit, single-variable pass-through -- NOT a blanket env leak:
# the value is validated to be exactly `1` and is baked into BOTH the args
# hash and the transcribed invocation, so unset reproduces the pinned argv
# byte-for-byte and an existing admission receipt is unaffected.
# Lowering lane (2026-10-25). Per-file src->obj is the default: the compiler
# lowers each module to its own object (per-module object cache) and links
# them. SIMPLE_BOOTSTRAP is passed EMPTY on that lane -- with
# SIMPLE_BOOTSTRAP=1 the HIR shard workers fail ("HIR cache identity
# unavailable for shard") and single-process HIR leaves cross-module imports
# unresolved. SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 opts back into the
# single-instance whole-program bootstrap_fixed lane (SIMPLE_BOOTSTRAP=1).
# Both values are baked into the args hash and the worker invocation.
stage3_lowering_lane=per-file stage3_bootstrap_flag= stage3_whole_program_env=
case "${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM:-}" in
  '') ;;
  1) stage3_lowering_lane=whole-program stage3_bootstrap_flag=1
     stage3_whole_program_env=SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 ;;
  *) echo "error: SIMPLE_BOOTSTRAP_WHOLE_PROGRAM must be unset or exactly 1" >&2; exit 1 ;;
esac
# Library-unit activation opt-in (semantic_library_units.md §6): only the
# value 1 is forwarded (as the raw value, like SIMPLE_MIR_SHARDING) to
# lib/stage3-native-build-worker.sh, which re-validates it and puts
# SIMPLE_LIB_UNITS_ACTIVATE=1 on its env -i child; the word is hashed into the
# Stage 3 args receipt. Unset adds nothing.
stage3_lib_units_env=
case "${SIMPLE_LIB_UNITS_ACTIVATE:-}" in
  '') ;;
  1) stage3_lib_units_env=SIMPLE_LIB_UNITS_ACTIVATE=1 ;;
  *) echo "error: SIMPLE_LIB_UNITS_ACTIVATE must be unset or exactly 1" >&2; exit 1 ;;
esac
# Per-file pipeline knob (P-F): SIMPLE_FILE_WORKERS env > config/bootstrap.sdn
# stage3_file_workers > unset (compiler default NATIVE_PER_FILE_PIPELINE_DEFAULT_V1
# in native_file_worker_v1.spl); bootstrap_select_stage3_file_workers in
# bootstrap-jobs.shs. A selected value (exactly 0 or 1) is passed to the Stage 3
# child AND hashed into the args receipt; unset adds nothing.
# Go-to-end: SIMPLE_BOOTSTRAP_GO_TO_END (default 1, 0 stops at the first
# failing module), the same knob and default as the bootstrap-from-scratch.sh
# Stage 3, forwarded as SIMPLE_NATIVE_GO_TO_END. Both reach the env -i worker
# as per-file lane items (per-file:fw=0|1:gte=0|1:msc=<n>), in that order.
# MIR shard count: the MIR pool gives one worker ceil(schedule / count) modules
# and count defaults to the number of LIVE workers, so a single admitted worker
# claimed the whole closure (run 32: claimed=1664, 26.4 GiB, one codegen abort
# failed all 1664). SIMPLE_MIR_SHARD_COUNT (caller) >
# SIMPLE_BOOTSTRAP_STAGE3_MIR_SHARD_COUNT > 9, forwarded as
# SIMPLE_MIR_SHARD_COUNT. It sets the claim size only: admission still prices
# live workers, and the variable is outside the native cache identity.
. "$root/scripts/bootstrap/bootstrap-jobs.shs"
bootstrap_select_stage3_file_workers "$root/config/bootstrap.sdn" || exit 1
echo "Stage 3 file workers: ${stage3_file_workers:-compiler default} (source: $stage3_file_workers_source)"
stage3_go_to_end=1
[ "${SIMPLE_BOOTSTRAP_GO_TO_END:-1}" != 0 ] || stage3_go_to_end=0
stage3_per_file_env= stage3_per_file_lane=
if [ "$stage3_lowering_lane" = per-file ]; then
  if [ -n "$stage3_file_workers" ]; then
    stage3_per_file_env="SIMPLE_FILE_WORKERS=$stage3_file_workers"
    stage3_per_file_lane=":fw=$stage3_file_workers"
  fi
  stage3_per_file_env="${stage3_per_file_env:+$stage3_per_file_env }SIMPLE_NATIVE_GO_TO_END=$stage3_go_to_end"
  stage3_per_file_lane="$stage3_per_file_lane:gte=$stage3_go_to_end"
  stage3_mir_shard_count=
  if [ "$stage3_file_workers" = 0 ] || [ -n "${SIMPLE_MIR_SHARD_COUNT:-}" ]; then
    stage3_mir_shard_count=${SIMPLE_MIR_SHARD_COUNT:-${SIMPLE_BOOTSTRAP_STAGE3_MIR_SHARD_COUNT:-9}}
    case "$stage3_mir_shard_count" in
      ''|*[!0-9]*|0*|????*) stage3_mir_shard_count= ;;
    esac
    if [ -z "$stage3_mir_shard_count" ] || [ "$stage3_mir_shard_count" -gt 128 ]; then
      echo "error: Stage 3 MIR shard count must be an integer 1..128 (SIMPLE_MIR_SHARD_COUNT or SIMPLE_BOOTSTRAP_STAGE3_MIR_SHARD_COUNT)" >&2
      exit 1
    fi
    if [ "${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-0}" != 1 ]; then
      echo "error: SIMPLE_MIR_SHARD_COUNT=$stage3_mir_shard_count selects phased MIR sharding, which is debug-only; set SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 to use it" >&2
      exit 1
    fi
    stage3_per_file_env="$stage3_per_file_env SIMPLE_MIR_SHARD_COUNT=$stage3_mir_shard_count"
    stage3_per_file_lane="$stage3_per_file_lane:msc=$stage3_mir_shard_count"
  fi
  stage3_lowering_lane="per-file$stage3_per_file_lane"
fi
stage3_single_low_mem_env=
if [ "$stage3_lowering_lane" != whole-program ] && [ "${stage3_file_workers:-1}" != 0 ] && [ "$stage3_threads" -le 1 ]; then
  stage3_single_low_mem_env=SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1
fi
# Keep the hash, transcribed compiler environment and worker route in agreement
# for the opt-in low-memory HIR residency lane. The launchers below also pass
# these values through systemd/cgroup boundaries, which may drop ambient env.
stage3_streaming_surfaces=0 stage3_mir_interface_hir_env= stage3_mir_shard_count_env=
if [ "${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}" = 1 ]; then
  [ "${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-0}" = 1 ] || {
    echo "error: SIMPLE_MIR_SHARD_INTERFACE_HIR=1 is a phased-route debug knob; set SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 to use it" >&2
    exit 1
  }
  stage3_streaming_surfaces=1
  stage3_mir_interface_hir_env=SIMPLE_MIR_SHARD_INTERFACE_HIR=1
  if [ "$stage3_lowering_lane" = whole-program ]; then
    stage3_mir_shard_count_env="SIMPLE_MIR_SHARD_COUNT=${SIMPLE_MIR_SHARD_COUNT:-8}"
  fi
fi
stage3_file_worker_batch_env=
if [ -n "${SIMPLE_FILE_WORKER_BATCH:-}" ]; then
  stage3_file_worker_batch_env="SIMPLE_FILE_WORKER_BATCH=${SIMPLE_FILE_WORKER_BATCH}"
fi
# Windows shard-worker warm-cache workaround (W24/W27, 2026-11-23). The Stage 3
# MIR shard workers AV (0xC0000005 at claimed=0) reading back the frontend
# parse cache (.fpc); the working configuration is SIMPLE_MIR_SHARDING=1 plus
# SIMPLE_FRONTEND_CACHE=0. Both are explicit, validated single-variable
# pass-throughs (unset | 0 | 1, anything else refused), baked into the args
# hash AND the transcribed invocation (the worker re-validates and emits the
# same words). Unset reproduces the pinned argv byte-for-byte:
# SIMPLE_MIR_SHARDING stays absent and SIMPLE_FRONTEND_CACHE stays at its
# pinned 1, so an explicit SIMPLE_FRONTEND_CACHE=1 is the same invocation.
# No default changes. Bug:
# doc/08_tracking/bug/stage3_resume_drops_mir_sharding_frontend_cache_env_2026-11-23.md
stage3_mir_sharding_env= stage3_frontend_cache=1
case "${SIMPLE_MIR_SHARDING:-}" in
  '') ;;
  0) stage3_mir_sharding_env="SIMPLE_MIR_SHARDING=0" ;;
  1)
    [ "${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-0}" = 1 ] || {
      echo "error: SIMPLE_MIR_SHARDING=1 is a phased-route debug knob; set SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 to use it" >&2
      exit 1
    }
    stage3_mir_sharding_env="SIMPLE_MIR_SHARDING=1"
    ;;
  *) echo "error: SIMPLE_MIR_SHARDING must be unset, 0 or 1" >&2; exit 1 ;;
esac
case "${SIMPLE_FRONTEND_CACHE:-}" in
  '') ;;
  0|1) stage3_frontend_cache=$SIMPLE_FRONTEND_CACHE ;;
  *) echo "error: SIMPLE_FRONTEND_CACHE must be unset, 0 or 1" >&2; exit 1 ;;
esac
stage3_cold_init_env=
case "${SIMPLE_SCV_INVENTORY_COLD_INIT:-}" in
  '') ;;
  1) stage3_cold_init_env="SIMPLE_SCV_INVENTORY_COLD_INIT=1" ;;
  *) echo "error: SIMPLE_SCV_INVENTORY_COLD_INIT must be unset or exactly 1" >&2; exit 1 ;;
esac
stage3_compiler_ceiling_env=$(bootstrap_stage3_compiler_ceiling_environment) || \
  bootstrap_stage3_error 'invalid new Stage 3 compiler RSS ceiling'
stage3_compiler_cap=
if [ -n "$stage3_compiler_ceiling_env" ]; then
  # systemd user services do not inherit the invoking shell. Admit the
  # caller's mode/fixture/cap here, then transport its exact cap separately
  # from the ceiling. The worker re-probes live headroom before execution.
  . "$root/scripts/bootstrap/lib/tree-rss-policy.shs"
  bootstrap_tree_rss_resolve "$stage3_threads" "$root" || \
    bootstrap_stage3_error "$bootstrap_tree_rss_refusal"
  stage3_compiler_cap=$bootstrap_tree_rss_cap_kib
elif [ "$stage3_guard_watch" = linux-proc-memavailable ]; then
  # No elevated ceiling: give the compiler tree the MemoryHigh budget this
  # admission already reserved, within the default hard ceiling
  # (bootstrap_tree_rss_stage3_default_cap_kib), instead of the 8 GiB
  # compile-worker default. SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB, when set,
  # overrides it; either value is re-validated against that ceiling here and
  # again by the transcript owner.
  . "$root/scripts/bootstrap/lib/tree-rss-policy.shs"
  bootstrap_tree_rss_resolve "$stage3_threads" "$root" || \
    bootstrap_stage3_error "$bootstrap_tree_rss_refusal"
  if [ -n "${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB:-}" ]; then
    # Operator pair: transported bare, attributed explicit-env by the owner.
    stage3_compiler_cap=$bootstrap_tree_rss_cap_kib
    stage3_compiler_cap_source=SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB
  else
    # Code default: transported as CAP:SOURCE:BOUND so the worker publishes
    # the attribution and the receipt never records it as an operator pair.
    stage3_compiler_cap=$(bootstrap_tree_rss_stage3_default_cap_attributed \
      "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" "$bootstrap_tree_rss_ceiling_kib") || \
      bootstrap_stage3_error 'invalid derived Stage 3 compiler RSS cap'
    stage3_compiler_cap_source="MemoryHigh ${SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB} MiB, hard ceiling ${bootstrap_tree_rss_ceiling_kib} KiB, attribution ${stage3_compiler_cap#*:}"
  fi
  echo "Stage 3 compiler tree RSS cap: ${stage3_compiler_cap%%:*} KiB (${stage3_compiler_cap_source})"
fi
# Activated units need the same Stage 3 selector as the inline build. Bind
# it to the resume receipt only for that opt-in, alongside the worker vector.
BSTAGE3_INVOCATION_CONTRACT=resume-stage3-v1
stage3_single_low_mem_env=
if [ -z "${stage3_whole_program_env:-}" ] && [ "${stage3_file_workers:-1}" != 0 ] && [ "$stage3_threads" -le 1 ]; then
  stage3_single_low_mem_env=SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1
fi
resume_mir_count=${stage3_mir_shard_count:-}
if [ -n "$stage3_whole_program_env" ]; then resume_mir_count=${stage3_mir_shard_count_env#*=}; fi
resume_shard_budget=$(bootstrap_stage3_resume_shard_budget "$root" "$stage3_threads" "$stage3_compiler_cap" "$stage3_rss_cap_mode") || exit 1
BSTAGE3_RESUME_SOURCE_ROOTS=$(printf '%s\n' "$stage3_source_policy" | awk '$0=="--source" { getline; printf "%s%s",sep,$0; sep=":" }')
BSTAGE3_RESUME_LIB_UNITS_ACTIVATE=${SIMPLE_LIB_UNITS_ACTIVATE:-0}
BSTAGE3_RESUME_POLICY="resume_whole_program=${stage3_bootstrap_flag:-0}
resume_lib_units_activate=${SIMPLE_LIB_UNITS_ACTIVATE:-0}
resume_file_workers=${stage3_file_workers:-}
resume_go_to_end=$stage3_go_to_end
resume_mir_shard_count=$resume_mir_count
resume_streaming=$stage3_streaming_surfaces
resume_file_worker_batch=${SIMPLE_FILE_WORKER_BATCH:-}
resume_mir_sharding=${SIMPLE_MIR_SHARDING:-}
resume_requested_route=$stage3_requested_route
resume_frontend_cache=$stage3_frontend_cache
resume_mission_critical=${SIMPLE_STAGE3_MISSION_CRITICAL:-0}
resume_reserve_bytes=${SIMPLE_BUILD_MEMORY_RESERVE_BYTES:-}
resume_cold_init=${SIMPLE_SCV_INVENTORY_COLD_INIT:-0}
resume_attempt_nonce=$stage3_attempt_nonce
resume_shard_budget=$resume_shard_budget
resume_rss_mode=$stage3_rss_cap_mode
resume_timeout=${SIMPLE_NATIVE_FILE_TIMEOUT:-}
resume_compiler_ceiling=${stage3_compiler_ceiling_env#*=}
resume_diagnostics=$(printf "%s" "$stage3_diagnostic_env" | tr "\n" " ")"
stage3_args=$(bootstrap_stage3_args_sha256 \
  "RUST_LOG=error" "LIBRARY_PATH=" "SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256=absent" \
  "SIMPLE_BOOTSTRAP=$stage3_bootstrap_flag" ${stage3_whole_program_env} ${stage3_lib_units_env} ${stage3_per_file_env} ${stage3_single_low_mem_env} \
  ${stage3_lib_units_env:+SIMPLE_BOOTSTRAP_STAGE3=1} \
  "SIMPLE_ABI_POLICY=$resume_abi_policy" \
  "SIMPLE_ABI_ADMISSION_RECEIPT=$stage2_admission" \
  "SIMPLE_NO_DEPRECATED_WARNINGS=1" \
  "SIMPLE_STAGE3_STREAMING_SURFACES=$stage3_streaming_surfaces" \
  ${stage3_mir_interface_hir_env} ${stage3_mir_shard_count_env} ${stage3_file_worker_batch_env} ${stage3_mir_sharding_env} \
  "SIMPLE_BOOTSTRAP_STAGE3_REQUESTED_ROUTE=$stage3_requested_route" \
  "SIMPLE_BOOTSTRAP_STAGE3_FALLBACK_ROUTE=$stage3_fallback_route" \
  "SIMPLE_FRONTEND_CACHE=$stage3_frontend_cache" "SIMPLE_FRONTEND_CACHE_DIR=$stage3_cache/frontend" \
  "SIMPLE_HIR_CACHE=1" "SIMPLE_HIR_CACHE_DIR=$stage3_cache/hir" \
  "MALLOC_ARENA_MAX=2" "MALLOC_TRIM_THRESHOLD_=0" \
  "SIMPLE_NATIVE_ARENA_DECLS=1" "SIMPLE_NO_STUB_FALLBACK=1" \
  "SIMPLE_PACKAGE_INDEX_COLD_INIT=1" \
  ${stage3_mc_env} ${stage3_cold_init_env} \
  "SIMPLE_BUILD_PROGRESS_EVENTS=$progress" \
  "SIMPLE_COMPILER_PHASE_PROFILE=1" \
  "SIMPLE_COMPILER_PHASE_PROFILE_FILE=$phase_profile" \
  "SIMPLE_MEM_SNAPSHOT_FILE=$memory_snapshot" \
  "SIMPLE_EVIDENCE_RUN_ID=$evidence_run_id" \
  "LLVM_DISABLE_ABI_BREAKING_CHECKS_ENFORCING=1" \
  "SIMPLE_NATIVE_BUILD_TARGET=$platform" "SIMPLE_NATIVE_BUILD_THREADS=$stage3_threads" \
  "SIMPLE_NATIVE_BUILD_CACHE_DIR=$stage3_cache" "SIMPLE_RUNTIME_PATH=$runtime" \
  "SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap" "SIMPLE_BINARY=$admitted" \
  ${stage3_diagnostic_env} \
  ${stage3_compiler_ceiling_env:+"$stage3_compiler_ceiling_env"} \
  native-build --target "$platform" --backend "$stage2_backend" \
  --runtime-bundle core-c-bootstrap --threads "$stage3_threads" \
  ${stage3_timeout_args} --cache-dir "$stage3_cache" \
  --mode dynload --runtime-path "$runtime" -o "$candidate" \
  "$@" src/app/cli/main.spl)

bootstrap_planner_v2_verify_parent_compiler_binding \
  "$planner_admission" "$stage2" "$admitted" || exit 64

set +e
worker="$root/scripts/bootstrap/lib/stage3-native-build-worker.sh"
[ -x "$worker" ] || bootstrap_stage3_error "Stage 3 cgroup worker is not executable: $worker"
stage3_timeout_seconds=${SIMPLE_NATIVE_FILE_TIMEOUT:-}
if [ "$stage3_guard_watch" = linux-proc-memavailable ] &&
   [ "$stage3_containment_backend" = cgroupfs ]; then
  bootstrap_stage3_cgroupfs_call validate >/dev/null ||
    bootstrap_stage3_error 'cgroupfs authority changed before launch'
  "$stage3_cgroupfs_python" -I "$stage3_cgroupfs_helper" join \
    --group "$stage3_guard_unit" \
    --high "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" \
    --maximum "$SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB" -- \
    env SIMPLE_ALLOW_PHASED_DEBUG_BUILD="${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-}" SIMPLE_MIR_SHARD_INTERFACE_HIR="${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}" SIMPLE_MIR_SHARD_COUNT="${SIMPLE_MIR_SHARD_COUNT:-}" SIMPLE_FILE_WORKER_BATCH="${SIMPLE_FILE_WORKER_BATCH:-}" SIMPLE_MIR_SHARDING="${SIMPLE_MIR_SHARDING:-}" SIMPLE_FRONTEND_CACHE="${SIMPLE_FRONTEND_CACHE:-}" SIMPLE_LIB_UNITS_ACTIVATE="${SIMPLE_LIB_UNITS_ACTIVATE:-}" "$worker" "$stage3_transcript" "$root" "$stage3_log" "$home" "$tmp" \
    "$path" "$admitted" "$platform" "$stage2_backend" "$stage3_threads" \
    "$stage3_timeout_seconds" "$stage3_cache" "$runtime" "$candidate" \
    "$progress" "$phase_profile" "$memory_snapshot" "$evidence_run_id" \
    "$stage3_requested_route" "$stage3_fallback_route" "$stage3_process_max_kib" \
    "$stage3_mc_env" "$stage3_cold_init_env" "$stage3_diagnostic_env" \
    "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" \
    "$resume_abi_policy" "$stage2_admission" "$resume_abi_receipt_sha" "$stage3_compiler_ceiling_env" "$stage3_compiler_cap" "$stage3_observation_budget_ms" "$stage3_lowering_lane" "$stage3_rss_cap_mode" --stage3-source-policy-v1 "$@" &
elif [ "$stage3_guard_watch" = linux-proc-memavailable ]; then
  systemd-run --user --quiet --wait --collect --unit="$stage3_guard_unit" \
    --property=KillMode=control-group \
    --property="MemoryHigh=${SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB}M" \
    --property="MemoryMax=${SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB}M" \
    env SIMPLE_ALLOW_PHASED_DEBUG_BUILD="${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-}" SIMPLE_MIR_SHARD_INTERFACE_HIR="${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}" SIMPLE_MIR_SHARD_COUNT="${SIMPLE_MIR_SHARD_COUNT:-}" SIMPLE_FILE_WORKER_BATCH="${SIMPLE_FILE_WORKER_BATCH:-}" SIMPLE_MIR_SHARDING="${SIMPLE_MIR_SHARDING:-}" SIMPLE_FRONTEND_CACHE="${SIMPLE_FRONTEND_CACHE:-}" SIMPLE_LIB_UNITS_ACTIVATE="${SIMPLE_LIB_UNITS_ACTIVATE:-}" "$worker" "$stage3_transcript" "$root" "$stage3_log" "$home" "$tmp" \
    "$path" "$admitted" "$platform" "$stage2_backend" "$stage3_threads" \
    "$stage3_timeout_seconds" "$stage3_cache" "$runtime" "$candidate" \
    "$progress" "$phase_profile" "$memory_snapshot" "$evidence_run_id" \
    "$stage3_requested_route" "$stage3_fallback_route" "$stage3_process_max_kib" \
    "$stage3_mc_env" "$stage3_cold_init_env" "$stage3_diagnostic_env" \
    "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" \
    "$resume_abi_policy" "$stage2_admission" "$resume_abi_receipt_sha" "$stage3_compiler_ceiling_env" "$stage3_compiler_cap" "$stage3_observation_budget_ms" "$stage3_lowering_lane" "$stage3_rss_cap_mode" --stage3-source-policy-v1 "$@" &
elif case "$platform" in *-apple-darwin*) true ;; *) false ;; esac; then
  # Darwin has no cgroup and rejects RLIMIT_AS, so the worker skips `ulimit -v`.
  # The watchdog must honor a Stage 3 process cap configured below the tree
  # cap, while retaining the stricter existing tree cap by default.
  # Stage 3 compiles the whole compiler in one process; 6-7 GB tripped in HIR on
  # macOS. Default macOS Stage 3 to max(11 GiB, host_kib / 3) capped at 20 GiB.
  # Export it so the transcribed-run watchdog inside the worker applies the same tree cap.
  if [ -z "${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB:-}" ]; then
    SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=$(bootstrap_stage3_memory_darwin_default_cap_kib 2>/dev/null || printf '11534336\n')
  fi
  : "${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB:=11534336}"
  export SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB
  stage3_darwin_rss_cap_kib=$(bootstrap_stage3_memory_darwin_rss_cap_kib \
    "$stage3_process_max_kib" \
    "$SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB") ||
    bootstrap_stage3_error 'invalid Darwin Stage 3 RSS cap'
  stage3_darwin_rss_session_mode=$(bootstrap_stage3_memory_darwin_session_mode)
  perl "$root/scripts/resource/process-tree-rss-watchdog.pl" \
    --session-mode="$stage3_darwin_rss_session_mode" \
    --rss-cap-mode="$stage3_rss_cap_mode" \
    --max-rss-kib="$stage3_darwin_rss_cap_kib" \
    --interval-ms="${SIMPLE_PROCESS_TREE_RSS_INTERVAL_MS:-100}" \
    --receipt="$stage3_log.rss.env" -- \
    env SIMPLE_ALLOW_PHASED_DEBUG_BUILD="${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-}" SIMPLE_MIR_SHARD_INTERFACE_HIR="${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}" SIMPLE_MIR_SHARD_COUNT="${SIMPLE_MIR_SHARD_COUNT:-}" SIMPLE_FILE_WORKER_BATCH="${SIMPLE_FILE_WORKER_BATCH:-}" SIMPLE_MIR_SHARDING="${SIMPLE_MIR_SHARDING:-}" SIMPLE_FRONTEND_CACHE="${SIMPLE_FRONTEND_CACHE:-}" SIMPLE_LIB_UNITS_ACTIVATE="${SIMPLE_LIB_UNITS_ACTIVATE:-}" "$worker" "$stage3_transcript" "$root" "$stage3_log" "$home" "$tmp" \
    "$path" "$admitted" "$platform" "$stage2_backend" "$stage3_threads" \
    "$stage3_timeout_seconds" "$stage3_cache" "$runtime" "$candidate" \
    "$progress" "$phase_profile" "$memory_snapshot" "$evidence_run_id" \
    "$stage3_requested_route" "$stage3_fallback_route" "$stage3_process_max_kib" \
    "$stage3_mc_env" "$stage3_cold_init_env" "$stage3_diagnostic_env" \
    "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" \
    "$resume_abi_policy" "$stage2_admission" "$resume_abi_receipt_sha" "$stage3_compiler_ceiling_env" "$stage3_compiler_cap" "$stage3_observation_budget_ms" "$stage3_lowering_lane" "$stage3_rss_cap_mode" --stage3-source-policy-v1 "$@" &
else
  env SIMPLE_ALLOW_PHASED_DEBUG_BUILD="${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-}" SIMPLE_MIR_SHARD_INTERFACE_HIR="${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}" SIMPLE_MIR_SHARD_COUNT="${SIMPLE_MIR_SHARD_COUNT:-}" SIMPLE_FILE_WORKER_BATCH="${SIMPLE_FILE_WORKER_BATCH:-}" SIMPLE_MIR_SHARDING="${SIMPLE_MIR_SHARDING:-}" SIMPLE_FRONTEND_CACHE="${SIMPLE_FRONTEND_CACHE:-}" SIMPLE_LIB_UNITS_ACTIVATE="${SIMPLE_LIB_UNITS_ACTIVATE:-}" "$worker" "$stage3_transcript" "$root" "$stage3_log" "$home" "$tmp" \
    "$path" "$admitted" "$platform" "$stage2_backend" "$stage3_threads" \
    "$stage3_timeout_seconds" "$stage3_cache" "$runtime" "$candidate" \
    "$progress" "$phase_profile" "$memory_snapshot" "$evidence_run_id" \
    "$stage3_requested_route" "$stage3_fallback_route" "$stage3_process_max_kib" \
    "$stage3_mc_env" "$stage3_cold_init_env" "$stage3_diagnostic_env" \
    "$SIMPLE_BOOTSTRAP_STAGE3_MEMORY_HIGH_MIB" \
    "$resume_abi_policy" "$stage2_admission" "$resume_abi_receipt_sha" "$stage3_compiler_ceiling_env" "$stage3_compiler_cap" "$stage3_observation_budget_ms" "$stage3_lowering_lane" "$stage3_rss_cap_mode" --stage3-source-policy-v1 "$@" &
fi
stage3_guard_pid=$!
stage3_guard_tripped=0
stage3_guard_reserve_kib=$((SIMPLE_BOOTSTRAP_STAGE3_RUNTIME_RESERVE_MIB * 1024))
while [ "$stage3_guard_watch" = linux-proc-memavailable ] && kill -0 "$stage3_guard_pid" 2>/dev/null; do
  stage3_guard_available_kib=$(awk '/^MemAvailable:/ { print $2; exit }' /proc/meminfo 2>/dev/null || true)
  case "$stage3_guard_available_kib" in
    ''|*[!0-9]*)
      stage3_guard_tripped=1
      echo 'runtime_headroom_watch_result=probe-failed' >>"$memory_admission"
      ;;
    *)
      if [ "$stage3_guard_available_kib" -le "$stage3_guard_reserve_kib" ]; then
        stage3_guard_tripped=1
        echo "runtime_headroom_watch_result=reserve-crossed" >>"$memory_admission"
        echo "runtime_headroom_watch_available_kib=$stage3_guard_available_kib" >>"$memory_admission"
      fi
      ;;
  esac
  [ "$stage3_guard_tripped" -eq 0 ] || {
    # Stop descendants before the supervising subshell. This preserves the
    # host and makes the wrapper's nonzero result authoritative; cache files
    # already atomically published remain reusable on the next admitted run.
    if bootstrap_stage3_memory_terminate_unit "$stage3_guard_unit" \
        "$memory_admission"; then
      echo 'runtime_headroom_watch_shutdown=verified' >>"$memory_admission"
      # systemd-run --wait normally exits with the now-terminal service. Keep
      # wrapper shutdown bounded even if its D-Bus client wedges afterward.
      stage3_supervisor_wait=0
      while kill -0 "$stage3_guard_pid" 2>/dev/null &&
            [ "$stage3_supervisor_wait" -lt 5 ]; do
        sleep 1
        stage3_supervisor_wait=$((stage3_supervisor_wait + 1))
      done
      if kill -0 "$stage3_guard_pid" 2>/dev/null; then
        kill -TERM "$stage3_guard_pid" 2>/dev/null || true
        sleep 1
      fi
      kill -0 "$stage3_guard_pid" 2>/dev/null &&
        kill -KILL "$stage3_guard_pid" 2>/dev/null || true
    else
      echo 'runtime_headroom_watch_shutdown=unverified' >>"$memory_admission"
      # The child may still own or mutate candidate/cache output.  Do not wait
      # without a bound and do not release the output lock.  The retained lock
      # is the fail-closed recovery signal for an operator to inspect.
      bootstrap_resume_release_lock=0
      bootstrap_resume_verdict \
        'ABORTED: stage=stage3-native-build exit=125 signal=none reason=shutdown-unverified-lock-retained'
      exit 125
    fi
    break
  }
  sleep 2
done
wait "$stage3_guard_pid"
status=$?
bootstrap_cache_report_log "$stage3_log"
if [ "$stage3_containment_backend" = cgroupfs ]; then
  bootstrap_stage3_memory_terminate_unit "$stage3_guard_unit" \
    "$memory_admission" || status=125
fi
if [ -n "$stage3_guard_unit" ] &&
   ! bootstrap_stage3_memory_unit_inactive "$stage3_guard_unit"; then
  echo 'runtime_headroom_watch_shutdown=unverified-after-supervisor-exit' \
    >>"$memory_admission"
  bootstrap_resume_release_lock=0
  bootstrap_resume_verdict \
    'ABORTED: stage=stage3-native-build exit=125 signal=none reason=cgroup-still-populated-lock-retained'
  exit 125
fi
if [ "$stage3_guard_tripped" -eq 0 ]; then
  echo 'runtime_headroom_watch_result=completed' >>"$memory_admission"
else
  status=125
fi
set -e
effective_status=0
bootstrap_stage3_resume_effective_status "$status" "$stage3_log" \
  "$candidate" || effective_status=$?
worker_status=$bootstrap_stage3_resume_worker_status
diagnostic_class=$bootstrap_stage3_resume_diagnostic_class
signal_identity=$bootstrap_stage3_resume_signal_identity
if [ "$effective_status" -eq 0 ]; then
  bootstrap_stage3_require_parallel_hir stage3 native-build "$stage3_log" || {
    effective_status=$?
    case "$effective_status" in
      1) diagnostic_class=serial-hir-fallback ;;
      2) diagnostic_class=hir-log-unreadable ;;
    esac
  }
fi
if ! bootstrap_stage3_resume_write_status_receipt "$stage3_status" \
  "$stage3_log" "$stage3_transcript" "$status" "$effective_status" \
  "$worker_status" "$stage3_requested_route" "$stage3_fallback_route" \
  "$diagnostic_class" "$signal_identity"; then
  rm -f "$candidate" "$stage3_sanity" "$manifest"
  echo "error: Stage 3 native-build status receipt publication failed" >&2
  exit 125
fi
if [ "$effective_status" -ne 0 ]; then
  rm -f "$candidate" "$stage3_sanity" "$manifest"
  echo "error: Stage 3 native-build failed (shell=$status worker=$worker_status effective=$effective_status class=$diagnostic_class signal=$signal_identity route=$stage3_requested_route fallback=$stage3_fallback_route)" >&2
  exit "$effective_status"
fi
bootstrap_cache_report_log "$stage3_log"
! grep -qE '^(Build complete: [0-9]+ compiled|Linked: .* via clang)' "$stage3_log" || exit 1
[ "$(bootstrap_stage3_hash_file "$admitted")" = "$admitted_sha" ] || exit 1
runtime_check="$archive/runtime-after.$$"
bootstrap_stage3_directory_snapshot "$runtime_check" "$runtime"
cmp -s "$runtime_admitted" "$runtime_check"
rm -f "$runtime_check"

CANDIDATE_FRONTEND_ROOT=$root
# Host-config sanity_build_timeout_seconds fills an unset caller value (same
# key as bootstrap-from-scratch.sh); must precede the `:-180` default.
bootstrap_host_apply_sanity_build_timeout "$root" || exit 64
COMPILER_PROBE_TIMEOUT_SECONDS=${COMPILER_PROBE_TIMEOUT_SECONDS:-5}
COMPILER_BUILD_TIMEOUT_SECONDS=${COMPILER_BUILD_TIMEOUT_SECONDS:-180}
COMPILER_EXEC_TIMEOUT_SECONDS=${COMPILER_EXEC_TIMEOUT_SECONDS:-5}
COMPILER_CHECK_KILL_GRACE_SECONDS=${COMPILER_CHECK_KILL_GRACE_SECONDS:-1}
. "$root/scripts/check/cert/redeploy_gate/candidate_frontend_admission.shs"
bootstrap_stage_sanity() (
  candidate_sanity=$1 evidence=$2 sanity_home=$3 sanity_tmp=$4 sanity_path=$5
  sanity_repo_root=$root
  sanity_bootstrap_whole_program_present=${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM+x}
  sanity_bootstrap_whole_program=${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM-}
  if [ "$sanity_bootstrap_whole_program_present" = x ] &&
     [ "$sanity_bootstrap_whole_program" != 1 ]; then
    echo 'bootstrap-sanity-error: phase=resource-validation reason=invalid-bootstrap-whole-program raw_status=125' >&2
    return 125
  fi
  version_expect_status=0
  version_expected=$(bootstrap_stage3_canonical_version "$sanity_repo_root") || \
    version_expect_status=1
  # The outer guard owns these values. Scrubbing them makes the bounded-log
  # collector create a new session, escaping the still-active outer monitor.
  # Validate before any candidate execution, and preserve presence (including
  # malformed/empty contracts) rather than silently falling back to standalone.
  if [ "${SIMPLE_BOOTSTRAP_SESSION_ID+x}${SIMPLE_BOOTSTRAP_SESSION_EXEC+x}" != "" ]; then
    case "${SIMPLE_BOOTSTRAP_SESSION_ID:-}" in ''|*[!0-9]*|0)
      echo 'bootstrap-sanity-error: phase=session-validation reason=invalid-session-id raw_status=125' >&2
      return 125 ;; esac
    case "${SIMPLE_BOOTSTRAP_SESSION_EXEC:-}" in /*) ;; *)
      echo 'bootstrap-sanity-error: phase=session-validation reason=invalid-session-helper raw_status=125' >&2
      return 125 ;; esac
    "${SIMPLE_BOOTSTRAP_SESSION_EXEC}" --check || {
      echo 'bootstrap-sanity-error: phase=session-validation reason=session-check-failed raw_status=125' >&2
      return 125
    }
  fi
  case "${SIMPLE_BOOTSTRAP_RSS_CAP_MODE-enforce}" in enforce|monitor) ;; *)
    echo 'bootstrap-sanity-error: phase=session-validation reason=invalid-rss-cap-mode raw_status=125' >&2
    return 125 ;; esac
  # The scrub below also drops COMPUTERNAME/HOSTNAME, so without this the
  # compiler's start guard cannot see the caller's reserve nor resolve the
  # host config, and falls back to its 24 GiB cap
  # (src/app/cli/shard_mem_clamp.spl BUILD_MEMORY_RESERVE_CAP_KIB_V1). The
  # host-config mem_reserve_free_mib is already folded into this env var by
  # bootstrap_host_apply_memory_reserve above. Same validated pass-through as
  # bootstrap-from-scratch.sh's bootstrap_stage_sanity: preserve absence (the
  # compiler owns its default), reject a malformed explicit value.
  sanity_memory_reserve_present=${SIMPLE_BUILD_MEMORY_RESERVE_BYTES+x}
  sanity_memory_reserve=${SIMPLE_BUILD_MEMORY_RESERVE_BYTES-}
  if [ "$sanity_memory_reserve_present" = x ]; then
    case "$sanity_memory_reserve" in ''|0*|*[!0-9]*)
      echo 'bootstrap-sanity-error: phase=resource-validation reason=invalid-build-memory-reserve raw_status=125' >&2
      return 125 ;;
    esac
    if [ "${#sanity_memory_reserve}" -lt 4 ] ||
       { [ "${#sanity_memory_reserve}" -eq 4 ] && [ "$sanity_memory_reserve" -lt 1024 ]; }; then
      echo 'bootstrap-sanity-error: phase=resource-validation reason=invalid-build-memory-reserve raw_status=125' >&2
      return 125
    fi
    if [ "${#sanity_memory_reserve}" -gt 19 ] ||
       { [ "${#sanity_memory_reserve}" -eq 19 ] &&
         [ "${sanity_memory_reserve%??????????????????}" = 9 ] &&
         [ "${sanity_memory_reserve#?}" -gt 223372036854775807 ]; }; then
      echo 'bootstrap-sanity-error: phase=resource-validation reason=invalid-build-memory-reserve raw_status=125' >&2
      return 125
    fi
  fi
  for name in $(env | sed 's/=.*//'); do
    case "$name" in
      SIMPLE_BOOTSTRAP_SESSION_ID|SIMPLE_BOOTSTRAP_SESSION_EXEC|SIMPLE_BOOTSTRAP_RSS_CAP_MODE) continue ;;
      ''|[0-9]*|*[!A-Za-z0-9_]*) continue ;;
    esac
    unset "$name"
  done
  HOME=$sanity_home TMPDIR=$sanity_tmp PATH=$sanity_path LC_ALL=C LANG=C
  export HOME TMPDIR PATH LC_ALL LANG
  if [ "$sanity_bootstrap_whole_program_present" = x ]; then
    SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=$sanity_bootstrap_whole_program
    export SIMPLE_BOOTSTRAP_WHOLE_PROGRAM
  fi
  if [ "$sanity_memory_reserve_present" = x ]; then
    SIMPLE_BUILD_MEMORY_RESERVE_BYTES=$sanity_memory_reserve
    export SIMPLE_BUILD_MEMORY_RESERVE_BYTES
  fi
  evidence_tmp="$evidence.tmp.$$"
  frontend_log="$evidence.frontend-driver.log"
  frontend0_log="$evidence.frontend-bootstrap-0.log"
  frontend0_receipt="$evidence.frontend-bootstrap-0.status.env"
  frontend1_log="$evidence.frontend-bootstrap-1.log"
  frontend1_receipt="$evidence.frontend-bootstrap-1.status.env"
  candidate_frontend_capture_setup "${frontend0_log%/*}" || {
    sanity_capture_status=$?
    echo "bootstrap-sanity-error: phase=frontend-capture reason=capture-setup-failed raw_status=${sanity_capture_status}" >&2
    return "${sanity_capture_status}"
  }
  frontend_log_authority=$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend_log##*/}
  frontend_hash_or_dash() { [ -f "$1" ] && bootstrap_stage3_hash_file "$1" || echo -; }
  rm -f "$frontend_log" "$frontend0_log" "$frontend0_receipt" \
    "$frontend1_log" "$frontend1_receipt"
  before=$(bootstrap_stage3_hash_file "$candidate_sanity")
  version_status=0; version=$(run_timeout 10 "$candidate_sanity" --version 2>&1) || version_status=$?
  version_match_status=1
  if [ "$version_expect_status" -eq 0 ] && \
    [ "$version" = "Simple v$version_expected" ]; then
    version_match_status=0
  fi
  # Negative control for the current src/app/cli/main.spl entry (the same
  # route bootstrap-from-scratch.sh records): an unknown token exits 2 with
  # "file not found:"; main.spl accepts `run`, so the retired probe cannot pass.
  unsupported_status=0
  unsupported=$(run_timeout 10 "$candidate_sanity" bootstrap-retired-entry-probe 2>&1) || unsupported_status=$?
  frontend_status=0
  CANDIDATE_FRONTEND_BACKEND="$stage2_backend" \
    CANDIDATE_FRONTEND_BOOTSTRAP=0 \
    CANDIDATE_FRONTEND_LOG_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend0_log##*/}" \
    CANDIDATE_FRONTEND_LOG_DISPLAY_PATH="$frontend0_log" \
    CANDIDATE_FRONTEND_STATUS_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend0_receipt##*/}" \
    candidate_frontend_pinned_smoke "$candidate_sanity" "$frontend_log_authority" || frontend_status=$?
  frontend_bootstrap_status=0
  frontend_bootstrap_ran=false
  if [ "$frontend_status" -eq 0 ]; then
    frontend_bootstrap_ran=true
    CANDIDATE_FRONTEND_BACKEND="$stage2_backend" \
      CANDIDATE_FRONTEND_BOOTSTRAP=1 \
      CANDIDATE_FRONTEND_LOG_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend1_log##*/}" \
      CANDIDATE_FRONTEND_LOG_DISPLAY_PATH="$frontend1_log" \
      CANDIDATE_FRONTEND_STATUS_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend1_receipt##*/}" \
      candidate_frontend_pinned_smoke "$candidate_sanity" "$frontend_log_authority" || \
      frontend_bootstrap_status=$?
    frontend_status=$frontend_bootstrap_status
  fi
  after=$(bootstrap_stage3_hash_file "$candidate_sanity")
  sanity_status=fail
  if [ "$version_status" -eq 0 ] && [ "$version_expect_status" -eq 0 ] && \
    [ "$version_match_status" -eq 0 ] && \
    [ "$unsupported_status" -eq 2 ] && case "$unsupported" in *"file not found: bootstrap-retired-entry-probe"*) true;; *) false;; esac && \
    [ "$frontend_status" -eq 0 ] && [ "$before" = "$after" ]; then sanity_status=pass; fi
  { echo schema=simple-bootstrap-sanity-evidence-v1; echo status="$sanity_status"; \
    echo candidate_sha256_before="$before"; echo version_status="$version_status"; \
    echo version_output="$version"; echo version_expected="$version_expected"; \
    echo version_expect_status="$version_expect_status"; \
    echo version_match_status="$version_match_status"; \
    echo unsupported_status="$unsupported_status"; \
    printf 'unsupported_output_sha256=%s\n' "$(printf %s "$unsupported" | bootstrap_stage3_hash_stream)"; \
    echo frontend_smoke_status="$frontend_status"; \
    echo frontend_smoke_backend="$stage2_backend"; \
    echo frontend_smoke_bootstrap_mode_status="$frontend_bootstrap_status"; \
    echo frontend_smoke_bootstrap0_raw_status="$([ -f "$frontend0_receipt" ] && sed -n 's/^raw_status=//p' "$frontend0_receipt" || echo "$frontend_status")"; \
    echo frontend_smoke_bootstrap0_log_path="$frontend0_log"; \
    echo frontend_smoke_bootstrap0_log_sha256="$(frontend_hash_or_dash "$frontend0_log")"; \
    echo frontend_smoke_bootstrap0_status_path="$frontend0_receipt"; \
    echo frontend_smoke_bootstrap0_status_sha256="$(frontend_hash_or_dash "$frontend0_receipt")"; \
    echo frontend_smoke_bootstrap1_ran="$frontend_bootstrap_ran"; \
    echo frontend_smoke_bootstrap1_raw_status="$([ -f "$frontend1_receipt" ] && sed -n 's/^raw_status=//p' "$frontend1_receipt" || echo not-run)"; \
    echo frontend_smoke_bootstrap1_log_path="$([ "$frontend_bootstrap_ran" = true ] && echo "$frontend1_log" || echo -)"; \
    echo frontend_smoke_bootstrap1_log_sha256="$([ "$frontend_bootstrap_ran" = true ] && frontend_hash_or_dash "$frontend1_log" || echo -)"; \
    echo frontend_smoke_bootstrap1_status_path="$([ "$frontend_bootstrap_ran" = true ] && echo "$frontend1_receipt" || echo -)"; \
    echo frontend_smoke_bootstrap1_status_sha256="$([ "$frontend_bootstrap_ran" = true ] && frontend_hash_or_dash "$frontend1_receipt" || echo -)"; \
    echo frontend_smoke_output_sha256="$(frontend_hash_or_dash "$frontend_log")"; \
    echo frontend_smoke_driver_log_path="$frontend_log"; \
    echo frontend_smoke_driver_log_sha256="$(frontend_hash_or_dash "$frontend_log")"; \
    echo candidate_sha256_after="$after"; } >"$evidence_tmp"
  mv "$evidence_tmp" "$evidence"; [ "$sanity_status" = pass ]
)
SIMPLE_RT_OBJ_CACHE_DIR="$stage3_cache/rt-obj" \
  bootstrap_stage_sanity "$candidate" "$stage3_sanity" "$home" "$tmp" "$path"
bootstrap_stage3_source_snapshot "$source_after" "$root"
bootstrap_stage3_git_state "$root" "$git_after"
bootstrap_stage3_tool_authority_snapshot "$tool_after" "$path" "$root"
if cmp -s "$source_before" "$source_after"; then :; else
  source_cmp_status=$?
  printf 'error: Stage 3 postbuild source snapshot comparison failed: %s differs from or cannot be compared with %s; Stage 3 was not admitted\n' \
    "$source_before" "$source_after" >&2
  exit "$source_cmp_status"
fi
if cmp -s "$git_before" "$git_after"; then :; else
  git_cmp_status=$?
  printf 'error: Stage 3 postbuild git state comparison failed: %s differs from or cannot be compared with %s; Stage 3 was not admitted\n' \
    "$git_before" "$git_after" >&2
  exit "$git_cmp_status"
fi
if cmp -s "$tool_before" "$tool_after"; then :; else
  tool_cmp_status=$?
  printf 'error: Stage 3 postbuild tool authority comparison failed: %s differs from or cannot be compared with %s; Stage 3 was not admitted\n' \
    "$tool_before" "$tool_after" >&2
  exit "$tool_cmp_status"
fi

BSTAGE3_ROOT=$root BSTAGE3_MANIFEST=$manifest BSTAGE3_PLATFORM=$platform
BSTAGE3_BACKEND=$stage2_backend BSTAGE3_MODE=dynload BSTAGE3_SEED=$seed
BSTAGE3_SEED_STAMP=$stamp BSTAGE3_NATIVE_ALL=$native_all BSTAGE3_BACKFILL=$backfill
BSTAGE3_RUNTIME_ORIGIN_BEFORE=$runtime_origin_before BSTAGE3_RUNTIME_ORIGIN_AFTER=$runtime_origin_after
BSTAGE3_RUNTIME_ADMITTED_SNAPSHOT=$runtime_admitted BSTAGE3_TOOL_AUTHORITY=$tool_after
BSTAGE3_TOOL_AUTHORITY_BEFORE=$tool_before
BSTAGE3_STAGE2=$stage2 BSTAGE3_STAGE2_ADMITTED=$admitted
BSTAGE3_STAGE2_ADMISSION=$stage2_admission BSTAGE3_STAGE3=$candidate
BSTAGE3_SOURCE_BEFORE=$source_before BSTAGE3_SOURCE_AFTER=$source_after
BSTAGE3_STAGE2_LOG=$stage2_log BSTAGE3_STAGE3_LOG=$stage3_log
BSTAGE3_STAGE2_ARGS_SHA256=$stage2_args BSTAGE3_STAGE3_ARGS_SHA256=$stage3_args
BSTAGE3_STAGE2_THREADS=$stage2_threads BSTAGE3_STAGE3_THREADS=$stage3_threads
BSTAGE3_STAGE2_CACHE_DIR=$stage2_cache BSTAGE3_STAGE3_CACHE_DIR=$stage3_cache
BSTAGE3_RUNTIME_PATH=$runtime BSTAGE3_STAGE2_COMMAND_OUTPUT=$stage2
BSTAGE3_STAGE3_COMMAND_OUTPUT=$candidate BSTAGE3_BOOTSTRAP_SCRIPT=$script
BSTAGE3_HELPER=$helper BSTAGE3_HELPER_SHA256_BEFORE=$helper_sha_before
BSTAGE3_HELPER_BUNDLE_FINGERPRINT_BEFORE=$helper_bundle_before
BSTAGE3_BOOTSTRAP_SCRIPT_SHA256_BEFORE=$script_sha_before
BSTAGE3_SEED_INPUTS_FINGERPRINT=$seed_fingerprint BSTAGE3_SEED_FEATURES=
BSTAGE3_GIT_BEFORE=$git_before BSTAGE3_GIT_AFTER=$git_after
BSTAGE3_STAGE2_TRANSCRIPT=$stage2_transcript BSTAGE3_STAGE3_TRANSCRIPT=$stage3_transcript
BSTAGE3_STAGE2_SANITY=$stage2_sanity BSTAGE3_STAGE2_RECEIVER=$stage2_receiver
BSTAGE3_STAGE2_SANITY_DISPLAY=$stage2_sanity
BSTAGE3_STAGE2_SANITY_COMPANION_PARENT=$(dirname -- "$stage2_sanity")
BSTAGE3_STAGE3_SANITY=$stage3_sanity
BSTAGE3_MANIFEST_DISPLAY=$manifest
BSTAGE3_STAGE2_RECEIVER_LOG="$(dirname -- "$stage2_receiver")/stage2-receiver.log"
BSTAGE3_STAGE3_SANITY_COMPANION_PARENT="$(dirname -- "$stage3_sanity")"
BSTAGE3_JOBS_RECEIPT="$(dirname -- "$manifest")/effective-build-jobs.env"
[ -f "$BSTAGE3_JOBS_RECEIPT" ] || { printf 'schema=simple-bootstrap-effective-build-jobs-v1\nstatus=ready\njobs=%s\n' "$stage3_threads" >"$BSTAGE3_JOBS_RECEIPT"; chmod 0400 "$BSTAGE3_JOBS_RECEIPT"; }
BSTAGE3_SEED_DISPLAY=$seed BSTAGE3_NATIVE_ALL_DISPLAY=$native_all BSTAGE3_BACKFILL_DISPLAY=$backfill
BSTAGE3_STAGE2_DISPLAY=$stage2 BSTAGE3_STAGE2_ADMITTED_DISPLAY=$admitted BSTAGE3_STAGE2_ADMISSION_DISPLAY=$stage2_admission
BSTAGE3_STAGE2_LOG_DISPLAY=$stage2_log BSTAGE3_STAGE3_LOG_DISPLAY=$stage3_log
BSTAGE3_STAGE2_TRANSCRIPT_DISPLAY=$stage2_transcript BSTAGE3_STAGE3_TRANSCRIPT_DISPLAY=$stage3_transcript
BSTAGE3_STAGE2_SANITY_COMPANION_PARENT_DISPLAY=$BSTAGE3_STAGE2_SANITY_COMPANION_PARENT
BSTAGE3_STAGE2_RECEIVER_DISPLAY=$stage2_receiver BSTAGE3_STAGE2_RECEIVER_LOG_DISPLAY=$BSTAGE3_STAGE2_RECEIVER_LOG
BSTAGE3_STAGE3_SANITY_DISPLAY=$stage3_sanity BSTAGE3_STAGE3_SANITY_COMPANION_PARENT_DISPLAY=$BSTAGE3_STAGE3_SANITY_COMPANION_PARENT
BSTAGE3_GIT_AFTER_DISPLAY=$git_after BSTAGE3_RUNTIME_ORIGIN_AFTER_DISPLAY=$runtime_origin_after
BSTAGE3_RUNTIME_ADMITTED_DISPLAY=$runtime_admitted BSTAGE3_TOOL_AUTHORITY_DISPLAY=$tool_after
BSTAGE3_SEED_STAMP_DISPLAY=$stamp BSTAGE3_SOURCE_AFTER_DISPLAY=$source_after BSTAGE3_STAGE3_DISPLAY=$candidate
BSTAGE3_BOOTSTRAP_SCRIPT_DISPLAY=$script BSTAGE3_HELPER_DISPLAY=$helper
BSTAGE3_STAGE2_CACHE_DIR_DISPLAY=$stage2_cache BSTAGE3_STAGE3_CACHE_DIR_DISPLAY=$stage3_cache
BSTAGE3_RUNTIME_PATH_DISPLAY=$runtime BSTAGE3_SOURCE_BEFORE_DISPLAY=$source_before
BSTAGE3_TOOL_AUTHORITY_BEFORE_DISPLAY=$tool_before BSTAGE3_JOBS_RECEIPT_DISPLAY=$BSTAGE3_JOBS_RECEIPT
BSTAGE3_LOCK=$lock BSTAGE3_LOCK_DISPLAY=$lock BSTAGE3_RUST_LOG=error
export BSTAGE3_ROOT BSTAGE3_MANIFEST BSTAGE3_PLATFORM BSTAGE3_BACKEND BSTAGE3_MODE \
  BSTAGE3_SEED BSTAGE3_SEED_STAMP BSTAGE3_NATIVE_ALL BSTAGE3_BACKFILL \
  BSTAGE3_RUNTIME_ORIGIN_BEFORE BSTAGE3_RUNTIME_ORIGIN_AFTER \
  BSTAGE3_RUNTIME_ADMITTED_SNAPSHOT BSTAGE3_TOOL_AUTHORITY \
  BSTAGE3_TOOL_AUTHORITY_BEFORE BSTAGE3_STAGE2 BSTAGE3_STAGE2_ADMITTED \
  BSTAGE3_STAGE2_ADMISSION BSTAGE3_STAGE3 BSTAGE3_SOURCE_BEFORE BSTAGE3_SOURCE_AFTER BSTAGE3_LOCK_DISPLAY \
  BSTAGE3_STAGE2_LOG BSTAGE3_STAGE3_LOG BSTAGE3_STAGE2_ARGS_SHA256 \
  BSTAGE3_STAGE3_ARGS_SHA256 BSTAGE3_STAGE2_THREADS BSTAGE3_STAGE3_THREADS \
  BSTAGE3_STAGE2_CACHE_DIR BSTAGE3_STAGE3_CACHE_DIR BSTAGE3_RUNTIME_PATH \
  BSTAGE3_STAGE2_COMMAND_OUTPUT BSTAGE3_STAGE3_COMMAND_OUTPUT BSTAGE3_BOOTSTRAP_SCRIPT \
  BSTAGE3_HELPER BSTAGE3_HELPER_SHA256_BEFORE BSTAGE3_HELPER_BUNDLE_FINGERPRINT_BEFORE \
  BSTAGE3_BOOTSTRAP_SCRIPT_SHA256_BEFORE BSTAGE3_SEED_INPUTS_FINGERPRINT \
  BSTAGE3_SEED_FEATURES BSTAGE3_GIT_BEFORE BSTAGE3_GIT_AFTER \
  BSTAGE3_STAGE2_TRANSCRIPT BSTAGE3_STAGE3_TRANSCRIPT BSTAGE3_STAGE2_SANITY \
  BSTAGE3_STAGE2_SANITY_DISPLAY BSTAGE3_STAGE2_SANITY_COMPANION_PARENT \
  BSTAGE3_STAGE2_RECEIVER BSTAGE3_STAGE2_RECEIVER_DISPLAY \
  BSTAGE3_STAGE2_RECEIVER_LOG BSTAGE3_STAGE2_RECEIVER_LOG_DISPLAY \
  BSTAGE3_STAGE3_SANITY BSTAGE3_LOCK BSTAGE3_RUST_LOG
bootstrap_resume_stage=manifest-verify
# Only publish the admission after the complete candidate and bundle pass.
BSTAGE3_MANIFEST="$archive/${manifest##*/}"
bootstrap_stage3_write_manifest || exit 1
bootstrap_stage3_verify_manifest "$BSTAGE3_MANIFEST" "$manifest" "$root" "$candidate" \
  "$candidate" "${BSTAGE3_MANIFEST}.authority-map.env" || exit 1
ln "${BSTAGE3_MANIFEST}.authority-map.env" "${manifest}.authority-map.env" || exit 1
if ! ln "$BSTAGE3_MANIFEST" "$manifest"; then
  # The lock is held and the preceding exclusive link succeeded.
  rm -f -- "${manifest}.authority-map.env"
  exit 1
fi
bootstrap_resume_verdict "ADMITTED: stage=complete exit=0 signal=none reason=manifest-verified"
