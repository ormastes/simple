#!/bin/sh
# ==============================================================================
# PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER
# Guarded by: scripts/check/fast-verify-bootstrap-scripts.shs
# ==============================================================================
# BUILD MODE (user policy 2026-11-04): default = file-based src -> obj, one
# process per file (parse -> HIR -> MIR -> obj), then link. Whole-program is
# opt-in per invocation only: SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1; two-pass shard
# route: SIMPLE_FILE_WORKERS=0. Never set these as script-global defaults.
# Stage 3 takes SIMPLE_FILE_WORKERS from the tracked config/bootstrap.sdn key
# stage3_file_workers (default 1 = per-file worker pool; explicit env
# SIMPLE_FILE_WORKERS=0 opts out per invocation).
# 2026-11-05: the admitted compiler's bootstrap_main.spl now applies the same
# default to EVERY route -- plain positional native-build, Stage 4 and the
# coordinator/Stage 3 routes (Windows batch included; it delegates here) --
# so no phase silently falls back to a phase-based whole-program build.
# See doc/07_guide/tooling/bootstrap_options.md "Default build mode".

# Keep helper subcommands on the canonical bootstrap entrypoint.  Dispatch
# before the strategy/session wrappers: progress-watch observes another process
# and must not acquire bootstrap ownership or create its own process group.
bootstrap_entry_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P) || exit 70
bootstrap_early_repo_root=$(CDPATH= cd -- "${bootstrap_entry_dir}/../.." && pwd -P) || exit 70
# Caller's Stage 3 SIMPLE_FRONTEND_CACHE (W24/W27), captured before the Stage 2
# cache setup (bootstrap_cache_enable_persistence) exports SIMPLE_FRONTEND_CACHE=1.
bootstrap_caller_frontend_cache=${SIMPLE_FRONTEND_CACHE-}

# Pinned-archive source (owner decision 2026-11-09): build committed content from
# a `git archive` snapshot, never the live shared working copy, so concurrent
# edits (conflict markers, rewritten stage inputs) cannot break a long lane.
# Opt out with SIMPLE_BOOTSTRAP_LIVE_TREE=1 (uncommitted edits ARE then built).
# SIMPLE_BOOTSTRAP_SOURCE_REV picks the commit (default HEAD).
bootstrap_readonly_probe=0
for bootstrap_probe_arg in "$@"; do
  case "${bootstrap_probe_arg}" in
    --help|-h|--path-check) bootstrap_readonly_probe=1 ;;
  esac
done
if [ "${SIMPLE_BOOTSTRAP_PINNED_ARCHIVE:-}" = "" ] && [ "${SIMPLE_BOOTSTRAP_LIVE_TREE:-0}" != 1 ] &&
   [ "${1:-}" != progress-watch ] && [ "${bootstrap_readonly_probe}" -eq 0 ] &&
   git -C "${bootstrap_early_repo_root}" rev-parse --git-dir >/dev/null 2>&1; then
  bootstrap_pinned_dir=$(sh "${bootstrap_entry_dir}/bootstrap-pin-archive.shs" \
    "${bootstrap_early_repo_root}" "${SIMPLE_BOOTSTRAP_SOURCE_REV:-HEAD}" \
    "${bootstrap_early_repo_root}/build/bootstrap/pinned-src") || {
    echo "bootstrap-pinned-archive-error: could not materialise source snapshot; set SIMPLE_BOOTSTRAP_LIVE_TREE=1 to build the live tree" >&2
    exit 70
  }
  SIMPLE_BOOTSTRAP_HOST_REPO_ROOT=${SIMPLE_BOOTSTRAP_HOST_REPO_ROOT:-${bootstrap_early_repo_root}}
  SIMPLE_BOOTSTRAP_PINNED_ARCHIVE=${bootstrap_pinned_dir}
  export SIMPLE_BOOTSTRAP_HOST_REPO_ROOT SIMPLE_BOOTSTRAP_PINNED_ARCHIVE
  # Opt-in retention for older pins (bootstrap-pin-prune.shs: keeps live,
  # admitted-for-resume, young, this run's and the newest pins; never fatal).
  if [ "${SIMPLE_BOOTSTRAP_PIN_PRUNE:-0}" = 1 ]; then
    sh "${bootstrap_entry_dir}/bootstrap-pin-prune.shs" \
      "${bootstrap_early_repo_root}/build/bootstrap/pinned-src" --keep "${bootstrap_pinned_dir}" --apply >&2 ||
      echo "bootstrap-pin-prune: retention pass did not complete (ignored)" >&2
  fi
  exec sh "${bootstrap_pinned_dir}/scripts/bootstrap/bootstrap-from-scratch.sh" "$@"
fi
. "${bootstrap_entry_dir}/lib/centralized-storage.shs"
case "${1:-}" in
  progress-watch)
    simple_bootstrap_storage_init "${bootstrap_early_repo_root}" || exit 70
    shift
    exec sh "${bootstrap_entry_dir}/bootstrap-progress-watch.shs" "$@"
    ;;
esac
# Host-config build-start memory reserve (mem_reserve_free_mib, #8931): env
# SIMPLE_BUILD_MEMORY_RESERVE_BYTES wins; a host without the key is unchanged.
# Stage 3 knobs are applied in resume-stage3-from-admitted.sh (after --jobs).
. "${bootstrap_entry_dir}/lib/host-bootstrap-settings.shs"
bootstrap_host_apply_memory_reserve "${bootstrap_early_repo_root}"
# Host-config frontend_cache (on|off) stands in for an unset caller
# SIMPLE_FRONTEND_CACHE (W27/W36); resolved here, after the pinned-archive exec,
# into the same captured caller value the Stage 3 launch and the Stage 2 matrix
# read. Invalid host value = hard error naming the key.
bootstrap_host_apply_frontend_cache_default "${bootstrap_early_repo_root}" || exit 64
# Host-config sanity_build_timeout_seconds stands in for an unset caller
# COMPILER_BUILD_TIMEOUT_SECONDS (Stage 2 sanity probes; a Windows
# stage2-module-path-naming-build exceeded the 180s default). Must precede the
# `:-180` default below. Invalid host value = hard error naming the key.
bootstrap_host_apply_sanity_build_timeout "${bootstrap_early_repo_root}" || exit 64

# -- argv-normalize begin
# Options with a REQUIRED value accept `--opt=value` and `--opt value`
# (GNU getopt_long convention). Rewrite the space form to the `=` form once,
# here, so every later scanner -- the strategy pre-scan below,
# bootstrap-strategy.sh, and the option loop -- sees a single spelling.
# Options with an OPTIONAL value (--progress[=PATH], --diagnostics[=MODE]) take
# it only after `=`; the next word is never consumed. A required value that is
# missing, or that looks like another option, is a hard error.
bootstrap_argc=$#
while [ "${bootstrap_argc}" -gt 0 ]; do
  bootstrap_arg=$1
  shift
  bootstrap_argc=$((bootstrap_argc - 1))
  case "${bootstrap_arg}" in
    --backend|--output|--bootstrap-receipt|--produce-stage3-receipt|--produce-managed-receipt|\
    --strategy|--resume-stage3-from-admitted|--resume-stage4-from-admitted|\
    --resume-managed-from-admitted|\
    --mode|--diagnostic-root|--diagnostic-child-compiler|--target|--arch|--jobs|--jobs-memory-policy|\
    --progress-interval|--invalidate-cache|--refresh-stage2-source-cache|\
    --compile-mode|--win-config|--simulate-host|--composition)
      bootstrap_value_missing=1
      if [ "${bootstrap_argc}" -gt 0 ]; then
        case "$1" in -*) ;; *) bootstrap_value_missing=0 ;; esac
      fi
      if [ "${bootstrap_value_missing}" -eq 1 ]; then
        echo "error: ${bootstrap_arg} requires a value: use ${bootstrap_arg}=<value> or ${bootstrap_arg} <value>" >&2
        echo "Run '$0 --help' for usage." >&2
        exit 2
      fi
      set -- "$@" "${bootstrap_arg}=$1"
      shift
      bootstrap_argc=$((bootstrap_argc - 1))
      ;;
    *)
      set -- "$@" "${bootstrap_arg}"
      ;;
  esac
done
# -- argv-normalize end

# --defer-stage2-compiler-tests is opt-in and valid only once, with
# --stop-after-stage2 and no Stage 3/4 or resume option: refuse anything else
# before storage setup, strategy dispatch, or builds.
bootstrap_defer_count=0
bootstrap_defer_stop2=0
bootstrap_defer_conflict=0
for bootstrap_defer_option in "$@"; do
  case "${bootstrap_defer_option}" in
    --defer-stage2-compiler-tests) bootstrap_defer_count=$((bootstrap_defer_count + 1)) ;;
    --stop-after-stage2) bootstrap_defer_stop2=1 ;;
    --stop-after-stage3|--resume-stage3-from-admitted=*|--resume-stage4-from-admitted=*|\
    --resume-managed-from-admitted=*) bootstrap_defer_conflict=1 ;;
  esac
done
if [ "${bootstrap_defer_count}" -ne 0 ] &&
   { [ "${bootstrap_defer_count}" -ne 1 ] || [ "${bootstrap_defer_stop2}" -ne 1 ] ||
     [ "${bootstrap_defer_conflict}" -ne 0 ]; }; then
  echo "bootstrap-policy-error: defer-stage2-compiler-tests-requires-stop-after-stage2 (give it once, with --stop-after-stage2 and no Stage 3/4 or resume option)" >&2
  exit 64
fi

# Validate typed receipt reasons before storage setup, strategy dispatch, or builds.
. "${bootstrap_early_repo_root}/scripts/check/lib/bootstrap-planner-admission-bound.shs"
for bootstrap_receipt_option in "$@"; do
  case "${bootstrap_receipt_option}" in
    --produce-stage3-receipt=*) bootstrap_receipt_target=//bootstrap:stage3 ;;
    --produce-managed-receipt=*) bootstrap_receipt_target=//bootstrap:stage4 ;;
    *) continue ;;
  esac
  bootstrap_planner_v2_reason_allowed "${bootstrap_receipt_target}" "${bootstrap_receipt_option#*=}" || {
    echo "bootstrap-policy-error: typed-reason-not-allowed-for-target: ${bootstrap_receipt_option}" >&2
    exit 64
  }
done
simple_bootstrap_storage_init "${bootstrap_early_repo_root}" || exit 70

. "${bootstrap_entry_dir}/bootstrap-seed-stop-policy.shs"
bootstrap_seed_stop_policy_validate "$@" || exit 64

. "${bootstrap_entry_dir}/bootstrap-cache-policy.shs"
bootstrap_compile_failure_policy "$@"

detected_p3_bin=""
detected_runtime_dir=""
bootstrap_early_plat=""
bootstrap_early_exe=""

bootstrap_early_host_probe_vars() {
  behp_wcfg=${1:-${SIMPLE_WIN_CONFIG:-mingw}}
  if behp_os_raw=$(uname -s 2>/dev/null); then :; else behp_os_raw="unknown"; fi
  if behp_cpu_raw=$(uname -m 2>/dev/null); then :; else behp_cpu_raw="unknown"; fi
  case "${behp_os_raw}" in
    Linux|linux) behp_os="linux" ;;
    Darwin|darwin|macos) behp_os="macos" ;;
    FreeBSD|freebsd) behp_os="freebsd" ;;
    MINGW*|MSYS*|CYGWIN*|Windows*|windows*) behp_os="windows" ;;
    SimpleOS|simpleos*) behp_os="simpleos" ;;
    *) behp_os="unknown" ;;
  esac
  case "${behp_cpu_raw}" in
    x86_64|amd64|AMD64) behp_cpu="x86_64" ;;
    aarch64|arm64|ARM64) behp_cpu="aarch64" ;;
    riscv64*) behp_cpu="riscv64" ;;
    *) behp_cpu="${behp_cpu_raw}" ;;
  esac
  bootstrap_early_exe=""
  case "${behp_os}" in
    linux) bootstrap_early_plat="${behp_cpu}-unknown-linux-gnu" ;;
    macos) bootstrap_early_plat="${behp_cpu}-apple-darwin" ;;
    freebsd) bootstrap_early_plat="${behp_cpu}-unknown-freebsd" ;;
    windows)
      bootstrap_early_exe=".exe"
      case "${behp_wcfg}" in
        msvc) bootstrap_early_plat="${behp_cpu}-pc-windows-msvc" ;;
        *) bootstrap_early_plat="${behp_cpu}-pc-windows-gnu" ;;
      esac
      ;;
    simpleos) bootstrap_early_plat="${behp_cpu}-unknown-simpleos" ;;
    *) bootstrap_early_plat="${behp_cpu}-unknown-${behp_os}" ;;
  esac
}

bootstrap_check_single_phase3_candidate() {
  bcsp_cand=$1
  [ -n "${bcsp_cand}" ] || return 1
  [ -f "${bcsp_cand}" ] && [ -x "${bcsp_cand}" ] || return 1
  case "${bcsp_cand}" in
    *compiler_rust*|*simple_seed*) return 1 ;;
  esac
  if bcsp_cand_dir=$(CDPATH= cd -- "$(dirname -- "${bcsp_cand}")" 2>/dev/null && pwd -P); then
    bcsp_cand_phys="${bcsp_cand_dir}/$(basename -- "${bcsp_cand}")"
    case "${bcsp_cand_phys}" in
      *compiler_rust*|*simple_seed*) return 1 ;;
    esac
  fi
  if bcsp_ver_out=$("${bcsp_cand}" --version 2>&1); then :; else return 1; fi
  [ -n "${bcsp_ver_out}" ] || return 1
  case "${bcsp_ver_out}" in
    *"bootstrap seed only"*|*"Rust seed"*) return 1 ;;
  esac
  if bcsp_help_out=$("${bcsp_cand}" native-build --help 2>&1); then :; else return 1; fi
  case "${bcsp_help_out}" in
    *--runtime-bundle*) ;;
    *) return 1 ;;
  esac
  detected_p3_bin="${bcsp_cand}"
  return 0
}

bootstrap_probe_phase3_binary() {
  bp3_repo=$1
  bp3_out=$2
  bp3_plat=$3
  bp3_exe=$4
  detected_p3_bin=""
  bp3_host_repo="${SIMPLE_BOOTSTRAP_HOST_REPO_ROOT:-${bp3_repo}}"

  for bp3_cand in \
    "${SIMPLE_PHASE3_COMPILER:-}" \
    "${bp3_out}/stage3/${bp3_plat}/simple${bp3_exe}" \
    "${bp3_out}/full/${bp3_plat}/simple${bp3_exe}"; do
    if bootstrap_check_single_phase3_candidate "${bp3_cand}"; then
      return 0
    fi
  done

  for bp3_glob_cand in \
    "${bp3_out}"/stage3/*/simple${bp3_exe} \
    "${bp3_out}"/full/*/simple${bp3_exe}; do
    if bootstrap_check_single_phase3_candidate "${bp3_glob_cand}"; then
      return 0
    fi
  done

  if [ "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR+x}" = x ]; then
    if [ -n "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR}" ]; then
      for bp3_rc_cand in \
        "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR}/simple${bp3_exe}" \
        "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR}/${bp3_plat}/simple${bp3_exe}" \
        "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR}/${bp3_plat}-macho/simple${bp3_exe}" \
        "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR}/${bp3_plat}-elf/simple${bp3_exe}" \
        "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR}"/*/simple${bp3_exe}; do
        if bootstrap_check_single_phase3_candidate "${bp3_rc_cand}"; then
          return 0
        fi
      done
    fi
    return 1
  fi

  for bp3_rel_cand in \
    "${bp3_repo}/bin/release/${bp3_plat}/simple${bp3_exe}" \
    "${bp3_repo}/bin/release/${bp3_plat}-macho/simple${bp3_exe}" \
    "${bp3_repo}/bin/release/${bp3_plat}-elf/simple${bp3_exe}" \
    "${bp3_repo}"/bin/release/*/simple${bp3_exe} \
    "${bp3_repo}/bin/simple${bp3_exe}" \
    "${bp3_host_repo}/bin/release/${bp3_plat}/simple${bp3_exe}" \
    "${bp3_host_repo}/bin/release/${bp3_plat}-macho/simple${bp3_exe}" \
    "${bp3_host_repo}/bin/release/${bp3_plat}-elf/simple${bp3_exe}" \
    "${bp3_host_repo}"/bin/release/*/simple${bp3_exe} \
    "${bp3_host_repo}/bin/simple${bp3_exe}"; do
    if bootstrap_check_single_phase3_candidate "${bp3_rel_cand}"; then
      return 0
    fi
  done
  return 1
}

bootstrap_check_single_runtime_dir() {
  bcsrt_cand=$1
  bcsrt_phase=$2
  [ -n "${bcsrt_cand}" ] && [ -d "${bcsrt_cand}" ] || return 1
  bcsrt_has_rt=0
  if [ -f "${bcsrt_cand}/libsimple_runtime.a" ] ||
     [ -f "${bcsrt_cand}/simple_runtime.lib" ] ||
     [ -f "${bcsrt_cand}/deps/libsimple_runtime.a" ] ||
     [ -f "${bcsrt_cand}/deps/simple_runtime.lib" ]; then
    bcsrt_has_rt=1
  fi
  bcsrt_has_bf=0
  if [ -f "${bcsrt_cand}/libsimple_compiler_backfill.a" ] ||
     [ -f "${bcsrt_cand}/simple_compiler_backfill.lib" ] ||
     [ -f "${bcsrt_cand}/deps/libsimple_compiler_backfill.a" ] ||
     [ -f "${bcsrt_cand}/deps/simple_compiler_backfill.lib" ]; then
    bcsrt_has_bf=1
  fi
  if [ "${bcsrt_phase}" = "p3" ]; then
    if [ "${bcsrt_has_rt}" -eq 1 ] || [ "${bcsrt_has_bf}" -eq 1 ]; then
      detected_runtime_dir="${bcsrt_cand}"
      return 0
    fi
  else
    if [ "${bcsrt_has_rt}" -eq 1 ] && [ "${bcsrt_has_bf}" -eq 1 ]; then
      detected_runtime_dir="${bcsrt_cand}"
      return 0
    fi
  fi
  return 1
}

bootstrap_locate_phase3_runtime_dir() {
  brt_repo=$1
  brt_out=$2
  brt_bin=$3
  brt_phase=${4:-all}
  detected_runtime_dir=""
  brt_bin_dir=$(dirname -- "${brt_bin}")
  brt_host_repo="${SIMPLE_BOOTSTRAP_HOST_REPO_ROOT:-${brt_repo}}"

  for brt_cand in \
    "${SIMPLE_RUNTIME_PATH:-}" \
    "${brt_bin_dir}/runtime" \
    "${brt_bin_dir}" \
    "${brt_out}/seed/runtime"; do
    if bootstrap_check_single_runtime_dir "${brt_cand}" "${brt_phase}"; then
      return 0
    fi
  done

  if [ "${SIMPLE_DEFAULT_RELEASE_CANDIDATE_DIR+x}" != x ]; then
    for brt_repo_cand in \
      "${brt_repo}/build/bootstrap/seed/runtime" \
      "${brt_repo}/src/compiler_rust/target/bootstrap" \
      "${brt_repo}/src/compiler_rust/target/bootstrap/deps" \
      "${brt_host_repo}/build/bootstrap/seed/runtime" \
      "${brt_host_repo}/src/compiler_rust/target/bootstrap" \
      "${brt_host_repo}/src/compiler_rust/target/bootstrap/deps"; do
      if bootstrap_check_single_runtime_dir "${brt_repo_cand}" "${brt_phase}"; then
        return 0
      fi
    done
  fi

  if [ "${brt_phase}" = "p3" ] && [ -z "${SIMPLE_RUNTIME_PATH:-}" ]; then
    if [ -d "${brt_repo}/src/runtime" ]; then
      detected_runtime_dir="${brt_repo}/src/runtime"
      return 0
    fi
    if [ -d "${brt_host_repo}/src/runtime" ]; then
      detected_runtime_dir="${brt_host_repo}/src/runtime"
      return 0
    fi
  fi
  return 1
}

# The coordinated strategy supervisor is the default entry for an ordinary
# multi-stage bootstrap. Single-stage recovery, receipt validation, help, and
# diagnostic sweeps keep their direct fail-closed paths. The supervisor sets
# SIMPLE_BOOTSTRAP_STRATEGY_SUPERVISED before launching this stage engine.
if [ "${SIMPLE_BOOTSTRAP_STRATEGY_SUPERVISED:-0}" != 1 ]; then
  bootstrap_strategy_entry=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P) || exit 70
  bootstrap_strategy_repo=$(CDPATH= cd -- "${bootstrap_strategy_entry}/../.." && pwd -P) || exit 70
  bootstrap_strategy_arg=${SIMPLE_BOOTSTRAP_STRATEGY:-normal}
  bootstrap_strategy_output=${SIMPLE_BOOTSTRAP_BUILD_ROOT}
  bootstrap_strategy_win_cfg=${SIMPLE_WIN_CONFIG:-mingw}
  bootstrap_strategy_phase=all
  bootstrap_strategy_bypass=0
  bootstrap_strategy_wants_seed=0
  for bootstrap_strategy_option in "$@"; do
    case "${bootstrap_strategy_option}" in
      --strategy=*) bootstrap_strategy_arg=${bootstrap_strategy_option#*=} ;;
      --output=*) bootstrap_strategy_output=${bootstrap_strategy_option#*=} ;;
      --win-config=*) bootstrap_strategy_win_cfg=${bootstrap_strategy_option#*=} ;;
      --msvc) bootstrap_strategy_win_cfg=msvc ;;
      --mingw) bootstrap_strategy_win_cfg=mingw ;;
      --from-seed|--cold-bootstrap|--full-bootstrap) bootstrap_strategy_wants_seed=1 ;;
      --stop-after-stage3)
        bootstrap_strategy_phase=p3
        bootstrap_strategy_bypass=1
        ;;
      --help|--path-check|--skip-seed|--validate-bootstrap-receipt|--stop-after-seed|--stop-after-stage2|\
      --produce-stage3-receipt=*|\
      --resume-stage3-from-admitted=*|--resume-stage4-from-admitted=*|\
      --resume-managed-from-admitted=*|--diagnostic-sweep)
        bootstrap_strategy_bypass=1
        ;;
      --target=simpleos-*|--target=freebsd-*|--arch=*) bootstrap_strategy_bypass=1 ;;
    esac
  done
  if [ "${bootstrap_strategy_wants_seed}" -eq 0 ] && [ "${bootstrap_strategy_bypass}" -eq 0 ]; then
    bootstrap_early_host_probe_vars "${bootstrap_strategy_win_cfg}"
    if bootstrap_probe_phase3_binary "${bootstrap_strategy_repo}" "${bootstrap_strategy_output}" "${bootstrap_early_plat}" "${bootstrap_early_exe}" &&
       bootstrap_locate_phase3_runtime_dir "${bootstrap_strategy_repo}" "${bootstrap_strategy_output}" "${detected_p3_bin}" "${bootstrap_strategy_phase}"; then
      bootstrap_strategy_bypass=1
    fi
  fi
  if [ "${bootstrap_strategy_bypass}" -eq 0 ] &&
     [ -x "${bootstrap_strategy_entry}/bootstrap-strategy.shs" ]; then
    exec "${bootstrap_strategy_entry}/bootstrap-strategy.shs" \
      --strategy="${bootstrap_strategy_arg}" \
      --output="${bootstrap_strategy_output}" -- "$@"
  fi
fi

# Keep bootstrap and every non-detached descendant in one dedicated kernel
# process group. Lock recovery remains fail-closed while any group member lives.
bootstrap_session_helper=\
"${bootstrap_entry_dir}/../check/lib/portable-session-exec.pl"
if [ "${SIMPLE_BOOTSTRAP_SESSION_READY:-0}" = 1 ]; then
  bootstrap_session_identity=$(perl "${bootstrap_session_helper}" \
    --identity-parent) || {
    echo "error: bootstrap could not verify its native session identity" >&2
    exit 70
  }
  bootstrap_session_pid=$(printf '%s\n' "${bootstrap_session_identity}" |
    sed -n 's/^pid=//p')
  bootstrap_session_pgid=$(printf '%s\n' "${bootstrap_session_identity}" |
    sed -n 's/^pgid=//p')
  case "${bootstrap_session_pid}" in
    ''|*[!0-9]*) bootstrap_session_pid=invalid ;;
  esac
  case "${bootstrap_session_pgid}" in
    ''|*[!0-9]*) bootstrap_session_pgid=invalid ;;
  esac
  [ "${bootstrap_session_pid}" = "${bootstrap_session_pgid}" ] || {
    echo "error: bootstrap session guard was bypassed without PID=PGID" >&2
    exit 70
  }
else
  SIMPLE_BOOTSTRAP_SESSION_READY=1
  export SIMPLE_BOOTSTRAP_SESSION_READY
  exec perl "${bootstrap_session_helper}" \
    /bin/sh "$0" "$@"
fi
set -eu

# This bounded resume consumes an existing admitted Stage 2 receipt and enters
# the same manager handoff as a fresh Stage 2. It never enters legacy Stage 3.
case "${1:-}" in
  --resume-managed-from-admitted=*)
    managed_resume_output=${1#*=}
    shift
    [ "$#" -eq 1 ] || { echo 'error: managed resume requires one --bootstrap-receipt planner authority' >&2; exit 2; }
    case "$1" in --bootstrap-receipt=*) managed_resume_planner=${1#*=} ;; *) exit 2 ;; esac
    . "${bootstrap_early_repo_root}/scripts/bootstrap/bootstrap-materialized-startup.shs"
    bootstrap_materialized_resume_startup "${bootstrap_early_repo_root}" "${managed_resume_output}" || exit 1
    exec sh "${bootstrap_entry_dir}/run-managed-from-admitted.shs" \
      "--output=${managed_resume_output}" "--planner-receipt=${managed_resume_planner}"
    ;;
esac
. "${bootstrap_entry_dir}/lib/host-shared-cache.shs"
simple_host_cache_configure
# Full bootstrap can transiently deschedule a valid host-wide /proc walk while
# the native producer is CPU-bound. Keep that observation bounded, but give the
# owner enough headroom to distinguish scheduler delay from failed measurement.
# This does not change the 100 ms target cadence or the enforced RSS ceiling.
SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS="${SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS:-60000}"
export SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS
. "${bootstrap_early_repo_root}/scripts/check/lib/bootstrap-planner-admission-bound.shs"
kernel_policy_manifest="${bootstrap_early_repo_root}/doc/04_architecture/compiler/plugin_arch/kernel_closure.sdn"
kernel_policy_value() {
  kernel_policy_key=$1
  awk -v key="${kernel_policy_key}" '
    $1 == key ":" { count++; value=$2 }
    END { if (count != 1 || value == "") exit 1; print value }
  ' "${kernel_policy_manifest}"
}
[ -f "${kernel_policy_manifest}" ] || {
  echo "error: canonical kernel policy authority is missing" >&2
  exit 1
}
canonical_k1_policy=$(kernel_policy_value k1_policy) || exit 1
alternate_k1_policy=$(kernel_policy_value k1_policy_alternates) || exit 1
# An explicit SIMPLE_KERNEL_K1_POLICY may select the manifest-pinned
# alternate composition (LLVM-only kernel, no Cranelift link); unset means
# canonical. Any value outside the manifest is drift and fails below.
case "${SIMPLE_KERNEL_K1_POLICY:-}" in
  "${alternate_k1_policy}") selected_k1_policy=${alternate_k1_policy} ;;
  *) selected_k1_policy=${canonical_k1_policy} ;;
esac
selected_abi_policy=$(kernel_policy_value simple_abi_policy) || exit 1
selected_manifest_policy=$(kernel_policy_value plugin_manifest_policy) || exit 1
selected_coverage_policy=$(kernel_policy_value coverage_cutover_policy) || exit 1
selected_coverage_implementation=$(kernel_policy_value coverage_implementation) || exit 1
selected_performance_mode=$(kernel_policy_value performance_threshold_mode) || exit 1
selected_performance_status=$(kernel_policy_value performance_threshold_status) || exit 1
selected_performance_baseline_scope=$(kernel_policy_value performance_baseline_scope) || exit 1
selected_performance_steady_percent=$(kernel_policy_value performance_steady_rss_percent) || exit 1
selected_performance_growth_percent=$(kernel_policy_value performance_growth_percent) || exit 1
selected_performance_warm_requests=$(kernel_policy_value performance_warm_request_count) || exit 1
[ "${canonical_k1_policy}" = llvm-cranelift ] &&
  [ "${alternate_k1_policy}" = llvm ] &&
  [ "${selected_abi_policy}" = v1 ] &&
  [ "${selected_manifest_policy}" = simple-sdn ] &&
  [ "${selected_coverage_policy}" = atomic-apk-only ] &&
  [ "${selected_coverage_implementation}" = apk-only ] &&
  [ "${selected_performance_mode}" = baseline-relative-10-percent ] &&
  [ "${selected_performance_status}" = selected ] &&
  [ "${selected_performance_baseline_scope}" = admitted-per-architecture-receipt ] &&
  [ "${selected_performance_steady_percent}" = 110 ] &&
  [ "${selected_performance_growth_percent}" = 10 ] &&
  [ "${selected_performance_warm_requests}" = 20 ] || {
    echo "error: canonical kernel policy authority drifted" >&2
    exit 1
  }
for kernel_policy_binding in \
    "SIMPLE_KERNEL_K1_POLICY:${selected_k1_policy}" \
    "SIMPLE_ABI_POLICY:${selected_abi_policy}" \
    "SIMPLE_PLUGIN_MANIFEST_POLICY:${selected_manifest_policy}" \
    "SIMPLE_COVERAGE_CUTOVER_STATE:${selected_coverage_policy}"; do
  kernel_policy_name=${kernel_policy_binding%%:*}
  kernel_policy_expected=${kernel_policy_binding#*:}
  eval "kernel_policy_actual=\${${kernel_policy_name}:-}"
  if [ -n "${kernel_policy_actual}" ] &&
     [ "${kernel_policy_actual}" != "${kernel_policy_expected}" ]; then
    echo "error: ${kernel_policy_name}='${kernel_policy_actual}' drifts from canonical '${kernel_policy_expected}'" >&2
    exit 1
  fi
  eval "${kernel_policy_name}=\${kernel_policy_expected}"
  export "${kernel_policy_name}"
done

# Bootstrap wrapper for Linux, macOS, Windows/MSYS2, and FreeBSD.
#
# Output layout uses <arch>-<vendor>-<os>-<abi> target triple:
#   <SIMPLE_WORKTREE_STORAGE_ROOT>/build/bootstrap/stage{1,2,3}/<triple>/simple
#
# Triple examples:
#   Linux:   x86_64-unknown-linux-gnu
#   FreeBSD: x86_64-unknown-freebsd-elf

usage() {
  cat <<'EOF'
Usage: scripts/bootstrap/bootstrap-from-scratch.sh [options]

Bootstrap wrapper.

Linux / macOS / Windows (Git Bash or MSYS2) / FreeBSD:
  Runs the verified staged bootstrap pipeline using the active runtime binary.

SimpleOS / --target=simpleos-x86_64:
  Runs the host-driven SimpleOS bootstrap target lane and stages guest artifacts
  for the underlying x86_64-simpleos lane.

Output: <output>/stage{1,2,3}/<arch>-<vendor>-<os>-<abi>/simple

Subcommands:
  progress-watch --pid=N --progress-log=PATH [options]
                     Standalone bootstrap progress/liveness watcher

Options:
  An option shown as --opt=<value> also accepts --opt <value>. An optional
  value, shown as --opt[=<value>], must be attached with '='. An unknown or
  malformed argument is an error (exit 2).
  --backend=<name>   Backend for stage2/stage3/stage4 (selected default: llvm;
                     explicit cranelift remains supported).
  --output=<dir>     Explicit legacy-compatible output override. The default is
                     <SIMPLE_WORKTREE_STORAGE_ROOT>/build/bootstrap.
  --bootstrap-receipt=<path>
                     Canonical non-None typed-reason receipt emitted by
                     `simple build bootstrap`; required before any stage starts
  --validate-bootstrap-receipt
                     Validate authorization and exit without starting a stage
  --produce-stage3-receipt=<typed-reason>
                     Requires --stop-after-stage2 and either --full-bootstrap
                     or an admitted SIMPLE_BUILD_COMPILER parent. After the
                     Stage 2 admission is published, run the canonical producer
                     (scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs)
                     against the just-admitted parent and write
                     <output>/stage3-planner-admission.receipt, then print the
                     exact `--resume-stage3-from-admitted` command. The reason is
                     yours to type; it is validated by the producer's allow-list
                     and never defaulted. Fail-closed: a producer failure fails
                     the run and no receipt is written.
  --produce-managed-receipt=<typed-reason>
                     After admitting the new Stage 2, publish a Stage 4 planner
                     receipt bound to that exact parent for managed completion.
  --stop-after-stage3
                     Stop after producing and independently verifying the
                     provenance-bound Stage 3 compiler. Requires a planner
                     receipt targeting //bootstrap:stage3 and never starts
                     Stage 4, deployment, release, or diagnostic lanes.
  --full-bootstrap   Rebuild the Rust seed/runtime when missing or stale, then
                     rebuild the pure-Simple stages. Without this flag bootstrap
                     never runs cargo and reuses the existing Rust seed.
                     Every successful Stage 2 additionally EXERCISES the admitted
                     compiler with the phase verification matrix: it builds a
                     phase-bound full CLI and standalone test runner from that
                     compiler and runs the compiler-bootstrap, interpreter and
                     loader suites through them. A failing suite, an incomplete
                     verification summary, or a missing admitted artifact stops
                     the bootstrap.
  --fail-fast        Explicitly stop independent work after the first failure.
  --keep-going       Collect all independent failures (host and CI default). Last policy
                     flag wins over SIMPLE_COMPILE_FAIL_FAST=1. Admission and
                     prerequisite failures still block dependent stages.
  --strategy=<name>  Bootstrap scheduling strategy: adhoc, normal, or full
                     (default: normal; env: SIMPLE_BOOTSTRAP_STRATEGY).
                     normal reuses incremental caches and schedules isolated
                     phase verification; full inventories every eligible build
                     and test to a terminal summary even after task crashes.
  --stop-after-seed
                     With --full-bootstrap, prepare and validate the canonical
                     Rust seed/runtime generation, then stop before any pure-
                     Simple build. Writes phase1-seed.env; no test qualification,
                     Stage 2 admission, dynload success or deployment is implied.
  --stop-after-stage2
                     With --full-bootstrap, build and admit the measured
                     Stage-2 trust root, run the Stage 2 compiler tests
                     described under --full-bootstrap, then stop before
                     Stage 3. This is the sole receipt-free bootstrap lane.
  --defer-stage2-compiler-tests
                     Only with --stop-after-stage2 (refused otherwise, exit
                     64). Build, sanity-admit and receipt Stage 2 as usual
                     (including --produce-*-receipt), but do NOT run the
                     Stage 2 compiler-test matrix: write the candidate-bound
                     marker <output>/stage2-compiler-tests/<platform>/deferred.env,
                     print `VERDICT — DEFERRED: ...` and exit 0. The matrix is
                     NOT passed: every Stage 3/4 resume refuses this output
                     until scripts/bootstrap/admit-built-stage2-compiler-tests.shs
                     has run the full matrix there and published its PASS.
  --resume-stage3-from-admitted=<output>
                     Resume only Stage 3 from OUTPUT's frozen admitted Stage 2
                     using a new recovery transcript/evidence lane. --jobs=N
                     for N > 1 requests direct Stage 3 parallelism (N <= 64
                     and online CPUs); unset defaults to one unless the legacy
                     SIMPLE_NATIVE_BUILD_THREADS override selects coordinator.
  --resume-stage4-from-admitted=<output>
                     Continue at Stage 4 from OUTPUT's provenance-admitted
                     Stage 3 without rebuilding or mutating Stage 2/3.
  --resume-managed-from-admitted=<output>
                     Replay OUTPUT's exact admitted Stage 2 receipt and source,
                     then resume manager-owned Phase 3 and Phase 4 without
                     rebuilding Stage 2 or entering legacy Stage 3/4. Requires
                     --bootstrap-receipt=<typed Stage 4 planner receipt>.
  --pure-simple      Compatibility alias for the default no-Rust rebuild mode.
  --from-seed        Force cold Phase 1 Cargo seed + Phase 2 + Phase 3 + Phase 4.
  --cold-bootstrap   Compatibility alias for --from-seed.
  --skip-seed        Require an existing Phase 3+ pure-Simple host compiler and
                     skip Phase 1/2 (exits 2 if none found).
  --path-check       Run alive path check without compiling and exit 0.
  --compile-mode=<mode>     Phase 3 compile mode for shared builder (file|shard, default: file; shard needs SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1)
  --win-config=<cfg>        Windows toolchain config for shared builder (mingw|msvc, default: mingw)
  --simulate-host=<spec>    Simulated <platform>-<cpu> host for --path-check
  --mode=<name>      Pure-Simple build mode: dynload or one-binary
                     (default: dynload; env: SIMPLE_BOOTSTRAP_MODE)
                     SIMPLE_NO_STUB_FALLBACK=1 also makes staged failures fatal
  --composition=<name>
                     Composition overlay: auto, default, or core-host-slim
                     (default: auto)
  --full-cli         Relink the full CLI after the staged pure-Simple build
                     (supported on native Linux and macOS hosts).
                     Implied by --deploy and one-binary mode.
                     Stage 4c (crypto/compress dynSMF bundles, after the full
                     CLI relink) is opt-in: env SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF=1.
                     Default 0 skips it with one log line; opted in, a missing
                     src/lib/common/{crypto,compress}/dynsmf_entry.spl exits 1.
  --clean-rebuild    Explicitly clear caches for the build phases requested
  --invalidate-cache=<phase>
                     Explicitly invalidate only PHASE's selected entry cache
                     (stage2, stage3, stage4, stage4b-ui-backend, stage5N).
  --fresh-cache      Compatibility alias for --clean-rebuild
  --refresh-stage2-source-cache=<dir>
                     Explicit source-only refresh from retained predecessor
                     source/runtime/tool snapshots; verified Rust producer only.
                     Retain objects for real dependency-key validation.
  --incremental-unlimited
                     Reuse incremental caches, including one-binary Stage 4,
                     and use every detected host CPU; retain Stage 4
                     structural streaming ownership
  --diagnostic-sweep Continue checking independent .spl files after failures,
                     group all diagnostics, and never build or deploy artifacts
  --diagnostics[=MODE]
                     Opt-in compiler observability: debug or test (default:
                     off; bare --diagnostics selects debug; env:
                     SIMPLE_BOOTSTRAP_DIAGNOSTICS_MODE). Both modes imply
                     --progress. Debug also keeps LLVM IR and memory snapshots.
  --diagnostic-root=<path>
                     File or directory selected by --diagnostic-sweep
                     (default: src/compiler, src/lib, and src/app; repeatable)
  --diagnostic-child-compiler=<path>
                     Admitted pure-Simple worker used by diagnostic check
                     processes (default: bin/simple; env:
                     SIMPLE_BOOTSTRAP_DIAGNOSTIC_CHILD_COMPILER)
  --clean-release    Final release proof: deploy and test an explicitly clean
                     build, clearing only its selected phase entry caches
  --deploy           Copy the resulting/compiler artifact into bin/simple when supported
  --release          Deploy, then run the release-blocking whole test suite
  --target=<triple>  Target platform (freebsd-x86_64 or simpleos-<arch>)
  --arch=<triple>    SimpleOS multi-arch dispatch alias (x86_64, i686/x86_32,
                     aarch64/arm64, armv7/arm32, riscv64, riscv32)
  --verbose          Accepted for compatibility
  --jobs=<n|full|half|min|auto>
                     Native build workers (default: all detected available CPUs)
  --jobs-memory-policy=<auto|explicit-count>
                     auto budgets workers by available RAM (default).
                     explicit-count requires --jobs and preserves CPU/ceiling bounds;
                     skips the RAM scheduling clamp, independent of RSS limits.
  --no-mcp           Skip MCP server builds (Stage 5)
  --no-deploy-mcp    Build/test the MCP-family servers (simple-mcp, simple-lsp-mcp,
                     spipe-mcp) but never auto-deploy them locally; see
                     scripts/bootstrap/bootstrap-mcp-build-deploy.shs. Auto-deploy
                     is ON by default on a developer host (it only recovers a
                     missing/broken server, never touches a healthy one) and
                     already defaults OFF under CI/GITHUB_ACTIONS.
  --force-deploy-mcp Override the CI auto-deploy-off default.
  --keep-artifacts   Accepted for compatibility; artifacts are kept
  --no-verify        Accepted for compatibility; hash verification still runs
  --progress[=<path>]
                     Append milestone/liveness samples to PATH (default:
                     <output>/bootstrap-progress.log; env: SIMPLE_BOOTSTRAP_PROGRESS_LOG)
  --progress-interval=<seconds>
                     Liveness sample interval (default: 30; env:
                     SIMPLE_BOOTSTRAP_PROGRESS_INTERVAL)
  --help             Show this help
EOF
}

# -- argv-parse begin
backend=""
output_dir="${SIMPLE_BOOTSTRAP_BUILD_ROOT}"
deploy=0
build_mcp=1
no_deploy_mcp=0
force_deploy_mcp=0
target=""
arch_arg=""
verbose=0
jobs=""
jobs_memory_policy=auto
pure_simple=0
full_bootstrap=0
force_from_seed=0
require_existing_phase3=0
path_check=0
compile_mode="${SIMPLE_P3_COMPILE_MODE:-file}"
win_config="${SIMPLE_WIN_CONFIG:-mingw}"
simulate_host="${STAGE3_SIMULATE_HOST:-}"
stop_after_seed=0
resume_stage3_output=""
resume_stage4_output=""
full_cli=0
fresh_cache=0
invalidate_cache_scope=""
refresh_stage2_source_cache=""
release_tests=0
diagnostic_sweep=0
stop_after_stage2=0
defer_stage2_compiler_tests=0
diagnostic_roots=""
diagnostic_child_compiler="${SIMPLE_BOOTSTRAP_DIAGNOSTIC_CHILD_COMPILER:-bin/simple}"
diagnostics_mode="${SIMPLE_BOOTSTRAP_DIAGNOSTICS_MODE:-off}"
# Progress heartbeat is ON by default. A stage can run 15+ minutes writing
# nothing -- stage2-native-build.log was 337 bytes for an entire stage -- so a
# silent run is indistinguishable from a hung one. Three sessions killed healthy
# builds on that ambiguity (one had already finished 62/62). The watcher is a
# separate process that wakes every progress_interval seconds; it does not touch
# the build's own I/O path, so enabling it costs one sleeping process and one
# short line per interval. Set SIMPLE_BOOTSTRAP_PROGRESS_LOG= (empty) to opt out.
progress_log="${SIMPLE_BOOTSTRAP_PROGRESS_LOG-default}"
progress_interval="${SIMPLE_BOOTSTRAP_PROGRESS_INTERVAL:-30}"
execution_profile="${SIMPLE_BOOTSTRAP_EXECUTION_PROFILE:-incremental}"
bootstrap_strategy="${SIMPLE_BOOTSTRAP_STRATEGY:-normal}"
bootstrap_mode="${SIMPLE_BOOTSTRAP_MODE:-dynload}"
bootstrap_mode_explicit=0
bootstrap_composition="${SIMPLE_BOOTSTRAP_COMPOSITION:-auto}"
bootstrap_composition_explicit=0
if [ -n "${SIMPLE_BOOTSTRAP_MODE:-}" ]; then
  bootstrap_mode_explicit=1
fi
# Post-mono MIR-to-object batching requests for the Stage 3 and Stage 4
# native-builds (doc/05_design/compiler/perf/per_module_stream_to_object_v1.md):
# Whole-program HIR/type-check and mono still precede this work. The compiler
# currently refuses staging for SIMPLE_BOOTSTRAP=1 without STAGE4, including
# llvm-lib, so Stage 3's request does not enable batching. Eligible Stage 4
# lowers/verifies/borrow-checks/emits MIR batches and evicts their references;
# this is not evidence of reclaimed memory or ready-unit source-to-object work.
# Go-to-end retains valid objects and fails a stage with required failures.
#   SIMPLE_BOOTSTRAP_STREAM_OBJECTS=0   whole-program MIR (no staged batches)
#   SIMPLE_BOOTSTRAP_STREAM_BATCH=<n>   modules per batch (default 32)
#   SIMPLE_BOOTSTRAP_GO_TO_END=0        stop at the first failing phase
# These are shell knobs only: the compiler sees the SIMPLE_NATIVE_* values,
# both of which cache/native_build_environment_identity.spl excludes from the
# object identity, so toggling them never changes a cache scope.
bootstrap_stream_batch="${SIMPLE_BOOTSTRAP_STREAM_BATCH:-32}"
[ "${SIMPLE_BOOTSTRAP_STREAM_OBJECTS:-1}" != 0 ] || bootstrap_stream_batch=0
bootstrap_go_to_end=1
[ "${SIMPLE_BOOTSTRAP_GO_TO_END:-1}" != 0 ] || bootstrap_go_to_end=0
bootstrap_receipt_path="${SIMPLE_BOOTSTRAP_REASON_RECEIPT:-}"
validate_bootstrap_receipt=0
# Typed reason used to auto-produce the Stage-3 planner receipt at the end of a
# trust-root Stage-2 lane. Empty means 'do not produce' -- the reason is NEVER
# invented here; the operator types it, exactly as the planner policy requires.
produce_stage3_receipt_reason=''
produce_managed_receipt_reason=''
produce_managed_receipt_requested=0
stop_after_stage3=0
stage4_dual_mode="${SIMPLE_STAGE4_DUAL_MODE:-1}"
stage3_current_acceptance_status=unverified
case "${SIMPLE_NO_STUB_FALLBACK:-0}" in
  1|true|yes|on) strict_bootstrap=1 ;;
  *) strict_bootstrap=0 ;;
esac

while [ "$#" -gt 0 ]; do
  case "$1" in
    --backend=*)
      backend=${1#*=}
      ;;
    --output=*)
      output_dir=${1#*=}
      ;;
    --bootstrap-receipt=*)
      bootstrap_receipt_path=${1#*=}
      ;;
    --validate-bootstrap-receipt)
      validate_bootstrap_receipt=1
      ;;
    --produce-stage3-receipt=*)
      produce_stage3_receipt_reason=${1#*=}
      ;;
    --produce-managed-receipt=*)
      produce_managed_receipt_requested=1
      produce_managed_receipt_reason=${1#*=}
      ;;
    --stop-after-stage3)
      stop_after_stage3=1
      ;;
    --target=*)
      target=${1#*=}
      ;;
    --arch=*)
      arch_arg=${1#*=}
      ;;
    --jobs-memory-policy=*)
      jobs_memory_policy=${1#*=}
      ;;
    --jobs=*)
      jobs=${1#*=}
      ;;
    --deploy)
      deploy=1
      ;;
    --release)
      release_tests=1
      deploy=1
      ;;
    --full-bootstrap)
      full_bootstrap=1
      ;;
    --from-seed|--cold-bootstrap)
      force_from_seed=1
      full_bootstrap=1
      ;;
    --skip-seed)
      require_existing_phase3=1
      ;;
    --path-check)
      path_check=1
      ;;
    --compile-mode=*)
      compile_mode=${1#*=}
      ;;
    --win-config=*)
      win_config=${1#*=}
      ;;
    --simulate-host=*)
      simulate_host=${1#*=}
      ;;
    --fail-fast|--keep-going)
      # Resolved before supervisor dispatch; inherited by every child.
      ;;
    --strategy=*)
      bootstrap_strategy=${1#*=}
      ;;
    --resume-stage3-from-admitted=*)
      resume_stage3_output=${1#*=}
      ;;
    --resume-stage4-from-admitted=*)
      resume_stage4_output=${1#*=}
      ;;
    --pure-simple)
      pure_simple=1
      ;;
    --full-cli)
      full_cli=1
      ;;
    --fresh-cache|--no-cache|--clean-rebuild)
      fresh_cache=1
      ;;
    --invalidate-cache=*)
      selected_invalidation_scope=${1#*=}
      case "${selected_invalidation_scope}" in stage2|stage3|stage4|stage4-debug|stage4b-ui-backend|stage5[0-9]*) ;; *) echo 'error: --invalidate-cache requires a build phase scope' >&2; exit 64 ;; esac
      invalidate_cache_scope="${invalidate_cache_scope:+${invalidate_cache_scope},}${selected_invalidation_scope}"
      ;;
    --refresh-stage2-source-cache=*)
      [ -z "${refresh_stage2_source_cache}" ] || { echo 'error: duplicate source refresh selection' >&2; exit 64; }
      refresh_stage2_source_cache=${1#*=}
      [ -n "${refresh_stage2_source_cache}" ] || exit 64
      ;;
    --incremental-unlimited)
      execution_profile=incremental-unlimited
      ;;
    --diagnostic-sweep)
      diagnostic_sweep=1
      ;;
    --stop-after-stage2)
      stop_after_stage2=1
      ;;
    --defer-stage2-compiler-tests)
      defer_stage2_compiler_tests=1
      ;;
    --stop-after-seed)
      stop_after_seed=1
      ;;
    --diagnostics)
      diagnostics_mode=debug
      ;;
    --diagnostics=*)
      diagnostics_mode=${1#*=}
      ;;
    --diagnostic-root=*)
      diagnostic_root=${1#*=}
      if [ -z "${diagnostic_root}" ]; then
        echo "error: --diagnostic-root requires a path" >&2
        exit 1
      fi
      diagnostic_roots="${diagnostic_roots} --root=${diagnostic_root}"
      ;;
    --diagnostic-child-compiler=*)
      diagnostic_child_compiler=${1#*=}
      if [ -z "${diagnostic_child_compiler}" ]; then
        echo "error: --diagnostic-child-compiler requires a path" >&2
        exit 1
      fi
      ;;
    --clean-release)
      execution_profile=clean-release
      fresh_cache=1
      release_tests=1
      deploy=1
      ;;
    --mode=*)
      bootstrap_mode=${1#*=}
      bootstrap_mode_explicit=1
      if [ -z "${bootstrap_mode}" ]; then
        bootstrap_mode=dynload
      fi
      ;;
    --composition=*)
      bootstrap_composition=${1#*=}
      bootstrap_composition_explicit=1
      case "${bootstrap_composition}" in
        auto|default|core-host-slim) ;;
        *)
          echo "error: invalid --composition='${bootstrap_composition}' (expected auto, default, or core-host-slim)" >&2
          exit 2
          ;;
      esac
      ;;
    --verbose)
      verbose=1
      ;;
    --no-mcp)
      build_mcp=0
      ;;
    --no-deploy-mcp)
      no_deploy_mcp=1
      ;;
    --force-deploy-mcp)
      force_deploy_mcp=1
      ;;
    --stage4-dual-mode)
      stage4_dual_mode=1
      ;;
    --no-stage4-dual-mode)
      stage4_dual_mode=0
      ;;
    --keep-artifacts|--no-verify)
      ;;
    --progress)
      progress_log=default
      ;;
    --progress=*)
      progress_log=${1#*=}
      [ -n "${progress_log}" ] || progress_log=default
      ;;
    --progress-interval=*)
      progress_interval=${1#*=}
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      # Never dump usage here: 100+ lines of help buried the one error line,
      # so a mistyped launch looked exactly like --help.
      echo "error: unknown argument: $1" >&2
      echo "Run '$0 --help' for usage." >&2
      exit 2
      ;;
  esac
  shift
done
# -- argv-parse end
normalize_target() {
  case "${1-}" in
    x86_64|simpleos-x86_64|x86_64-simpleos|x86_64-unknown-simpleos) echo "simpleos-x86_64" ;;
    x86_32|i686|simpleos-x86_32|simpleos-i686|i686-simpleos|x86_32-simpleos|i686-unknown-simpleos) echo "simpleos-i686" ;;
    arm64|aarch64|simpleos-arm64|simpleos-aarch64|arm64-simpleos|aarch64-simpleos|aarch64-unknown-simpleos) echo "simpleos-aarch64" ;;
    arm32|armv7|simpleos-arm32|simpleos-armv7|arm32-simpleos|armv7-simpleos|armv7-unknown-simpleos) echo "simpleos-armv7" ;;
    riscv64|riscv64gc|simpleos-riscv64|riscv64-simpleos|riscv64gc-simpleos|riscv64gc-unknown-simpleos) echo "simpleos-riscv64" ;;
    riscv32|riscv32imac|simpleos-riscv32|riscv32-simpleos|riscv32imac-simpleos|riscv32imac-unknown-simpleos) echo "simpleos-riscv32" ;;
    *) echo "${1-}" ;;
  esac
}

if [ -n "${arch_arg}" ]; then
  if [ -n "${target}" ]; then
    echo "error: --arch='${arch_arg}' cannot be combined with --target='${target}'" >&2
    exit 2
  fi
  arch_norm=$(normalize_target "${arch_arg}")
  case "${arch_norm}" in
    simpleos-*) ;;
    *)
      echo "error: unsupported target for --arch: '${arch_arg}' (expected x86_64, i686/x86_32, aarch64/arm64, armv7/arm32, riscv64, or riscv32)" >&2
      exit 2
      ;;
  esac
  target="${arch_norm}"
fi

target=$(normalize_target "${target}")
case "${SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF:-0}" in
  0|1) ;;
  *) echo "error: SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF must be 0 or 1 (got '${SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF}')" >&2; exit 64 ;;
esac
case "${stage4_dual_mode}" in
  0|1) ;;
  *) echo "error: SIMPLE_STAGE4_DUAL_MODE must be 0 or 1 (got '${stage4_dual_mode}')" >&2; exit 64 ;;
esac

if [ "${stop_after_seed}" -eq 1 ]; then
  [ "${full_bootstrap}" -eq 1 ] && [ "${stop_after_stage2}" -eq 0 ] &&
    [ "${stop_after_stage3}" -eq 0 ] && [ "${pure_simple}" -eq 0 ] &&
    [ -z "${resume_stage3_output}" ] && [ -z "${resume_stage4_output}" ] &&
    [ -z "${refresh_stage2_source_cache}" ] && [ "${full_cli}" -eq 0 ] &&
    [ "${deploy}" -eq 0 ] && [ "${release_tests}" -eq 0 ] && [ "${diagnostic_sweep}" -eq 0 ] &&
    [ "${validate_bootstrap_receipt}" -eq 0 ] &&
    [ "${produce_managed_receipt_requested}" -eq 0 ] && [ -z "${produce_stage3_receipt_reason}" ] || {
    echo 'error: --stop-after-seed requires --full-bootstrap and excludes pure-stage/resume/deploy/test-admission requests' >&2
    exit 64
  }
  case "${target}" in simpleos-*|*-simpleos|freebsd-*)
    echo 'error: --stop-after-seed is a canonical local host prerequisite' >&2; exit 64 ;;
  esac
fi

. "${bootstrap_entry_dir}/bootstrap-build-jobs-policy.shs"
bootstrap_startup_jobs_policy_validate "${jobs_memory_policy}" "${jobs}" || exit 1
if [ "${jobs_memory_policy}" != auto ]; then
  case "${target}" in
    simpleos-*|*-simpleos)
      echo 'error: --jobs-memory-policy=explicit-count applies to canonical local startup, not target delegation or admitted-stage resume' >&2
      exit 1
      ;;
  esac
  if [ -n "${resume_stage3_output}" ] || [ -n "${resume_stage4_output}" ]; then
    echo 'error: --jobs-memory-policy=explicit-count applies to canonical local startup, not target delegation or admitted-stage resume' >&2
    exit 1
  fi
fi
if [ -n "${refresh_stage2_source_cache}" ]; then
  [ "${stop_after_stage2}" -eq 1 ] && [ "${full_bootstrap}" -eq 1 ] &&
    [ "${fresh_cache}" -eq 0 ] && [ -z "${invalidate_cache_scope}" ] &&
    [ "${execution_profile}" != clean-release ] || {
    echo 'error: source refresh is a separate Rust Stage2-only operation; clean/invalidate/resume unsupported' >&2; exit 64;
  }
fi

if [ "${stop_after_stage2}" -eq 1 ]; then
  [ "${stop_after_stage3}" -eq 0 ] &&
    [ -z "${resume_stage3_output}" ] && [ -z "${resume_stage4_output}" ] &&
    [ "${full_cli}" -eq 0 ] && [ "${deploy}" -eq 0 ] &&
    [ "${release_tests}" -eq 0 ] && [ "${diagnostic_sweep}" -eq 0 ] &&
    [ "${diagnostics_mode}" = off ] && [ "${bootstrap_mode}" = dynload ] || {
    echo "error: --stop-after-stage2 excludes Stage 3/4, resume/full-cli/deploy/release/diagnostic options and requires --mode=dynload" >&2
    exit 1
  }
  case "${target}" in
    simpleos-*|*-simpleos)
      echo "error: --stop-after-stage2 is unavailable for the SimpleOS target lane" >&2
      exit 1
      ;;
  esac
elif [ "${stop_after_stage3}" -eq 1 ]; then
  [ -z "${resume_stage3_output}" ] && [ -z "${resume_stage4_output}" ] &&
    [ "${full_cli}" -eq 0 ] && [ "${deploy}" -eq 0 ] &&
    [ "${release_tests}" -eq 0 ] && [ "${diagnostic_sweep}" -eq 0 ] &&
    [ "${diagnostics_mode}" = off ] && [ "${bootstrap_mode}" = dynload ] || {
    echo "error: --stop-after-stage3 excludes resume/full-cli/deploy/release/diagnostic options and requires --mode=dynload" >&2
    exit 1
  }
fi

# Reject malformed diagnostics options before planner admission. Option syntax
# errors are non-executing and must remain diagnosable without a stage receipt.
case "${diagnostics_mode}" in
  off|test|debug) ;;
  *)
    echo "error: --diagnostics requires off, debug, or test (got '${diagnostics_mode}')" >&2
    exit 1
    ;;
esac

case "${compile_mode}" in
  shard|phase) compile_mode=shard ;;
  file) compile_mode=file ;;
  *)
    echo "error: --compile-mode requires shard or file (got '${compile_mode}')" >&2
    exit 2
    ;;
esac

case "${win_config}" in
  mingw|gnu) win_config=mingw ;;
  msvc) win_config=msvc ;;
  *)
    echo "error: --win-config requires mingw or msvc (got '${win_config}')" >&2
    exit 2
    ;;
esac

if [ "${require_existing_phase3}" -eq 1 ] &&
   { [ "${force_from_seed}" -eq 1 ] || [ "${full_bootstrap}" -eq 1 ] ||
     [ "${stop_after_seed}" -eq 1 ] || [ "${stop_after_stage2}" -eq 1 ]; }; then
  echo "error: --skip-seed conflicts with --from-seed, --cold-bootstrap, --full-bootstrap, --stop-after-seed, and --stop-after-stage2" >&2
  exit 2
fi

if [ "${path_check}" -eq 1 ]; then
  STAGE3_POLICY_SDN="${bootstrap_early_repo_root}/scripts/bootstrap/stage3-native-host-link-policy.sdn"
  export STAGE3_POLICY_SDN
  . "${bootstrap_early_repo_root}/scripts/bootstrap/stage3-native-host-link-policy.shs"
  if [ -n "${simulate_host}" ]; then
    STAGE3_SIMULATE_HOST="${simulate_host}"
    export STAGE3_SIMULATE_HOST
  fi
  stage3_check_native_host_match "${target}" "${win_config}" || exit 2
  pc_plat="${STAGE3_HOST_PLATFORM}"
  pc_cpu="${STAGE3_HOST_CPU}"
  pc_target="${STAGE3_RESOLVED_TARGET}"
  pc_wcfg="n/a"
  pc_exe=""
  if [ "${pc_plat}" = "windows" ]; then
    pc_wcfg="${win_config}"
    pc_exe=".exe"
  fi
  pc_shared_phase="all"
  if [ "${stop_after_stage3}" -eq 1 ]; then
    pc_shared_phase="p3"
  fi
  if [ "${SIMPLE_PATH_CHECK_HAS_PHASE3:-}" = "1" ]; then
    pc_has_phase3=1
  elif [ "${SIMPLE_PATH_CHECK_HAS_PHASE3:-}" = "0" ]; then
    pc_has_phase3=0
  elif bootstrap_probe_phase3_binary "${bootstrap_early_repo_root}" "${output_dir}" "${pc_target}" "${pc_exe}" &&
       bootstrap_locate_phase3_runtime_dir "${bootstrap_early_repo_root}" "${output_dir}" "${detected_p3_bin}" "${pc_shared_phase}"; then
    pc_has_phase3=1
  else
    pc_has_phase3=0
  fi
  if [ "${require_existing_phase3}" -eq 1 ] && [ "${pc_has_phase3}" -eq 0 ]; then
    echo "error: --skip-seed requires an existing Phase 3+ pure-Simple host compiler and runtime directory, none found" >&2
    exit 2
  fi
  set -- --path-check --phase="${pc_shared_phase}" --compile-mode="${compile_mode}" --win-config="${win_config}"
  if [ "${bootstrap_mode_explicit}" -eq 1 ] && { [ "${bootstrap_mode}" = "dynload" ] || [ "${bootstrap_mode}" = "one-binary" ]; }; then
    set -- "$@" --p4-link-mode="${bootstrap_mode}"
  else
    set -- "$@" --p4-link-mode=one-binary
  fi
  if [ -n "${target}" ]; then
    set -- "$@" --target="${target}"
  fi
  if [ -n "${simulate_host}" ]; then
    set -- "$@" --simulate-host="${simulate_host}"
  fi
  if [ "${bootstrap_composition_explicit}" -eq 1 ]; then
    set -- "$@" --composition="${bootstrap_composition}"
  fi
  if [ "${force_from_seed}" -eq 0 ] && [ "${full_bootstrap}" -eq 0 ] && [ "${pc_has_phase3}" -eq 1 ]; then
    printf 'PATH_ACTION|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|win_config=%s|phase=init|step=detect-phase3-compiler|compile_mode=%s|link_mode=dynlib|xray=0|release=0|status=ALIVE\n' \
      "${pc_plat}" "${pc_cpu}" "${pc_wcfg}" "${compile_mode}"
    printf 'PATH_ACTION|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|win_config=%s|phase=init|step=skip-phase1-phase2|compile_mode=%s|link_mode=dynlib|xray=0|release=0|status=ALIVE\n' \
      "${pc_plat}" "${pc_cpu}" "${pc_wcfg}" "${compile_mode}"
    pc_sub_out=$(sh "${bootstrap_early_repo_root}/scripts/bootstrap/build-phase3-phase4.shs" "$@") || exit $?
    printf '%s\n' "${pc_sub_out}"
    pc_sub_cnt=$(printf '%s\n' "${pc_sub_out}" | awk '/^PATH_ACTION\|/ { n++ } END { print n + 0 }')
    pc_total=$((pc_sub_cnt + 2))
    printf 'PATH_SUMMARY|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|target=%s|mode=skip-p1-p2|actions=%s|status=PASS\n' \
      "${pc_plat}" "${pc_cpu}" "${pc_target}" "${pc_total}"
    exit 0
  fi
  printf 'PATH_ACTION|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|win_config=%s|phase=p1|step=cargo-seed-build|compile_mode=%s|link_mode=one-binary|xray=0|release=0|status=ALIVE\n' \
    "${pc_plat}" "${pc_cpu}" "${pc_wcfg}" "${compile_mode}"
  if [ "${stop_after_seed}" -eq 1 ]; then
    printf 'PATH_SUMMARY|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|target=%s|mode=cold-seed|actions=1|status=PASS\n' \
      "${pc_plat}" "${pc_cpu}" "${pc_target}"
    exit 0
  fi
  printf 'PATH_ACTION|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|win_config=%s|phase=p2|step=seed-to-stage2|compile_mode=%s|link_mode=dynlib|xray=0|release=0|status=ALIVE\n' \
    "${pc_plat}" "${pc_cpu}" "${pc_wcfg}" "${compile_mode}"
  if [ "${stop_after_stage2}" -eq 1 ]; then
    printf 'PATH_SUMMARY|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|target=%s|mode=cold-seed|actions=2|status=PASS\n' \
      "${pc_plat}" "${pc_cpu}" "${pc_target}"
    exit 0
  fi
  pc_sub_out=$(sh "${bootstrap_early_repo_root}/scripts/bootstrap/build-phase3-phase4.shs" "$@") || exit $?
  printf '%s\n' "${pc_sub_out}"
  pc_sub_cnt=$(printf '%s\n' "${pc_sub_out}" | awk '/^PATH_ACTION\|/ { n++ } END { print n + 0 }')
  pc_total=$((pc_sub_cnt + 2))
  printf 'PATH_SUMMARY|script=bootstrap-from-scratch.sh|platform=%s|cpu=%s|target=%s|mode=cold-seed|actions=%s|status=PASS\n' \
    "${pc_plat}" "${pc_cpu}" "${pc_target}" "${pc_total}"
  exit 0
fi

if [ "${compile_mode}" = "shard" ] && [ "${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-0}" != "1" ]; then
  echo "error: --compile-mode=shard (phased HIR/MIR) is debug-only; the default is file -> obj. Set SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 only to diagnose a phased-only bug." >&2
  exit 2
fi

# This is the common staged-bootstrap boundary, including Windows forwarding
# and admitted Stage 3 resume. A direct/ad-hoc invocation cannot start even
# Stage 1 without the canonical receipt produced by the pure-Simple planner.
# Checked BEFORE the trust-root chain below, on the raw flags that select that
# lane, so the refusal is what the caller sees rather than the generic
# reason-receipt diagnostic. Fail closed rather than silently ignore: a receipt
# the caller believes was produced, but was not, is exactly the failure mode
# this gate exists to stop. Pinned by
# scripts/check/check-bootstrap-stage3-receipt-autowire.shs.
if [ -n "${produce_stage3_receipt_reason}" ] &&
   { [ "${stop_after_stage2}" -ne 1 ] ||
     { [ "${full_bootstrap}" -ne 1 ] && [ -z "${SIMPLE_BUILD_COMPILER:-}" ]; } ||
     { [ -n "${bootstrap_receipt_path}" ] && [ -f "${bootstrap_receipt_path}" ]; }; }; then
  echo "bootstrap-policy-error: produce-stage3-receipt-requires-stage2-trust-root-lane" >&2
  exit 64
fi
# A named pure-Simple parent only selects the lane here; the trust-root chain
# below must validate its provenance before enabling receipt production.
if [ "${produce_managed_receipt_requested}" -eq 1 ]; then
  sh "${bootstrap_entry_dir}/lib/managed-planner-policy.shs" \
    "${produce_managed_receipt_reason}" "${stop_after_stage2}" \
    "${full_bootstrap}" "${bootstrap_receipt_path}" || exit 64
fi
bootstrap_stage2_trust_root=0
bootstrap_stage2_parent_override=
bootstrap_stage2_parent_authority=
bootstrap_stage2_parent_runtime=
if [ "${stop_after_seed}" -eq 1 ]; then
  # Seed construction precedes any pure-Simple planner. Its existing Cargo
  # fingerprint/immutable generation publisher remains the authority owner.
  # The explicit stop below prevents this exception from starting Phase 2.
  bootstrap_stage2_trust_root=1
  bootstrap_stage2_parent_authority=explicit-full-bootstrap-seed-prerequisite
  bootstrap_reason=seed-prerequisite-refresh
elif [ "${stop_after_stage2}" -eq 1 ] && [ "${full_bootstrap}" -eq 1 ] &&
   { [ -z "${bootstrap_receipt_path}" ] || [ ! -f "${bootstrap_receipt_path}" ]; }; then
  # The first independently admitted pure-Simple parent cannot itself require
  # a receipt produced by that parent. Keep this trust-root exception narrower
  # than every ordinary/resume/deploy path: explicit Rust rebuild, native
  # Stage-2-only stop, dynload mode, and the full Stage 2 admission gates below.
  bootstrap_stage2_trust_root=1
  bootstrap_stage2_parent_authority=explicit-full-bootstrap-stage2-trust-root
  bootstrap_reason=stage2-trust-root-refresh
elif [ "${stop_after_stage2}" -eq 1 ] &&
   [ -n "${SIMPLE_BUILD_COMPILER:-}" ] &&
   { [ -z "${bootstrap_receipt_path}" ] || [ ! -f "${bootstrap_receipt_path}" ]; }; then
  # A previously admitted pure-Simple release may refresh the first Stage2
  # producer without re-entering the Rust seed lane. Admission is bound to the
  # executable bytes, host target, and exact version by the immutable runtime
  # provenance record; a path or version string alone is never authority.
  . "${bootstrap_early_repo_root}/scripts/bootstrap/admit-stage2-parent.shs"
  bootstrap_stage2_parent_admit \
    "${SIMPLE_BUILD_COMPILER}" "${bootstrap_early_repo_root}" || {
    echo "bootstrap-policy-error: stage2-parent-runtime-provenance-rejected" >&2
    exit 64
  }
  bootstrap_stage2_trust_root=1
  bootstrap_stage2_parent_override=${BOOTSTRAP_STAGE2_PARENT_PATH}
  bootstrap_stage2_parent_authority=${BOOTSTRAP_STAGE2_PARENT_AUTHORITY}
  bootstrap_stage2_parent_runtime=${BOOTSTRAP_STAGE2_PARENT_RUNTIME_PATH:-}
  bootstrap_reason=stage2-trust-root-refresh
elif case "${target}" in simpleos-*|*-simpleos) true ;; *) false ;; esac; then
  # SimpleOS cross-target lanes delegate to src/os/port/bootstrap_cross.spl
  # rather than the 4-stage host self-host planner.
  bootstrap_stage2_trust_root=1
  bootstrap_stage2_parent_authority=simpleos-cross-target-dispatch
  bootstrap_reason=simpleos-cross-target
elif [ -z "${bootstrap_receipt_path}" ] || [ ! -f "${bootstrap_receipt_path}" ]; then
  # The named command must be one that PLANS a receipt, never one that starts a
  # stage, and must list every flag the planner requires. The old wording named
  # 'simple build bootstrap --bootstrap-reason=... --bootstrap-receipt=...',
  # which on the Rust seed silently dropped both flags and started a real Stage 1
  # native-build. Gated by scripts/check/check-bootstrap-receipt-instruction.shs.
  echo "bootstrap-policy-error: reason-receipt-required; run 'simple run src/app/build/bootstrap_receipt_main.spl --bootstrap-reason=<typed-reason> --bootstrap-receipt=<path> --parent-compiler-sha256=<hex64> --runtime-snapshot-sha256=<hex64> --planner-source-closure-sha256=<hex64> --planner-sha256=<hex64>'" >&2
  exit 64
fi
if [ "${bootstrap_stage2_trust_root}" -eq 0 ]; then
  case "${bootstrap_receipt_path}" in
    /*) ;;
    *) bootstrap_receipt_path="$(pwd -P)/${bootstrap_receipt_path}" ;;
  esac
  bootstrap_receipt_target='//bootstrap:stage4'
  if [ "${stop_after_stage2}" -eq 1 ]; then
    bootstrap_receipt_target='//bootstrap:stage2'
  elif [ -n "${resume_stage3_output}" ] || [ "${stop_after_stage3}" -eq 1 ]; then
    bootstrap_receipt_target='//bootstrap:stage3'
  fi
  # Reader-side twin of the producer binding at the Stage-2 trust-root lane
  # (PR #929, SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT=${...:-${output_dir}}).
  # bootstrap_planner_v2_verify refuses a receipt whose output root is outside
  # <repo>/build unless that variable names it -- and this call site never set
  # it. A Stage 3 resume names its own output root right there on the command
  # line, so a lane using a private storage root (.simple/storage/build/...)
  # produced a receipt that its own next step refused as
  # planner-admission-v2-unbound. Bind the verify to THIS run's own resume
  # output root and nothing wider; an operator-supplied value always wins.
  # Stage 4 is the exact twin of the Stage 3 case above and was left unbound by
  # PR #955: bootstrap-strategy.sh:693 drives --resume-stage4-from-admitted
  # through this SAME bootstrap_planner_v2_verify call, and
  # resume-stage4-from-admitted.sh repeats the //bootstrap:stage4 verification,
  # so a lane on a private storage root reached Stage 4 and was refused as
  # planner-admission-v2-unbound for the identical reason. Bind it the same way,
  # to THIS run's own resume output root and nothing wider.
  bootstrap_resume_output_arg=${resume_stage3_output}
  [ -n "${bootstrap_resume_output_arg}" ] ||
    bootstrap_resume_output_arg=${resume_stage4_output}
  if [ -n "${bootstrap_resume_output_arg}" ] &&
     [ -z "${SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT:-}" ]; then
    bootstrap_resume_output_root=$(
      CDPATH= cd -- "${bootstrap_resume_output_arg}" 2>/dev/null && pwd -P
    ) || bootstrap_resume_output_root=
    [ -n "${bootstrap_resume_output_root}" ] &&
      [ "${bootstrap_resume_output_root}" != / ] || {
      echo "bootstrap-policy-error: resume-output-root-unresolvable" >&2
      exit 64
    }
    SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT=${bootstrap_resume_output_root}
    export SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT
  fi
  bootstrap_planner_v2_verify "${bootstrap_receipt_path}" "${bootstrap_early_repo_root}" || {
    echo "bootstrap-policy-error: malformed-or-untrusted-planner-admission-v2" >&2
    exit 64
  }
  [ "$(bootstrap_planner_v2_field target "${bootstrap_receipt_path}")" = "${bootstrap_receipt_target}" ] || {
    echo "bootstrap-policy-error: planner-admission-target-mismatch" >&2
    exit 64
  }
  bootstrap_reason=$(bootstrap_planner_v2_field reason "${bootstrap_receipt_path}") || exit 64
  SIMPLE_BOOTSTRAP_REASON_RECEIPT=${bootstrap_receipt_path}
  export SIMPLE_BOOTSTRAP_REASON_RECEIPT
fi
if [ "${validate_bootstrap_receipt}" -eq 1 ]; then
  echo "bootstrap-policy: receipt-valid target=${bootstrap_receipt_target} reason=${bootstrap_reason} execution=not-attempted"
  exit 0
fi

# Conflict-marker pre-flight. This script builds $PWD, not a commit, so a
# parallel session mid-write in the shared working copy is read as source. On
# 2026-09-05 a Stage-3 lane died 2 minutes in with "failed to parse
# src/lib/nogc_sync_mut/io_runtime.spl at 64:1 ... found TripleLt" -- TripleLt
# being `<<<`, a conflict marker -- while the file was clean in git, identical
# to HEAD, and last committed 22 hours earlier. Its mtime was 51 seconds AFTER
# the run started: another session held markers on disk for part of a minute.
# Every conflict-marker guard in the repo is range-based on COMMITTED content
# by deliberate design (see
# doc/08_tracking/bug/conflict_markers_reported_at_origin_were_working_copy_only_2026-08-11.md),
# so none of them can see this, and the wrapper had no pre-flight of its own.
# The Rust side already refuses ("Rust inputs changed during full bootstrap");
# this is the missing .spl equivalent.
# Deliberately placed AFTER the --validate-bootstrap-receipt early exit so a
# validation-only invocation never trips it, and BEFORE any stage starts.
# A single line-initial marker is enough: unlike prose, no valid Simple source
# begins a line with one, and a torn read often exposes only one side of the
# pair. Costs ~0.2s over the tracked .spl set.
# doc/08_tracking/bug/bootstrap_reads_transiently_broken_shared_working_copy_2026-09-05.md
if git -C "${bootstrap_early_repo_root}" rev-parse --git-dir >/dev/null 2>&1; then
  bootstrap_marker_hits=$(git -C "${bootstrap_early_repo_root}" grep -l -I \
    -e '^<<<<<<<' -e '^>>>>>>>' -e '^%%%%%%%' -- 'src/*.spl' 2>/dev/null | head -5)
  if [ -n "${bootstrap_marker_hits}" ]; then
    echo "bootstrap-policy-error: working-copy-conflict-markers; refusing to build a torn tree" >&2
    echo "${bootstrap_marker_hits}" | while IFS= read -r bootstrap_marker_file; do
      [ -n "${bootstrap_marker_file}" ] && echo "  ${bootstrap_marker_file}" >&2
    done
    echo "  These are WORKING-COPY markers; git may well report the files clean by the" >&2
    echo "  time you look. Re-run once the writing session has finished." >&2
    exit 64
  fi
fi

case "${progress_interval}" in
  ''|*[!0-9]*|0)
    echo "error: --progress-interval requires a positive integer" >&2
    exit 1
    ;;
esac

if [ -z "${backend}" ]; then
  backend=llvm
fi
# K1 policy `llvm` (src/compositions/kernel_llvm) links no Cranelift port and
# no JIT lane, so the stage-3 closure never references rt_cranelift_* /
# spl_cranelift_* (Rust-only symbols the core-c-bootstrap bundle cannot
# provide). Its only admissible backends are the LLVM ones.
# Admitting `llvm-cranelift:cranelift` below is a POLICY check only: it does
# not make a Cranelift-capable compiler linkable here. Every stage link in
# this script passes --runtime-bundle core-c-bootstrap, and that bundle never
# admits simple_native_all (native_all_allowed_for_runtime_bundle), the only
# owner of the real rt_cranelift_* / spl_cranelift_*; the core-C archive binds
# them to runtime_cranelift_bridge_stub.c (named trap), so a combined-policy
# compiler built here aborts on its first Cranelift call. A compiler carrying
# the real Rust Cranelift bridge is linked outside this script, with the auto
# bundle and --runtime-path naming a simple_native_all runtime directory.
# One owner per overlapping rt_* symbol: --runtime-owner / SIMPLE_RUNTIME_OWNER
# (c default, rust, simple fails closed). A producer that predates the switch
# takes owner c from a directory prepared by
# scripts/bootstrap/prepare-runtime-owner.shs.
case "${SIMPLE_KERNEL_K1_POLICY:-unselected}:${backend}" in
  llvm-cranelift:llvm|llvm-cranelift:llvm-lib|llvm-cranelift:cranelift) ;;
  llvm:llvm|llvm:llvm-lib) ;;
  *)
    echo "error: bootstrap backend '${backend}' is incompatible with SIMPLE_KERNEL_K1_POLICY='${SIMPLE_KERNEL_K1_POLICY}' (llvm-cranelift admits llvm|llvm-lib|cranelift; llvm admits llvm|llvm-lib)" >&2
    exit 1
    ;;
esac
case "${backend}" in
  llvm|llvm-lib|cranelift) ;;
  *)
    echo "error: unsupported bootstrap backend '${backend}' (expected llvm, llvm-lib, or cranelift)" >&2
    exit 1
    ;;
esac

case "${bootstrap_mode}" in
  dynload|one-binary) ;;
  *)
    echo "error: unknown --mode '${bootstrap_mode}' (expected dynload or one-binary)" >&2
    exit 1
    ;;
esac

case "${execution_profile}" in
  incremental|incremental-unlimited|clean-release) ;;
  *)
    echo "error: unknown bootstrap execution profile '${execution_profile}'" >&2
    exit 1
    ;;
esac

. "${bootstrap_entry_dir}/bootstrap-cache-policy.shs"
. "${bootstrap_entry_dir}/bootstrap-cache-lineage.shs"
. "${bootstrap_entry_dir}/bootstrap-cache-release-vector.shs"
bootstrap_strategy_validate "${bootstrap_strategy}" || {
  echo "error: unknown --strategy '${bootstrap_strategy}' (expected adhoc, normal, or full)" >&2
  exit 1
}
bootstrap_failure_policy=$(bootstrap_strategy_failure_policy "${bootstrap_strategy}")
SIMPLE_BOOTSTRAP_STRATEGY=${bootstrap_strategy}
SIMPLE_BOOTSTRAP_FAILURE_POLICY=${bootstrap_failure_policy}
export SIMPLE_BOOTSTRAP_STRATEGY SIMPLE_BOOTSTRAP_FAILURE_POLICY

if [ -n "${refresh_stage2_source_cache}" ]; then
  [ "${stop_after_stage2}" -eq 1 ] && [ "${full_bootstrap}" -eq 1 ] &&
    [ "${fresh_cache}" -eq 0 ] && [ -z "${invalidate_cache_scope}" ] &&
    [ -z "${resume_stage3_output}" ] && [ -z "${resume_stage4_output}" ] &&
    [ "${execution_profile}" != clean-release ] || {
    echo 'error: source refresh requires separate Rust Stage2-only operation' >&2; exit 64;
  }
fi

if [ "${stop_after_stage2}" -eq 1 ] && [ -n "${resume_stage3_output}" ]; then
  echo "error: --stop-after-stage2 and --resume-stage3-from-admitted conflict" >&2
  exit 1
fi

if [ -n "${resume_stage3_output}" ]; then
  [ "${full_bootstrap}" -eq 0 ] && [ "${full_cli}" -eq 0 ] &&
    [ "${deploy}" -eq 0 ] &&
    [ "${release_tests}" -eq 0 ] && [ "${diagnostic_sweep}" -eq 0 ] &&
    [ "${diagnostics_mode}" = off ] || {
    echo "error: Stage 3 resume is mutually exclusive with rebuild/deploy/diagnostic options" >&2
    exit 1
  }
  case "${jobs}" in
    '') ;;
    1)
      if [ -n "${SIMPLE_STAGE3_DIRECT_THREADS:-}" ] && [ "${SIMPLE_STAGE3_DIRECT_THREADS}" != 1 ]; then
        echo 'error: Stage 3 --jobs conflicts with SIMPLE_STAGE3_DIRECT_THREADS' >&2; exit 1
      fi
      SIMPLE_STAGE3_DIRECT_THREADS=1
      export SIMPLE_STAGE3_DIRECT_THREADS
      ;;
    *[!0-9]*|0*) echo 'error: Stage 3 direct resume --jobs must be an integer from 1 to 64' >&2; exit 1 ;;
    *)
      [ "${jobs}" -le 64 ] 2>/dev/null || { echo 'error: Stage 3 direct resume --jobs must be an integer from 1 to 64' >&2; exit 1; }
      if [ -n "${SIMPLE_STAGE3_DIRECT_THREADS:-}" ] && [ "${SIMPLE_STAGE3_DIRECT_THREADS}" != "${jobs}" ]; then
        echo 'error: Stage 3 --jobs conflicts with SIMPLE_STAGE3_DIRECT_THREADS' >&2; exit 1
      fi
      SIMPLE_STAGE3_DIRECT_THREADS=${jobs}
      export SIMPLE_STAGE3_DIRECT_THREADS
      ;;
  esac
  case "${invalidate_cache_scope}" in ''|stage3) ;; *) echo 'error: Stage 3 resume can invalidate only stage3' >&2; exit 64 ;; esac
  RESUME_STAGE3_CACHE_ACTION=reuse
  [ "${fresh_cache}" -eq 0 ] || RESUME_STAGE3_CACHE_ACTION=clean
  [ "${invalidate_cache_scope}" != stage3 ] || RESUME_STAGE3_CACHE_ACTION=invalidate
  export RESUME_STAGE3_CACHE_ACTION
  if [ -n "${bootstrap_receipt_path}" ]; then
    SIMPLE_BOOTSTRAP_REASON_RECEIPT="${bootstrap_receipt_path}"
    export SIMPLE_BOOTSTRAP_REASON_RECEIPT
  fi
  case "${invalidate_cache_scope}" in ''|stage3) ;; *) echo 'error: Stage 3 resume can invalidate only stage3' >&2; exit 64 ;; esac
  RESUME_STAGE3_CACHE_ACTION=reuse
  [ "${fresh_cache}" -eq 0 ] || RESUME_STAGE3_CACHE_ACTION=clean
  [ "${invalidate_cache_scope}" != stage3 ] || RESUME_STAGE3_CACHE_ACTION=invalidate
  export RESUME_STAGE3_CACHE_ACTION
  . "${bootstrap_early_repo_root}/scripts/bootstrap/bootstrap-materialized-startup.shs"
  bootstrap_materialized_resume_startup "${bootstrap_early_repo_root}" "${resume_stage3_output}" || exit 1
  exec /bin/sh "$(dirname -- "$0")/resume-stage3-from-admitted.sh" "${resume_stage3_output}"
fi

if [ -n "${resume_stage4_output}" ]; then
  scheduler_stage4_quarantine=${SIMPLE_BOOTSTRAP_STAGE4_QUARANTINE:-0}
  case "${scheduler_stage4_quarantine}" in 0|1) ;; *) exit 1 ;; esac
  scheduler_lineage_admission=${SIMPLE_BOOTSTRAP_LINEAGE_ADMISSION:-}
  scheduler_lineage_sha256=${SIMPLE_BOOTSTRAP_LINEAGE_ADMISSION_SHA256:-}
  [ -n "${scheduler_lineage_admission}" ] &&
    [ -n "${scheduler_lineage_sha256}" ] || {
    echo "error: Stage 4 resume requires a scheduler lineage admission" >&2
    exit 1
  }
  . "${bootstrap_early_repo_root}/scripts/bootstrap/bootstrap-scheduler-contract.shs"
  [ "$(bootstrap_scheduler_hash_file "${scheduler_lineage_admission}" 2>/dev/null || true)" = \
      "${scheduler_lineage_sha256}" ] || {
    echo "error: scheduler lineage admission hash did not verify" >&2; exit 1;
  }
  scheduler_lineage_generation=$(bootstrap_scheduler_manifest_value generation \
    "${scheduler_lineage_admission}") || exit 1
  scheduler_lineage_lease_sha=$(bootstrap_scheduler_manifest_value lease_sha256 \
    "${scheduler_lineage_admission}") || exit 1
  scheduler_lineage_output=$(bootstrap_scheduler_manifest_value bootstrap_output \
    "${scheduler_lineage_admission}") || exit 1
  bootstrap_scheduler_verify_lineage_admission \
    "${scheduler_lineage_admission}" "${scheduler_lineage_generation}" \
    "${scheduler_lineage_lease_sha}" "${scheduler_lineage_output}" || {
    echo "error: scheduler lineage admission did not re-verify" >&2; exit 1;
  }
  [ -z "${resume_stage3_output}" ] && [ "${full_bootstrap}" -eq 0 ] &&
    [ "${fresh_cache}" -eq 0 ] &&
    [ "${diagnostic_sweep}" -eq 0 ] && [ "${diagnostics_mode}" = off ] &&
    { [ "${deploy}" -eq 1 ] ||
      [ "${scheduler_stage4_quarantine}" -eq 1 ]; } || {
    echo "error: Stage 4 resume requires --deploy or the qualified scheduler quarantine authority and excludes rebuild/diagnostic options" >&2
    exit 1
  }
  case "${jobs}" in ''|1) jobs=1 ;; *) echo "error: Stage 4 resume permits only --jobs=1 (resume reuses the already-admitted stage-3 artifact and only relinks the full CLI; a jobs value here would be silently ignored)" >&2; exit 1 ;; esac
  output_dir=${resume_stage4_output}
  full_cli=1
fi

case "${diagnostics_mode}" in
  off) ;;
  test)
    [ -n "${progress_log}" ] || progress_log=default
    SIMPLE_COMPILER_PHASE_PROFILE=${SIMPLE_COMPILER_PHASE_PROFILE:-1}
    export SIMPLE_BOOTSTRAP_DIAGNOSTICS_MODE SIMPLE_COMPILER_PHASE_PROFILE
    ;;
  debug)
    [ -n "${progress_log}" ] || progress_log=default
    SIMPLE_BOOTSTRAP_DIAG=${SIMPLE_BOOTSTRAP_DIAG:-1}
    SIMPLE_COMPILER_TRACE=${SIMPLE_COMPILER_TRACE:-1}
    SIMPLE_COMPILER_PHASE_PROFILE=${SIMPLE_COMPILER_PHASE_PROFILE:-1}
    SIMPLE_KEEP_LLVM_IR=${SIMPLE_KEEP_LLVM_IR:-1}
    SIMPLE_MEM_SNAPSHOT=${SIMPLE_MEM_SNAPSHOT:-1}
    export SIMPLE_BOOTSTRAP_DIAGNOSTICS_MODE SIMPLE_BOOTSTRAP_DIAG
    export SIMPLE_COMPILER_TRACE SIMPLE_COMPILER_PHASE_PROFILE
    export SIMPLE_KEEP_LLVM_IR SIMPLE_MEM_SNAPSHOT
    ;;
  *)
    echo "error: --diagnostics requires off, debug, or test (got '${diagnostics_mode}')" >&2
    exit 1
    ;;
esac

if [ "${pure_simple}" -eq 1 ] && [ "${full_bootstrap}" -eq 1 ]; then
  echo "error: --pure-simple and --full-bootstrap conflict" >&2
  exit 1
fi

if [ "${deploy}" -eq 1 ] || [ "${bootstrap_mode}" = "one-binary" ]; then
  full_cli=1
fi

# A caller-controlled "supervised" environment marker is routing state, never
# publication authority. Coordinated normal/full Stage 4 must enter through the
# admitted resume above, where the immutable lineage receipt is re-verified,
# UNLESS default Phase 1/2 seed-skip reuses an existing verified Phase 3+ host
# compiler + runtime directory (`bootstrap_run_shared_phase3_phase4`).
bootstrap_can_reuse_phase3=0
if [ "${force_from_seed}" -eq 0 ] && [ "${full_bootstrap}" -eq 0 ] &&
   [ "${stop_after_seed}" -eq 0 ] && [ "${stop_after_stage2}" -eq 0 ] &&
   [ -z "${resume_stage3_output}" ] && [ -z "${resume_stage4_output}" ] &&
   [ -z "${resume_managed_output:-}" ] && [ "${diagnostic_sweep}" -eq 0 ]; then
  bootstrap_early_phase=all
  if [ "${stop_after_stage3}" -eq 1 ]; then
    bootstrap_early_phase=p3
  fi
  bootstrap_early_host_probe_vars "${win_config}"
  if bootstrap_probe_phase3_binary "${bootstrap_early_repo_root}" "${output_dir}" "${bootstrap_early_plat}" "${bootstrap_early_exe}" &&
     bootstrap_locate_phase3_runtime_dir "${bootstrap_early_repo_root}" "${output_dir}" "${detected_p3_bin}" "${bootstrap_early_phase}"; then
    bootstrap_can_reuse_phase3=1
  fi
fi
if [ "${bootstrap_strategy}" != adhoc ] && [ "${full_cli}" -eq 1 ] &&
   [ -z "${resume_stage4_output}" ] && [ "${require_existing_phase3}" -eq 0 ] &&
   [ "${bootstrap_can_reuse_phase3}" -eq 0 ]; then
  echo "error: coordinated Stage 4 requires scheduler lineage admission; use --strategy=adhoc only for the explicit legacy lane" >&2
  exit 1
fi

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
repo_root=$(CDPATH= cd -- "${script_dir}/../.." && pwd -P)
. "${repo_root}/scripts/bootstrap/bootstrap-cache-policy.shs"
cd "${repo_root}"
BOOTSTRAP_STAGE3_FACADE_PATH=\
"${repo_root}/scripts/check/lib/bootstrap-stage3-provenance.shs"
BOOTSTRAP_STAGE3_VERSION_ROOT=${repo_root}
export BOOTSTRAP_STAGE3_FACADE_PATH BOOTSTRAP_STAGE3_VERSION_ROOT
. "${BOOTSTRAP_STAGE3_FACADE_PATH}"
PORTABLE_LOCK_ATOMIC_HELPER_PATH=\
"${repo_root}/scripts/check/lib/portable-hardlink-lock.pl"
export PORTABLE_LOCK_ATOMIC_HELPER_PATH
. "${repo_root}/scripts/check/lib/bootstrap-stage3/phase2-compat-manifest.shs"
. "${repo_root}/scripts/check/lib/portable-process-lock.shs"
. "${repo_root}/scripts/bootstrap/bootstrap-authority-wiring.shs"
. "${repo_root}/scripts/bootstrap/bootstrap-deploy-transaction.shs"
. "${repo_root}/scripts/setup/release-platform.shs"
bootstrap_runtime_authority_path=\
"${repo_root}/src/compiler_rust/target/bootstrap"
bootstrap_script_path="${repo_root}/scripts/bootstrap/bootstrap-from-scratch.sh"
bootstrap_script_sha256_before=$(bootstrap_stage3_hash_file "${bootstrap_script_path}")
bootstrap_provenance_helper="${repo_root}/scripts/check/lib/bootstrap-stage3-provenance.shs"
bootstrap_provenance_helper_sha256_before=$(
  bootstrap_stage3_hash_file "${bootstrap_provenance_helper}"
)
bootstrap_provenance_bundle_fingerprint_before=$(
  bootstrap_stage3_helper_bundle_fingerprint
)
STAGE4_PROVENANCE_HELPER_PATH=\
"${repo_root}/scripts/check/lib/stage4-candidate-provenance.shs"
export STAGE4_PROVENANCE_HELPER_PATH
. "${STAGE4_PROVENANCE_HELPER_PATH}"
RESUME_STAGE4_HELPER_PATH=\
"${repo_root}/scripts/bootstrap/resume-stage4-from-admitted.sh"
. "${RESUME_STAGE4_HELPER_PATH}"
stage4_provenance_helper_sha256_before=$(
  bootstrap_stage3_hash_file "${STAGE4_PROVENANCE_HELPER_PATH}"
)

# Concurrency guard: two bootstraps sharing one ${output_dir} interleave logs
# and race binary writes (observed 2026-07-24: twin stage2 builds truncated
# each other's linked binary to 0 KB, and target/bootstrap/simple was clobbered
# to 0 bytes by the same class of race). Directory-based lock, stale-safe.
bootstrap_lock_handle=
rust_target_lock_handle=
rust_shared_cache_lock_handle=
rust_shared_cache_root=
rust_shared_cache_common_dir=
if [ "${SIMPLE_BOOTSTRAP_RUST_CARGO_CACHE_ROOT+x}" = x ]; then
  rust_shared_cache_root=$(bootstrap_authority_validate_rust_cargo_cache_root \
    "${SIMPLE_BOOTSTRAP_RUST_CARGO_CACHE_ROOT}" "${repo_root}") || exit 1
  rust_shared_cache_common_dir=$(bootstrap_authority_rust_cargo_cache_common_dir \
    "${repo_root}" "${rust_shared_cache_root}") || exit 1
fi
portable_lock_canonical_output "${output_dir}" || {
  echo "error: invalid or inaccessible bootstrap output path: ${output_dir}" >&2
  exit 1
}
output_dir=${PORTABLE_LOCK_CANONICAL_OUTPUT}
bootstrap_storage_receipt="${SIMPLE_BOOTSTRAP_EVIDENCE_ROOT}/storage-authority.sdn"
output_dir=$(simple_bootstrap_storage_select_output "${output_dir}" "${bootstrap_storage_receipt}") || exit 70

# Disk-space precondition. A full bootstrap needs ~10-15 GB (Rust authority
# cargo target tree + generation publish + stage2/3 native artifacts); below
# roughly that it has been observed to die SILENTLY -- no error, no
# diagnostic, just a corrupt or missing artifact discovered minutes later.
# Refuse up front with an actionable message instead. Checks BOTH the output
# tree (stage2/3 artifacts, native caches, the Rust authority's own
# rust-authority-<fingerprint> cargo target under --full-bootstrap) and the
# repo root (bootstrap.generations/, .bootstrap-authority-locks/, and the
# checked-out Rust sources under src/compiler_rust/target/), since a caller
# can point --output at a different filesystem than the repo lives on and
# either one filling up is fatal. `df -P` is used deliberately: POSIX output
# format has a fixed column layout (Filesystem 1024-blocks Used Available
# Capacity Mounted-on) and never line-wraps a long filesystem name onto a
# second line the way plain `df` can on some Linux/BSD builds, which would
# otherwise misalign the awk column read; `-k` pins the unit to 1024-byte
# blocks so the number is unambiguous across platforms (GNU/BSD/macOS/MSYS on
# Windows all support -P -k identically -- verified on this host's MSYS df).
# A `df` that cannot be run at all (missing tool, unrecognised path) reports
# unknown space rather than a bad number, and the gate skips rather than
# false-failing on that host -- absence of a working `df` is not evidence of
# low disk. Threshold overridable via SIMPLE_BOOTSTRAP_MIN_FREE_GB for
# unusual setups (e.g. a deliberately tight CI container); 0 disables the
# gate outright.
bootstrap_free_space_kb() {
  bfsk_path=$1
  [ -e "${bfsk_path}" ] || return 1
  bfsk_line=$(df -Pk "${bfsk_path}" 2>/dev/null | awk 'NR==2 {print $4}') ||
    return 1
  case "${bfsk_line}" in ''|*[!0-9]*) return 1 ;; esac
  printf '%s\n' "${bfsk_line}"
}
bootstrap_check_disk_space() {
  bcds_min_gb=${SIMPLE_BOOTSTRAP_MIN_FREE_GB:-${MIN_FREE_GB:-10}}
  case "${bcds_min_gb}" in ''|*[!0-9]*) bcds_min_gb=10 ;; esac
  [ "${bcds_min_gb}" -gt 0 ] || return 0
  bcds_min_kb=$((bcds_min_gb * 1024 * 1024))
  bcds_worst_kb=
  bcds_worst_path=
  for bcds_probe_path in "${output_dir}" "${repo_root}" "${rust_shared_cache_root}"; do
    bcds_probe_kb=$(bootstrap_free_space_kb "${bcds_probe_path}") || continue
    if [ -z "${bcds_worst_kb}" ] || [ "${bcds_probe_kb}" -lt "${bcds_worst_kb}" ]
    then
      bcds_worst_kb=${bcds_probe_kb}
      bcds_worst_path=${bcds_probe_path}
    fi
  done
  # No usable df reading on this host/path at all -- skip rather than guess.
  [ -n "${bcds_worst_kb}" ] || return 0
  if [ "${bcds_worst_kb}" -lt "${bcds_min_kb}" ]; then
    bcds_worst_gb=$((bcds_worst_kb / 1024 / 1024))
    bcds_short_gb=$(((bcds_min_kb - bcds_worst_kb + 1024 * 1024 - 1) / 1024 / 1024))
    echo "error: insufficient disk space to start a bootstrap: ${bcds_worst_gb} GB free on the filesystem holding ${bcds_worst_path}, need at least ${bcds_min_gb} GB (short by ~${bcds_short_gb} GB)" >&2
    echo "error: a bootstrap that starts below this floor has previously died SILENTLY when disk filled mid-build; free space first (see rust-authority generation GC in scripts/bootstrap/bootstrap-authority-wiring.shs, and build/w/rust-authority-* / bootstrap.generations/ as the largest reclaimable consumers) or override with SIMPLE_BOOTSTRAP_MIN_FREE_GB=<n> (or MIN_FREE_GB=<n>) if this host is intentionally tight" >&2
    return 1
  fi
}
bootstrap_check_disk_space || exit 1
if [ "${full_bootstrap}" -eq 1 ]; then
  sh "${repo_root}/scripts/check/check-bootstrap-preflight.shs" --disk-only || {
    echo "error: bootstrap disk preflight failed before Cargo; no compiler stage was started" >&2
    exit 1
  }
fi

[ -z "${resume_stage4_output}" ] ||
  [ "${output_dir}" = "${scheduler_lineage_output}" ] || {
  echo "error: Stage 4 output differs from scheduler lineage admission" >&2
  exit 1
}
bootstrap_lock_root="$(dirname -- "${output_dir}")/.simple-bootstrap-locks"
bootstrap_lock_name="output-$(bootstrap_stage3_args_sha256 "${output_dir}")"
portable_lock_acquire "${bootstrap_lock_root}" "${bootstrap_lock_name}" \
  "${SIMPLE_BOOTSTRAP_LOCK_WAIT_SECONDS:-30}" || {
  echo "error: timed out waiting for bootstrap output ownership: ${output_dir}" >&2
  exit 1
}
bootstrap_lock_handle=${PORTABLE_LOCK_HANDLE}
bootstrap_progress_pid=
deploy_lock_handle=
bootstrap_deploy_tx_active=0
bootstrap_progress_state=
build_progress_events=
build_progress_storage_root=${SIMPLE_WORKTREE_STORAGE_ROOT:-"${repo_root}/.simple/storage"}
build_progress_snapshot="${build_progress_storage_root}/build/progress/current.sdn"
build_id="bootstrap-$$"
mkdir -p "$(dirname -- "${build_progress_snapshot}")"
rm -f "${build_progress_snapshot}"
export SIMPLE_WORKTREE_STORAGE_ROOT="${build_progress_storage_root}"
export SIMPLE_BUILD_PROGRESS_SNAPSHOT="${build_progress_snapshot}"
export SIMPLE_BUILD_ID="${build_id}"
bootstrap_progress_event() {
  [ -n "${build_progress_events}" ] || return 0
  progress_phase=$1
  progress_current=$2
  progress_terminal=${3:-running}
  progress_failed=${4:-unknown}
  if [ "${progress_terminal}" = succeeded ]; then
    printf 'event=build_progress phase=%s unit_kind=tasks done=6 total=6 remaining=0 tasks_done=6 tasks_total=6 tasks_remaining=0 failed=0 cached=unknown current=%s terminal=succeeded\n' \
      "${progress_phase}" "${progress_current}" >>"${build_progress_events}"
  else
    printf 'event=build_progress phase=%s unit_kind=unknown done=unknown total=unknown remaining=unknown tasks_done=unknown tasks_total=unknown tasks_remaining=unknown failed=%s cached=unknown current=%s terminal=%s\n' \
      "${progress_phase}" "${progress_failed}" "${progress_current}" \
      "${progress_terminal}" >>"${build_progress_events}"
  fi
}
bootstrap_last_milestone=init
bootstrap_verdict_written=0
# Set by a failure path that knows WHY it failed; the EXIT trap then names it
# in the VERDICT line instead of repeating the milestone. [a-z0-9-] only.
bootstrap_abort_reason=
stage2_tests_attempt_id=
bootstrap_verdict() {
  bootstrap_verdict_written=1
  line="VERDICT — $1"
  echo "$line" >&2
  if [ -n "${progress_log}" ]; then
    echo "$line" >>"${progress_log}" 2>/dev/null || true
  fi
}
bootstrap_progress_mark() {
  milestone=$1
  bootstrap_last_milestone=${milestone}
  [ -n "${progress_log}" ] || return 0
  main_log=${2:-}
  {
    echo "milestone=${milestone}"
    echo "main_log=${main_log}"
  } >"${bootstrap_progress_state}.tmp.$$"
  mv "${bootstrap_progress_state}.tmp.$$" "${bootstrap_progress_state}"
  printf 'event=milestone timestamp=%s status=alive pid=%s milestone=%s main_log=%s\n' \
    "$(date +%s)" "$$" "${milestone}" "${main_log:-absent}" >>"${progress_log}"
  case "${milestone}" in
    complete|exit-0)
      bootstrap_progress_event complete complete succeeded 0
      ;;
    exit-*)
      bootstrap_progress_event "${milestone}" failed failed 1
      ;;
    *)
      bootstrap_progress_event "${milestone}" "${milestone}" running unknown
      ;;
  esac
}
# Cheap per-step elapsed-time instrumentation for the pre-stage-2 region
# (fingerprint milestone -> stage2 milestone), which measured ~85-106s at
# 0.5-7% tree CPU with no prior attribution. One `date +%s` call per named
# step (never per inner-loop iteration) — negligible added wall time.
bootstrap_step_ts=""
bootstrap_step_mark() {
  step_name=$1
  step_now=$(date +%s)
  if [ -n "${bootstrap_step_ts}" ]; then
    step_elapsed_s=$(( step_now - bootstrap_step_ts ))
  else
    step_elapsed_s=0
  fi
  bootstrap_step_ts=${step_now}
  printf 'event=step name=%s elapsed_s=%s\n' "${step_name}" "${step_elapsed_s}" >&2
  if [ -n "${progress_log}" ]; then
    printf 'event=step name=%s elapsed_s=%s\n' "${step_name}" "${step_elapsed_s}" >>"${progress_log}" 2>/dev/null || true
  fi
}
# Kill every non-detached descendant so a failed/terminated run leaves no
# orphans (launcher, rustc, helpers, watcher) holding output ownership. The
# session guard makes this shell the leader of its own group (PID == PGID), so
# a group signal reaches exactly this run's tree. Windows has no reliable group
# signal for native children: taskkill /T each tracked child instead.
bootstrap_reap_descendants() {
  [ "${bootstrap_session_pid:-}" = "$$" ] || return 0
  trap '' HUP INT QUIT TERM
  case "$(uname -s 2>/dev/null)" in
    MINGW*|MSYS*|CYGWIN*)
      for bootstrap_reap_pid in $(jobs -p 2>/dev/null); do
        bootstrap_reap_win=$(cat "/proc/${bootstrap_reap_pid}/winpid" 2>/dev/null || printf '%s' "${bootstrap_reap_pid}")
        taskkill //T //F //PID "${bootstrap_reap_win}" >/dev/null 2>&1 || true
      done
      ;;
  esac
  kill -s TERM -- "-$$" 2>/dev/null || true
  bootstrap_reap_i=0
  while [ "${bootstrap_reap_i}" -lt 3 ]; do
    bootstrap_reap_left=
    for bootstrap_reap_pid in $(pgrep -g "$$" 2>/dev/null); do
      [ "${bootstrap_reap_pid}" = "$$" ] || bootstrap_reap_left="${bootstrap_reap_left} ${bootstrap_reap_pid}"
    done
    [ -n "${bootstrap_reap_left}" ] || return 0
    sleep 1; bootstrap_reap_i=$((bootstrap_reap_i + 1))
  done
  # shellcheck disable=SC2086
  kill -KILL ${bootstrap_reap_left} 2>/dev/null || true
}
# This work root is reused. A timestamp or matching compiler hash cannot
# distinguish concurrent or interrupted attempts. Use mktemp strictly for a
# unique diagnostic identity; failure to allocate it omits the extra context.
bootstrap_stage2_attempt_id() {
  attempt_dir=$(mktemp -d "$1/stage2.XXXXXXXXXXXXXXXX" 2>/dev/null) || return 0
  rmdir "$attempt_dir" 2>/dev/null || :
  printf '%s' "${attempt_dir##*/}"
}
# Keep the outer signal and status authoritative. Report a completed tool
# row only when this invocation and its admitted compiler own the summary.
bootstrap_stage2_timeout_context() {
  [ -n "${stage2_tests_attempt_id:-}" ] && [ -n "${stage2_tests_sha:-}" ] &&
    [ -f "${stage2_tests_summary:-}" ] && [ ! -L "$stage2_tests_summary" ] || return 0
  perl -e '
    use strict;
    my ($attempt, $sha, $path) = @ARGV;
    open my $summary, "<", $path or exit;
    my %header;
    while (<$summary>) {
      last unless s/\r?\n\z//;  # An interrupted append is not a complete row.
      if (/\A(schema|phase|stage2_attempt_id|actual_compiler_sha256|compiler_hash_status)=(.*)\z/) {
        exit if exists $header{$1};
        $header{$1} = $2;
      }
      next unless /\Atask=compiler_cli_build\|/;
      last unless $header{schema} eq "bootstrap-phase-verification-v1" &&
        $header{phase} eq "stage2" && $header{stage2_attempt_id} eq $attempt &&
        $header{actual_compiler_sha256} eq $sha && $header{compiler_hash_status} eq "PASS";
      # Match the executable row emitted by run_matrix_task, including its
      # terminal fields. Paths can contain "=" and are never printed.
      if (/\Atask=compiler_cli_build\|result=TIMEOUT\|status=124\|elapsed_seconds=([0-9]{1,10})
           \|max_rss_kib=(?:[0-9]+|unknown)\|log=[^|]+\|artifact=[^|]+
           \|artifact_status=producer-failed\|artifact_sha256=-\|sanity_status=not-reviewed
           \|behavior_qualified=0\|stage4_snapshot_before=not-applicable\|stage4_snapshot_after=not-applicable
           \|executed=not-applicable\|passed=not-applicable\|failed=not-applicable\|skipped=not-applicable\z/x) {
        print " prior_task=compiler_cli_build prior_result=TIMEOUT prior_status=124 prior_elapsed_seconds=$1";
      }
      last;
    }
  ' "$stage2_tests_attempt_id" "$stage2_tests_sha" "$stage2_tests_summary" 2>/dev/null || :
}
bootstrap_cleanup() {
  bootstrap_status=${1:-$?}
  trap - EXIT HUP INT QUIT TERM
  set +e
  if [ "${bootstrap_verdict_written}" -eq 0 ]; then
    bootstrap_prior_context=
    if [ "${bootstrap_last_milestone}" = stage2-compiler-tests ]; then
      bootstrap_prior_context=$(bootstrap_stage2_timeout_context)
    fi
    bootstrap_verdict "ABORTED: stage=${bootstrap_last_milestone} exit=${bootstrap_status} signal=${bootstrap_abnormal_signal:-none} reason=${bootstrap_abort_reason:-${bootstrap_last_milestone}}${bootstrap_prior_context}"
  fi
  resume_stage4_release_continuation_lock
  if [ "${bootstrap_deploy_tx_active:-0}" -eq 1 ]; then
    bootstrap_deploy_tx_abort || true
  fi
  if [ -n "${progress_log}" ] && [ -n "${bootstrap_progress_state}" ]; then
    bootstrap_progress_mark "exit-${bootstrap_status}" ""
  fi
  if [ -n "${bootstrap_progress_pid}" ]; then
    kill "${bootstrap_progress_pid}" 2>/dev/null || true
    wait "${bootstrap_progress_pid}" 2>/dev/null || true
  fi
  if [ -z "${bootstrap_abnormal_signal:-}" ]; then
    bootstrap_cache_release_all
    if [ -n "${attempt_archive:-}" ] && [ -d "${attempt_archive}" ]; then
      for terminal in "${log_dir}"/stage[23]*.log "${stage3_provenance_dir}"/*.env "${stage3_provenance_dir}"/*.transcript; do
        [ ! -f "${terminal}" ] || cp -p "${terminal}" "${attempt_archive}/terminal.${terminal##*/}"
      done
      if ! bootstrap_cache_freeze_attempt "${attempt_archive}"; then
        echo "bootstrap-evidence-error: could not freeze attempt ${attempt_archive}" >&2
        [ "${bootstrap_status}" -ne 0 ] || bootstrap_status=1
      fi
    fi
    if [ -n "${deploy_lock_handle}" ]; then
      portable_lock_release "${deploy_lock_handle}"
      deploy_lock_handle=
    fi
    if [ -n "${rust_target_lock_handle}" ]; then
      portable_lock_release "${rust_target_lock_handle}"
      rust_target_lock_handle=
    fi
    if [ -n "${rust_shared_cache_lock_handle}" ]; then
      portable_lock_release "${rust_shared_cache_lock_handle}"
      rust_shared_cache_lock_handle=
    fi
    if [ -n "${bootstrap_lock_handle}" ]; then
      portable_lock_release "${bootstrap_lock_handle}"
      bootstrap_lock_handle=
    fi
  fi
  if [ "${bootstrap_status}" -ne 0 ] || [ -n "${bootstrap_abnormal_signal:-}" ]; then
    bootstrap_reap_descendants
  fi
  exit "${bootstrap_status}"
}
bootstrap_signal_exit() {
  bootstrap_abnormal_signal=$1
  bootstrap_signal_status=$2
  trap - HUP INT QUIT TERM
  exit "${bootstrap_signal_status}"
}
bootstrap_abnormal_signal=
trap 'bootstrap_cleanup $?' EXIT
trap 'bootstrap_signal_exit HUP 129' HUP
trap 'bootstrap_signal_exit INT 130' INT
trap 'bootstrap_signal_exit QUIT 131' QUIT
trap 'bootstrap_signal_exit TERM 143' TERM

if [ -n "${progress_log}" ]; then
  [ "${progress_log}" != default ] || progress_log="${output_dir}/bootstrap-progress.log"
  mkdir -p "$(dirname -- "${progress_log}")"
  progress_log="$(CDPATH= cd -- "$(dirname -- "${progress_log}")" && pwd -P)/$(basename -- "${progress_log}")"
  mkdir -p "${output_dir}"
  bootstrap_progress_state="$(CDPATH= cd -- "${output_dir}" && pwd -P)/bootstrap-progress.state"
  build_progress_events="$(CDPATH= cd -- "${output_dir}" && pwd -P)/bootstrap-build-progress.events"
  : >"${progress_log}"
  : >"${build_progress_events}"
  bootstrap_progress_mark starting ""
  sh "${repo_root}/scripts/bootstrap/bootstrap-from-scratch.sh" progress-watch \
    --pid="$$" --state-file="${bootstrap_progress_state}" \
    --event-file="${build_progress_events}" \
    --progress-log="${progress_log}" --interval="${progress_interval}" &
  bootstrap_progress_pid=$!
fi

# ===========================================================================
# Platform detection — <arch>-<vendor>-<os>-<abi> target triple
# ===========================================================================

host_os=$(uname -s 2>/dev/null || echo unknown)

if [ "${full_cli}" -eq 1 ]; then
  case "${host_os}" in
    Linux|Darwin) ;;
    *)
      echo "error: Stage 4 full-CLI capsule preparation requires native Linux or macOS" >&2
      exit 1
      ;;
  esac
fi

# FreeBSD must build inside FreeBSD. Linux hosts use the QEMU verifier, which
# syncs the repository and invokes this same wrapper in the guest.
if [ "${target}" = "freebsd-x86_64" ] && [ "${host_os}" != "FreeBSD" ]; then
  echo "error: FreeBSD bootstrap must run inside FreeBSD." >&2
  echo "  Linux host: sh scripts/check/check-freebsd-bootstrap-qemu.shs --full" >&2
  exit 1
fi

# SimpleOS target-lane dispatch (host-driven bootstrap to staged guest artifacts)
simpleos_cross_target=""
simpleos_guest_lane=""
case "${target}" in
  simpleos-x86_64)
    simpleos_cross_target="simpleos-x86_64"
    simpleos_guest_lane="x86_64-simpleos"
    ;;
  simpleos-i686)
    simpleos_cross_target="i686-simpleos"
    simpleos_guest_lane="i686-simpleos"
    ;;
  simpleos-aarch64)
    simpleos_cross_target="aarch64-simpleos"
    simpleos_guest_lane="aarch64-simpleos"
    ;;
  simpleos-armv7)
    simpleos_cross_target="armv7-simpleos"
    simpleos_guest_lane="armv7-simpleos"
    ;;
  simpleos-riscv64)
    simpleos_cross_target="riscv64gc-simpleos"
    simpleos_guest_lane="riscv64gc-simpleos"
    ;;
  simpleos-riscv32)
    simpleos_cross_target="riscv32imac-simpleos"
    simpleos_guest_lane="riscv32imac-simpleos"
    ;;
esac
if [ -n "${simpleos_cross_target}" ]; then
  simpleos_args="--target=${simpleos_cross_target} --build-dir=${output_dir}"
  if [ "${verbose}" -eq 1 ]; then
    simpleos_args="${simpleos_args} --verbose"
  fi
  if [ -n "${jobs}" ]; then
    simpleos_args="${simpleos_args} --jobs=${jobs}"
  fi
  if [ "${deploy}" -eq 1 ]; then
    simpleos_args="${simpleos_args} --package"
  fi
  echo "Bootstrap target lane: ${target}"
  echo "  guest lane: ${simpleos_guest_lane}"
  exec "${repo_root}/bin/simple" run src/os/port/bootstrap_cross.spl -- ${simpleos_args}
fi

# Git Bash exports MSYSTEM and would otherwise select GNU implicitly. The
# Windows bootstrap default is the Clang MinGW UCRT (gnu) lane; MSVC is an
# explicit opt-in through SIMPLE_WINDOWS_ABI=msvc (--msvc).
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*|Windows*)
    if [ -z "${SIMPLE_WINDOWS_ABI:-}" ]; then
      SIMPLE_WINDOWS_ABI=gnu
      export SIMPLE_WINDOWS_ABI
    fi
    # Canonical owner prepares once, or validates and reuses a supplied receipt.
    # Later provenance checks still revalidate current source/alias identity.
    . "${repo_root}/scripts/bootstrap/bootstrap-materialized-startup.shs"
    bootstrap_materialized_startup "${repo_root}" "${output_dir}" || exit 1
    ;;
esac

# Explicit llvm uses llc CLI; the native Linux/FreeBSD Rust binding is static.
# llvm-lib and all other hosts retain the shared-provider requirement.
LLVM_PROVIDER_REQUIREMENT=shared
case "$(uname -s):${backend}" in
  Linux:llvm|FreeBSD:llvm) LLVM_PROVIDER_REQUIREMENT=static-cli ;;
esac
# Shared platform detection
. "${repo_root}/scripts/setup/platform-detect.shs"
PLATFORM="${PLATFORM_TRIPLE}"
arch="${PLATFORM_ARCH}"
os="${PLATFORM_OS}"

# Default lock scope needs the platform, unavailable at early handle setup.
if [ -z "${rust_shared_cache_root}" ]; then
  rust_shared_cache_common_dir=$(bootstrap_authority_default_rust_cargo_lock_domain "${repo_root}" "${os}") || exit 1
fi
echo "Platform: ${PLATFORM}"

exe_suffix=""
archive_prefix="lib"
archive_suffix=".a"
# Empty off Windows: the expansion below then contributes no arguments at all,
# leaving the Linux/macOS/FreeBSD invocations byte-identical.
bootstrap_windows_abi_env=""
bootstrap_windows_cc_env=""
bootstrap_windows_include_env=""
bootstrap_windows_lib_env=""
bootstrap_windows_libpath_env=""
# The pure-Simple stages pick their process-spawn implementation from the OS
# env var (io/process_ops.spl _is_windows_platform reads env_get("OS")); a
# curated env that omits it sends every bare-name child spawn (git above all)
# down the POSIX path, which fails with -1 on Windows -- observed as
# SCV-E-ADMISSION git-event-source-unavailable and "workaround Git failed (-1)"
# in the stage-2 sanity. Always carry OS for the native build lanes.
bootstrap_windows_os_env=""
if [ "${os}" = "windows" ]; then
  bootstrap_windows_os_env="OS=${OS:-Windows_NT}"
fi
if [ "${os}" = "windows" ]; then
  exe_suffix=".exe"
  case "${SIMPLE_LINKER_FLAVOR:-${PLATFORM_ABI}}" in
    gnu|mingw) windows_linker_abi="gnu" ;;
    msvc) windows_linker_abi="msvc" ;;
    *) echo "error: SIMPLE_LINKER_FLAVOR must be gnu, mingw, or msvc on Windows" >&2; exit 1 ;;
  esac
  if [ "${windows_linker_abi}" != "${PLATFORM_ABI}" ]; then
    echo "error: SIMPLE_LINKER_FLAVOR conflicts with SIMPLE_WINDOWS_ABI=${PLATFORM_ABI}" >&2
    exit 1
  fi
  SIMPLE_WINDOWS_ABI="${PLATFORM_ABI}"
  SIMPLE_LINKER_FLAVOR="${windows_linker_abi}"
  export SIMPLE_WINDOWS_ABI SIMPLE_LINKER_FLAVOR
  # Stage 2/3 run the compiler under a HERMETIC env that forwards only an
  # explicit allowlist. `Target` carries arch+os but NO abi field, so
  # `x86_64-pc-windows-msvc` and `...-gnu` parse identically and
  # `Target::linker_flavor()` (common/src/target.rs:744) decides Windows flavor
  # from the ENVIRONMENT: SIMPLE_LINKER_FLAVOR first, else an `MSYSTEM`
  # heuristic. Dropping the variable therefore did not fall back to the
  # requested target -- it fell back to MSYSTEM, which is always set under Git
  # Bash, so an explicit `--target x86_64-pc-windows-msvc` silently built with
  # GNU flavour and selected the wrong main-stub C driver. Forward the explicit
  # choice.
  bootstrap_windows_abi_env="SIMPLE_WINDOWS_ABI=${SIMPLE_WINDOWS_ABI} SIMPLE_LINKER_FLAVOR=${SIMPLE_LINKER_FLAVOR}"
  if [ "${PLATFORM_ABI}" = "msvc" ]; then
    # Stage 2/3 forward INCLUDE/LIB/LIBPATH by NAME even when empty (the env
    # name list is pinned), and a SET-but-empty LIB disables lld-link's own
    # MSVC/SDK auto-detection: a stage2 link failed with "could not open
    # 'ucrt.lib'" (and kernel32/msvcrt/...) while clang-cl, which tolerates an
    # empty INCLUDE, compiled fine. Resolve the dirs here from the same
    # vswhere/SDK discovery the lane setup script uses, without adopting the
    # rest of that script (subshell, discovery-only mode).
    if [ -z "${LIB:-}" ] || [ -z "${INCLUDE:-}" ]; then
      msvc_dirs=$(SIMPLE_MSVC_ENV_DIRS_ONLY=1 SIMPLE_PROJECT_ROOT="${repo_root}" sh -c \
        '. "$1/scripts/setup/windows-msvc-bootstrap-env.shs" >/dev/null || exit 1; printf "%s\n%s\n" "$LIB" "$INCLUDE"' \
        sh "${repo_root}") || {
        echo "error: LIB/INCLUDE are empty and MSVC/Windows SDK discovery failed (scripts/setup/windows-msvc-bootstrap-env.shs)" >&2
        exit 1
      }
      [ -n "${LIB:-}" ] || LIB=$(printf '%s\n' "${msvc_dirs}" | sed -n 1p)
      [ -n "${INCLUDE:-}" ] || INCLUDE=$(printf '%s\n' "${msvc_dirs}" | sed -n 2p)
      [ -n "${LIB}" ] && [ -n "${INCLUDE}" ] || {
        echo "error: MSVC/Windows SDK discovery returned an empty LIB or INCLUDE" >&2
        exit 1
      }
      export LIB INCLUDE
      unset msvc_dirs
    fi
    archive_prefix=""
    archive_suffix=".lib"
  else
    archive_prefix="lib"
    archive_suffix=".a"
  fi
fi

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  elif command -v sha256 >/dev/null 2>&1; then
    sha256 -q "$1"
  elif command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha256 "$1" | awk '{print $NF}'
  else
    echo "error: no SHA-256 tool found (sha256sum, shasum, sha256, or openssl)" >&2
    return 1
  fi
}

hash_stream() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 | awk '{print $1}'
  elif command -v sha256 >/dev/null 2>&1; then
    sha256 | awk '{print $NF}'
  elif command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha256 | awk '{print $NF}'
  else
    echo "error: no SHA-256 tool found (sha256sum, shasum, sha256, or openssl)" >&2
    return 1
  fi
}

hash_path_list() {
  while IFS= read -r file; do
    printf '%s  %s\n' "$(hash_file "${file}")" "${file}"
  done
}

. "${bootstrap_entry_dir}/lib/run-timeout.shs"

run_timeout_kill() {
  timeout_seconds=$1
  shift
  if command -v timeout >/dev/null 2>&1; then
    timeout -k 1s "${timeout_seconds}s" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout -k 1s "${timeout_seconds}s" "$@"
  else
    "$@"
  fi
}

absolute_path() {
  case "$1" in
    /*) printf '%s\n' "$1" ;;
    [A-Za-z]:[\\/]*) cygpath -u -- "$1" ;;
    *) printf '%s/%s\n' "${repo_root}" "$1" ;;
  esac
}

bootstrap_refresh_stage2_source_path() {
  [ "$#" -eq 1 ] || return 1
  case "$1" in
    [A-Za-z]:[\\/]*)
      # MSYS can rewrite a nested bash.exe option to D:/... before parsing.
      # Preserve the strict lexical checks before cygpath can normalize them.
      refresh_native_path=$(printf '%s\n' "$1" | tr '\\' '/') || return 1
      case "/${refresh_native_path}/" in *//*|*/./*|*/../*) return 1 ;; esac
      absolute_path "$refresh_native_path"
      ;;
    *) printf '%s\n' "$1" ;;
  esac
}

if [ -n "${refresh_stage2_source_cache}" ]; then
  refresh_stage2_source_cache=$(bootstrap_refresh_stage2_source_path "${refresh_stage2_source_cache}") || {
    echo 'error: source refresh predecessor path normalization failed' >&2
    exit 64
  }
fi

if [ -n "${LLVM_PREFIX:-}" ] && [ -d "${LLVM_PREFIX}/bin" ]; then
  # llvm-config --prefix reports a native spelling (on Windows a C:/... path);
  # a drive-letter entry is not a resolvable PATH element for MSYS command
  # lookup (the "C:" colon splits the entry), which silently leaves the
  # admitted LLVM provider behind other toolchain dirs on PATH. Prepend the
  # POSIX spelling so downstream command -v / command scans see it first.
  bootstrap_llvm_path_prefix="${LLVM_PREFIX}"
  case "${bootstrap_llvm_path_prefix}" in
    [A-Za-z]:[\\/]*)
      bootstrap_llvm_path_prefix=$(cygpath -u "${bootstrap_llvm_path_prefix}") || bootstrap_llvm_path_prefix="" ;;
  esac
  if [ -n "${bootstrap_llvm_path_prefix}" ]; then
    case ":${PATH}:" in
      *":${bootstrap_llvm_path_prefix}/bin:"*) ;;
      *) export PATH="${bootstrap_llvm_path_prefix}/bin:${PATH}" ;;
    esac
  fi
fi

# Bind builds to existing canonical tool directories. Hosted launchers may
# inject duplicate, missing, or symlinked PATH entries (notably Cryptex paths
# on macOS); those are not stable provenance authorities.
bootstrap_canonical_path=
bootstrap_path_old_ifs=$IFS
IFS=:
for bootstrap_path_entry in ${PATH}; do
  IFS=$bootstrap_path_old_ifs
  # Codex launchers prepend per-invocation arg0 shims that can disappear while
  # a long Rust authority build is running. They are not compiler/tool
  # authorities, and admitting them here makes the later before/after tool
  # snapshot fail solely because the launcher cleaned its temporary session.
  case "${bootstrap_path_entry}" in
    */.codex/tmp/arg0/*) IFS=:; continue ;;
  esac
  [ -d "${bootstrap_path_entry}" ] || {
    IFS=:
    continue
  }
  # An inherited directory may exist but deny traversal (for example a
  # protected WindowsApps package). It is not an admitted tool authority.
  # Skip that incidental entry; required tool discovery/pins below still fail
  # closed if no usable compiler/tool remains.
  if bootstrap_canonical_entry=$(
    CDPATH= cd -- "${bootstrap_path_entry}" && pwd -P
  ); then
    bootstrap_path_entry=${bootstrap_canonical_entry}
  else
    printf 'warning: skipping inaccessible bootstrap PATH directory: %s\n' "${bootstrap_path_entry}" >&2
    IFS=:
    continue
  fi
  case ":${bootstrap_canonical_path}:" in
    *":${bootstrap_path_entry}:"*) ;;
    *)
      bootstrap_canonical_path=\
"${bootstrap_canonical_path:+${bootstrap_canonical_path}:}${bootstrap_path_entry}"
      ;;
  esac
  IFS=:
done
IFS=$bootstrap_path_old_ifs
[ -n "${bootstrap_canonical_path}" ] || {
  echo "error: canonical bootstrap PATH is empty" >&2
  exit 1
}
PATH=${bootstrap_canonical_path}
export PATH

log_dir="${output_dir}/logs/${PLATFORM}"
mkdir -p "${log_dir}"
case "${SIMPLE_ABI_POLICY:-unselected}" in
  v1)
    simple_abi_policy=v1
    simple_abi_version=1
    simple_abi_deferred=0
    simple_abi_cflags='-DSIMPLE_ABI_VERSION=1 -DSIMPLE_ABI_VERSION_DEFERRED=0'
    ;;
  unselected|'')
    echo "error: SIMPLE_ABI_POLICY must match canonical v1" >&2
    exit 1
    ;;
  *)
    echo "error: unknown SIMPLE_ABI_POLICY '${SIMPLE_ABI_POLICY}'" >&2
    exit 1
    ;;
esac
SIMPLE_ABI_POLICY=${simple_abi_policy}
export SIMPLE_ABI_POLICY
case "${SIMPLE_PLUGIN_MANIFEST_POLICY:-unselected}" in
  simple-sdn) ;;
  unselected|'')
    echo "error: SIMPLE_PLUGIN_MANIFEST_POLICY must match canonical simple-sdn" >&2
    exit 1
    ;;
  *)
    echo "error: unknown SIMPLE_PLUGIN_MANIFEST_POLICY '${SIMPLE_PLUGIN_MANIFEST_POLICY}'" >&2
    exit 1
    ;;
esac
export SIMPLE_PLUGIN_MANIFEST_POLICY
# Entry-closure receipts bind logical inventory selectors, not host paths.
# Verify these fixed checkout roots physically before publishing relative argv;
# an external/symlinked tree must not acquire an in-repository identity.
bootstrap_checkout_source_root() {
  bootstrap_checkout_relative=$1
  case "${bootstrap_checkout_relative}" in
    src/plugins|src/compositions/core_host_slim|src/compositions/cuda_static|src/compositions/cuda_dynamic|src/compositions/cuda_disabled) ;;
    *) echo 'error: unsupported canonical checkout source root' >&2; return 1 ;;
  esac
  bootstrap_checkout_expected="${repo_root}/${bootstrap_checkout_relative}"
  bootstrap_checkout_physical=$(CDPATH= cd -- "${bootstrap_checkout_expected}" && pwd -P) || return 1
  [ "${bootstrap_checkout_physical}" = "${bootstrap_checkout_expected}" ] || {
    echo 'error: canonical checkout source root resolves outside its logical identity' >&2
    return 1
  }
  printf '%s\n' "${bootstrap_checkout_relative}"
}
plugin_policy_source_root=$(bootstrap_checkout_source_root src/plugins) || exit 1
case "${bootstrap_composition}" in
  auto)
    if [ -d "${repo_root}/src/compositions/core_host_slim" ]; then
      bootstrap_composition=core-host-slim
    else
      bootstrap_composition=default
    fi
    ;;
  core-host-slim)
    [ -d "${repo_root}/src/compositions/core_host_slim" ] && [ ! -L "${repo_root}/src/compositions/core_host_slim" ] || {
      echo "error: missing slim composition root src/compositions/core_host_slim under ${repo_root}" >&2
      exit 1
    }
    ;;
  default) ;;
  *)
    echo "error: invalid --composition='${bootstrap_composition}' (expected auto, default, or core-host-slim)" >&2
    exit 2
    ;;
esac
if [ "${bootstrap_composition}" = "core-host-slim" ]; then
  slim_composition_source_root=$(bootstrap_checkout_source_root src/compositions/core_host_slim) || exit 1
  bootstrap_slim_source_args="--source ${slim_composition_source_root}"
  bootstrap_stage2_tail_source_args=""
  bootstrap_stage4_tail_source_args=""
else
  bootstrap_slim_source_args=""
  bootstrap_stage2_tail_source_args="--source ${plugin_policy_source_root}"
  bootstrap_stage4_tail_source_args="--source src/os --source ${plugin_policy_source_root}"
fi
# CUDA is a compiler composition choice, not a host-device probe. Generate an
# immutable selected source root from the canonical compiler manifest, so a
# disabled build never imports the PTX implementation. Each manifest identity
# has a separate source/cache identity, including enabled and placement changes.
compiler_backend_manifest="${repo_root}/src/compiler/simple.sdn"
compiler_cuda_setting() {
  awk -v key="$1" '
    /^compiler_backends:[[:space:]]*$/ { section=1; next }
    /^[^[:space:]#]/ { section=0; cuda=0 }
    section && /^  cuda:[[:space:]]*$/ { cuda=1; next }
    section && /^  [^[:space:]#]/ { cuda=0 }
    section && cuda && $1 == key ":" { count++; value=$2 }
    END { if (count != 1 || value == "") exit 1; print value }
  ' "${compiler_backend_manifest}"
}
cuda_enabled=$(compiler_cuda_setting enabled) || {
  echo 'error: simple.sdn requires one compiler_backends.cuda.enabled value' >&2; exit 1;
}
cuda_placement=$(compiler_cuda_setting placement) || {
  echo 'error: simple.sdn requires one compiler_backends.cuda.placement value' >&2; exit 1;
}
case "${cuda_enabled}:${cuda_placement}" in
  true:static) cuda_mode=static ;;
  true:dynamic) cuda_mode=dynamic ;;
  false:static|false:dynamic) cuda_mode=disabled ;;
  *) echo 'error: CUDA enabled must be true|false and placement static|dynamic' >&2; exit 1 ;;
esac
case "${cuda_mode}" in
  static) cuda_composition_source_root=src ;;
  dynamic|disabled) cuda_composition_source_root="src/compositions/cuda_${cuda_mode}" ;;
  *) echo 'error: unsupported CUDA composition mode' >&2; exit 1 ;;
esac
cuda_composition_template="${repo_root}/${cuda_composition_source_root}/plugins/backend_registry/selected_cuda_backend.spl"
[ -f "${cuda_composition_template}" ] && [ ! -L "${cuda_composition_template}" ] || {
  echo 'error: selected CUDA template must be a regular checkout source' >&2; exit 1;
}
cuda_manifest_sha256=$(bootstrap_stage3_hash_file "${compiler_backend_manifest}") || exit 1
cuda_template_sha256=$(bootstrap_stage3_hash_file "${cuda_composition_template}") || exit 1
cuda_composition_root="${output_dir}/compositions/cuda-${cuda_manifest_sha256}-${cuda_template_sha256}"
cuda_composition_file="${cuda_composition_root}/plugins/backend_registry/selected_cuda_backend.spl"
mkdir -p "${cuda_composition_root}/plugins/backend_registry"
if [ ! -f "${cuda_composition_file}" ]; then
  cp "${cuda_composition_template}" "${cuda_composition_file}"
fi
[ -f "${cuda_composition_file}" ] && [ ! -L "${cuda_composition_file}" ] &&
  [ "$(bootstrap_stage3_hash_file "${cuda_composition_file}")" = "${cuda_template_sha256}" ] || {
  echo 'error: selected CUDA composition content differs from its identity' >&2; exit 1;
}
# BUG-SCV-BOOTSTRAP-COMPOSITION-SCOPE-20261011: SCV inventory families own
# committed source records, not ignored generated build roots. Retain the
# generated identity/evidence above, but compile its exact canonical bytes.
# This also lets an admitted older producer build the pure-Simple alias fix.
cuda_source_root=$(bootstrap_checkout_source_root "src/compositions/cuda_${cuda_mode}") || exit 1
cuda_source_file="${repo_root}/${cuda_source_root}/plugins/backend_registry/selected_cuda_backend.spl"
[ -f "${cuda_source_file}" ] && [ ! -L "${cuda_source_file}" ] &&
  [ "$(bootstrap_stage3_hash_file "${cuda_source_file}")" = "${cuda_template_sha256}" ] &&
  [ "$(bootstrap_stage3_hash_file "${compiler_backend_manifest}")" = "${cuda_manifest_sha256}" ] || {
  echo 'error: canonical CUDA composition differs from selected manifest/template identity' >&2; exit 1;
}
bootstrap_cuda_source_snapshot_require() {
  # Bind selection to the captured source authority, not a later live reread.
  # The existing before/after drift gates protect the remainder of the build.
  bootstrap_cuda_template_relative="src/compositions/cuda_${cuda_mode}/plugins/backend_registry/selected_cuda_backend.spl"
  if [ "${cuda_mode}" = static ]; then
    bootstrap_cuda_template_relative=src/plugins/backend_registry/selected_cuda_backend.spl
  fi
  perl -e '
    use strict; use warnings;
    my ($snapshot, $manifest_sha, $template_sha, $mode, $template) = @ARGV;
    my %expected = (
      "src/compiler/simple.sdn" => $manifest_sha,
      "src/compositions/cuda_$mode/plugins/backend_registry/selected_cuda_backend.spl" => $template_sha,
      $template => $template_sha,
    );
    my %seen;
    open my $in, "<", $snapshot or die "CUDA source authority snapshot unreadable\n";
    while (my $line = <$in>) {
      next unless $line =~ /^file-hex:(\d+):([0-9a-f]+):[01]:([0-9a-f]{64})$/;
      my ($length, $hex, $sha) = ($1, $2, $3);
      my $path = pack("H*", $hex);
      next unless exists $expected{$path};
      length($path) == $length && $sha eq $expected{$path} && !$seen{$path}++
        or die "CUDA source authority snapshot identity mismatch\n";
    }
    close $in or die "CUDA source authority snapshot read failed\n";
    keys(%seen) == keys(%expected) or die "CUDA source authority snapshot member missing\n";
  ' "$1" "${cuda_manifest_sha256}" "${cuda_template_sha256}" "${cuda_mode}" \
    "${bootstrap_cuda_template_relative}"
}
case "${SIMPLE_KERNEL_K1_POLICY:-unselected}" in
  llvm-cranelift)
    k1_composition_root="${repo_root}/src/compositions/kernel_llvm_cranelift"
    ;;
  llvm)
    k1_composition_root="${repo_root}/src/compositions/kernel_llvm"
    ;;
  unselected|'')
    echo "error: SIMPLE_KERNEL_K1_POLICY must be set (llvm-cranelift = canonical combined kernel; llvm = LLVM-only kernel with no Cranelift link)" >&2
    exit 1
    ;;
  *)
    echo "error: unknown SIMPLE_KERNEL_K1_POLICY '${SIMPLE_KERNEL_K1_POLICY}'" >&2
    exit 1
    ;;
esac
export SIMPLE_KERNEL_K1_POLICY
# The stage-3 K1 composition receipt gate (write-k1-composition-receipt.shs)
# parses `phase1:load_sources:closure:scan path=... imports=N content_len=N`
# traces out of the stage2/stage3 native-build logs. Stage 2 runs the Rust
# seed, which has no log_phase instrumentation and cannot emit those lines;
# the receipt gate falls back to transcript-level source binding for Stage 2
# and keeps content-level closure verification for Stage 3.
k1_composition_source_root=${k1_composition_root#"${repo_root}/"}
k1_composition_source_args="--source ${k1_composition_source_root}"
k1_composition_file="${k1_composition_root}/compiler/driver/bootstrap_k1_selected.spl"
[ -f "${k1_composition_file}" ] && [ ! -L "${k1_composition_file}" ] || {
  echo "error: selected K1 composition is missing or a symlink: ${k1_composition_file}" >&2
  exit 1
}
k1_composition_sha256_before=$(bootstrap_stage3_hash_file "${k1_composition_file}") || {
  echo "error: failed to hash selected K1 composition" >&2
  exit 1
}
SIMPLE_K1_COMPOSITION_SHA256_BEFORE=${k1_composition_sha256_before}
export SIMPLE_K1_COMPOSITION_SHA256_BEFORE

. "${bootstrap_entry_dir}/bootstrap-jobs.shs"
. "${bootstrap_entry_dir}/bootstrap-build-jobs-policy.shs"
bootstrap_select_jobs "${jobs}" "${bootstrap_early_repo_root}/config/bootstrap.sdn" || exit 1
bootstrap_startup_jobs_apply_policy "${jobs_memory_policy}" "${cli_jobs}" || exit 1

echo "Native build jobs: ${jobs} (host CPUs: ${host_cpus}, source: ${job_source}, requested: ${jobs_requested}, resolved: ${jobs_resolved}, policy: ${jobs_memory_policy}, reason: ${jobs_memory_reason}, available KiB: ${jobs_available_kib}, worker MiB: ${jobs_worker_mem_mib}; RSS limits independent)"
echo "Bootstrap execution profile: ${execution_profile} (self-host jobs: ${selfhost_jobs})"
# Resolve the process-tree RSS cap for this worker count NOW. An over-ceiling
# SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB used to survive the seed build and
# the whole preflight (625 s measured) and then fail Stage 2 with no reason at
# all. The Stage 2/3 runner re-resolves from the command's own --threads; this
# is the same policy asked early, so a refusal costs seconds and says why.
. "${bootstrap_entry_dir}/lib/tree-rss-policy.shs"
if bootstrap_tree_rss_resolve "${jobs}" "${bootstrap_early_repo_root}"; then
  echo "Process-tree RSS policy: ${bootstrap_tree_rss_summary}"
else
  echo "error: ${bootstrap_tree_rss_refusal}" >&2
  bootstrap_abort_reason=tree-rss-cap-refused
  exit 2
fi
{
  echo schema=simple-bootstrap-selected-jobs-v1
  echo host_cpus="${host_cpus}"
  echo jobs="${jobs}"
  echo selfhost_jobs="${selfhost_jobs}"
  echo source="${job_source}"
  bootstrap_startup_jobs_receipt_fields
} >"${output_dir}/selected-build-jobs.env"

native_cache_dir="${output_dir}/native_cache"

# Compatible caches persist. Module content/dependency keys select individual
# misses; producer/runtime/tool/options/source-root identity is immutable.
native_cache_base_dir="${native_cache_dir}"
bootstrap_cache_action() {
  bootstrap_selected_action=reuse
  [ "${fresh_cache}" -eq 0 ] || bootstrap_selected_action=clean
  [ "${execution_profile}" != clean-release ] || bootstrap_selected_action=clean
  case ",${invalidate_cache_scope}," in *",$1,"*) bootstrap_selected_action=invalidate ;; esac
}
bootstrap_cache_context_payload() {
  case "$1" in stage2|stage3) cache_domain=stripped ;; *) cache_domain=inherited ;; esac
  cache_options_payload=$(bootstrap_cache_release_options_v1 "$cache_domain" \
    "${bootstrap_link_library_path:-}" "${bootstrap_link_compat_sha256:-absent}") || return 1
  case "$1" in
    stage2)
      cache_persistence_payload=$(bootstrap_cache_persistence_policy) || return 1
      cache_options_payload="${cache_options_payload}
${cache_persistence_payload}"
      ;;
    stage3)
      cache_assurance_payload=$(bootstrap_cache_persistence_policy) || return 1
      cache_admission_payload=$(bootstrap_cache_abi_admission_options \
        "${stage2_admission_receipt_absolute}" "${simple_abi_policy}") || return 1
      cache_options_payload="${cache_options_payload}
${cache_assurance_payload}
${cache_admission_payload}"
      ;;
    stage4*|stage5*)
      if [ "$1" = stage4 ] || [ "$1" = stage4-debug ]; then
        cache_environment_payload=$(bootstrap_cache_native_environment "${repo_root}" \
          "SIMPLE_BINARY=$(absolute_path "${cache_producer}")" "SIMPLE_CACHE_SCOPE=$1" \
          SIMPLE_BOOTSTRAP=1 SIMPLE_BOOTSTRAP_STAGE4=1 \
          "SIMPLE_BOOTSTRAP_LOW_MEMORY=${NATIVE_LOW_MEMORY}" SIMPLE_NATIVE_ARENA_DECLS=1 \
          "SIMPLE_NATIVE_BUILD_TARGET=${PLATFORM}" "SIMPLE_NATIVE_BUILD_THREADS=${selfhost_jobs}" \
          "SIMPLE_NATIVE_BUILD_CACHE_DIR=${native_cache_dir}" "SIMPLE_RUNTIME_PATH=${stage_runtime_absolute}" \
          "SIMPLE_FRONTEND_CACHE=${stage4_frontend_cache:?}" "SIMPLE_FRONTEND_CACHE_DIR=${native_cache_dir}/frontend" \
          SIMPLE_HIR_CACHE=1 "SIMPLE_HIR_CACHE_DIR=${native_cache_dir}/hir" \
          SIMPLE_PACKAGE_INDEX_COLD_INIT=1 SIMPLE_NO_STUB_FALLBACK=1) || return 1
        if [ "$1" = stage4-debug ]; then
          cache_environment_payload="${cache_environment_payload}
STAGE4_BUILD_LANE=debug-xray"
        fi
      elif [ "$1" = stage4b-ui-backend ]; then
        cache_environment_payload=$(bootstrap_cache_native_environment "${repo_root}" \
          "SIMPLE_BINARY=$(absolute_path "${cache_producer}")" \
          "SIMPLE_CACHE_SCOPE=$1" "SIMPLE_RUNTIME_PATH=${stage_runtime_absolute}" \
          SIMPLE_FRONTEND_CACHE=1 "SIMPLE_FRONTEND_CACHE_DIR=${native_cache_dir}/frontend" \
          SIMPLE_HIR_CACHE=1 "SIMPLE_HIR_CACHE_DIR=${native_cache_dir}/hir") || return 1
        cache_environment_payload="${cache_environment_payload}
SIMPLE_STUB_MISSING_RT=1"
      else
        cache_environment_payload=$(bootstrap_cache_native_environment "${repo_root}" \
          "SIMPLE_BINARY=$(absolute_path "${cache_producer}")" \
          "SIMPLE_CACHE_SCOPE=$1" "SIMPLE_RUNTIME_PATH=${stage_runtime_absolute}" \
          SIMPLE_FRONTEND_CACHE=1 "SIMPLE_FRONTEND_CACHE_DIR=${native_cache_dir}/frontend" \
          SIMPLE_HIR_CACHE=1 "SIMPLE_HIR_CACHE_DIR=${native_cache_dir}/hir" \
          SIMPLE_NO_STUB_FALLBACK=1) || return 1
      fi
      cache_options_payload="${cache_options_payload}
${cache_environment_payload}"
      ;;
  esac
  cache_context_base=${2:-}
  cache_source_snapshot=${stage3_source_before}
  cache_runtime_snapshot=${runtime_admitted_snapshot}
  cache_tool_snapshot=${tool_authority_before}
  if [ -n "${cache_context_base}" ]; then
    cache_source_snapshot=${cache_context_base}/source-inputs-before.txt
    cache_runtime_snapshot=${cache_context_base}/runtime-admitted.txt
    cache_tool_snapshot=${cache_context_base}/tool-authority-before.txt
  fi
  # Stage 2 under the Rust seed: the lane is NOT keyed by the whole-tree
  # source digest (it changed at every new tip and forced cold rebuilds).
  # The seed's per-module keys decide reuse; a parent override (non-seed
  # producer) keeps the fail-closed whole-source identity.
  if [ "$1" = stage2 ] && [ -z "${bootstrap_stage2_parent_override}" ]; then
    cache_source_snapshot="${log_dir}/stage2-content-keyed-source.txt"
    bootstrap_cache_content_keyed_source "${cache_source_snapshot}" stage2 || return 1
  fi
  cache_input_payload=$(bootstrap_cache_phase_inputs "${repo_root}" "${PLATFORM}" "${backend}" \
    "${cache_build_mode:-${bootstrap_mode}}" "${cache_source_snapshot}" \
    "${cache_runtime_snapshot}" "${cache_tool_snapshot}" "${cache_options_payload}") || return 1
  printf '%s\n' "${cache_input_payload}"
}
bootstrap_cache_context_hash() {
  cache_hash_payload=$(bootstrap_cache_context_payload "$@") || return 1
  printf '%s\n' "${cache_hash_payload}" | hash_stream
}
bootstrap_prepare_phase_cache() {
  bootstrap_cache_action "$2"
  if [ "$2" = stage2 ] && [ -n "${refresh_stage2_source_cache}" ]; then
    [ "${bootstrap_selected_action}" = reuse ] && [ -z "${bootstrap_stage2_parent_override}" ] &&
      [ "${stop_after_stage2}" -eq 1 ] && [ "${full_bootstrap}" -eq 1 ] || {
      echo 'error: source refresh requires Rust full-bootstrap Stage2-only, without clean/invalidate' >&2; exit 64;
    }
    # This reviewed owner folds full module source with unconditional global
    # structural dependencies, including imported method defaults. The reviewed
    # target-selection update also binds the effective compilation target.
    # Unknown implementations fail closed; producer identity is still exact.
    [ "$(hash_file "${repo_root}/src/compiler_rust/compiler/src/pipeline/native_project/mod.rs")" = \
      5e566362d85041b93f3ae9a8e11733f099adfdebc3dd04172c7b7aafc9cb7f37 ] &&
      [ "$(hash_file "$4")" = "$(hash_file "${seed_bin}")" ] || {
      echo 'error: source refresh rejected: unsupported Rust dependency-key owner/producer' >&2; exit 64;
    }
    bootstrap_cache_new_path_validate "${refresh_stage2_source_cache}" || {
      echo 'error: source refresh predecessor path must be canonical and must not be a symlink' >&2
      exit 64
    }
    cache_refresh_records="${log_dir}/cache-source-transitions"
    bootstrap_cache_new_path_validate "$(absolute_path "${cache_refresh_records}")" || exit 64
    mkdir -p "${cache_refresh_records}" || exit 1
    cache_refresh_record="$(absolute_path "${cache_refresh_records}")/stage2-$(date -u '+%Y%m%dT%H%M%S')-$$"
    bootstrap_cache_refresh_source "$(absolute_path "$1")" "$(absolute_path "$3")" \
      "$2" "$(hash_file "$4")" "$(bootstrap_cache_context_hash "$2" "${refresh_stage2_source_cache}")" \
      "$(bootstrap_cache_context_hash "$2")" "$5" "${refresh_stage2_source_cache}" \
      "${stage3_provenance_dir}" "${cache_refresh_record}" || exit 1
  else
    bootstrap_cache_prepare "$(absolute_path "$1")" "$(absolute_path "$3")" \
      "$2" "$(hash_file "$4")" "$(bootstrap_cache_context_hash "$2")" "$5" \
      "${bootstrap_selected_action}" || exit 1
  fi
  SIMPLE_CACHE_SCOPE=$2
  export SIMPLE_CACHE_SCOPE
  bootstrap_cache_enable_persistence "$(absolute_path "$3")" || exit 1
}
prepare_native_cache() {
  label=$1
  cache_producer=$2 cache_entry=$3
  cache_build_mode=${bootstrap_mode}
  [ "${label}" != stage4 ] && [ "${label}" != stage4-debug ] || cache_build_mode=one-binary
  # Each entry and exact producer receives a separate writable object/frontend
  # namespace. Previous producers remain available for explicit manual clean.
  producer_sha=$(hash_file "${cache_producer}") || exit 1
  native_cache_dir="${native_cache_base_dir}/${label}/${producer_sha}/${cache_entry}"
  bootstrap_prepare_phase_cache "${native_cache_base_dir}" "${label}" \
    "${native_cache_dir}" "${cache_producer}" "${cache_entry}"
  echo "  ${label}: ${bootstrap_selected_action} native cache (producer ${producer_sha})"
}
bootstrap_cache_stage4_context() {
  stage_runtime_absolute=$(bootstrap_stage3_physical_directory \
    "${bootstrap_runtime_authority_path:?Stage 4 runtime authority is required}") || return 1
  bootstrap_runtime_authority_path=${stage_runtime_absolute}
  SIMPLE_RUNTIME_PATH=${stage_runtime_absolute}
  export SIMPLE_RUNTIME_PATH
  # Resume-only and CLI-managed staged branches need their own current
  # snapshots. Normal staged runs reuse the already checked source/runtime.
  if [ -n "${stage3_source_before:-}" ] && [ -f "${stage3_source_before}" ] &&
    [ -n "${runtime_admitted_snapshot:-}" ] && [ -f "${runtime_admitted_snapshot}" ] &&
    [ -n "${tool_authority_before:-}" ] && [ -f "${tool_authority_before}" ]; then
    bootstrap_cuda_source_snapshot_require "${stage3_source_before}"
    return $?
  fi
  cache_context_dir="${output_dir}/cache-context-${PLATFORM}/attempt-$(date -u '+%Y%m%dT%H%M%S')-$$"
  mkdir -p "${cache_context_dir}" || return 1
  stage3_source_before="${cache_context_dir}/source.txt"
  runtime_admitted_snapshot="${cache_context_dir}/runtime.txt"
  tool_authority_before="${cache_context_dir}/tools.txt"
  bootstrap_stage3_source_snapshot "${stage3_source_before}" "${repo_root}" &&
    bootstrap_cuda_source_snapshot_require "${stage3_source_before}" &&
    bootstrap_stage3_directory_snapshot "${runtime_admitted_snapshot}" "${stage_runtime_absolute}" &&
    bootstrap_stage3_tool_authority_snapshot "${tool_authority_before}" "${PATH}" "${repo_root}"
}
bootstrap_stage3_archive_prior_evidence() (
  bsape_path=$1
  bsape_generation=$2
  if [ ! -e "${bsape_path}" ] && [ ! -L "${bsape_path}" ]; then
    return 0
  fi
  case "${bsape_generation}" in
    ''|*/*) echo "error: invalid Stage 3 evidence generation" >&2; return 1 ;;
  esac
  if [ -L "${bsape_path}" ] || [ ! -f "${bsape_path}" ]; then
    echo "error: refusing non-regular prior Stage 3 evidence: ${bsape_path}" >&2
    return 1
  fi
  bsape_archive="${bsape_path}.prior-to-${bsape_generation}"
  if [ -e "${bsape_archive}" ] || [ -L "${bsape_archive}" ]; then
    echo "error: Stage 3 evidence archive already exists: ${bsape_archive}" >&2
    return 1
  fi
  mv "${bsape_path}" "${bsape_archive}" || {
    echo "error: could not archive prior Stage 3 evidence: ${bsape_path}" >&2
    return 1
  }
  printf '%s  %s\n' "$(hash_file "${bsape_archive}")" "${bsape_archive##*/}" > "${bsape_archive}.sha256" || return 1
  chmod a-w "${bsape_archive}" "${bsape_archive}.sha256"
  echo "  Stage 3 evidence: archived prior ${bsape_path}"
)

# Stage 3 evidence is run-scoped even though its canonical filenames are
# stable. A reused output may therefore contain a complete prior run. Preserve
# that evidence with a same-directory atomic rename before applying the fresh
# run's nonexistence gate; caches and every other provenance input stay intact.
bootstrap_stage3_archive_prior_evidence() (
  bsape_path=$1
  bsape_generation=$2
  if [ ! -e "${bsape_path}" ] && [ ! -L "${bsape_path}" ]; then
    return 0
  fi
  case "${bsape_generation}" in
    ''|*/*) echo "error: invalid Stage 3 evidence generation" >&2; return 1 ;;
  esac
  if [ -L "${bsape_path}" ] || [ ! -f "${bsape_path}" ]; then
    echo "error: refusing non-regular prior Stage 3 evidence: ${bsape_path}" >&2
    return 1
  fi
  bsape_archive="${bsape_path}.prior-to-${bsape_generation}"
  if [ -e "${bsape_archive}" ] || [ -L "${bsape_archive}" ]; then
    echo "error: Stage 3 evidence archive already exists: ${bsape_archive}" >&2
    return 1
  fi
  mv "${bsape_path}" "${bsape_archive}" || {
    echo "error: could not archive prior Stage 3 evidence: ${bsape_path}" >&2
    return 1
  }
  printf '%s  %s\n' "$(hash_file "${bsape_archive}")" "${bsape_archive##*/}" > "${bsape_archive}.sha256" || return 1
  chmod a-w "${bsape_archive}" "${bsape_archive}.sha256"
  echo "  Stage 3 evidence: archived prior ${bsape_path}"
)

# A reused output root can contain hash-bound sanity evidence from an earlier
# run. The bounded collector correctly refuses to overwrite those leaves.
#
# Preserving that evidence is the requirement; REFUSING THE RUN never was. The
# old behaviour failed with "use a new output root with a cache clone", which
# is the heaviest possible remedy: it discards a warm native cache (tens of
# minutes on this host) to protect log files that a rename preserves just as
# well. Every failing-then-retried bootstrap paid that, and in practice the
# operator archived the leaves by hand and re-ran -- so the guard was not
# preventing anything, only making the fix manual and undocumented.
#
# The leaves are now MOVED into a timestamped sibling directory before the run
# proceeds. Nothing is overwritten and nothing is deleted, so the invariant the
# guard exists for is intact and strictly more evidence survives than under a
# fresh output root. The run is still refused, loudly, if a leaf cannot be
# moved -- an unmovable leaf means something else holds it, and proceeding
# would be the overwrite this guard forbids.
bootstrap_stage2_sanity_output_preflight() (
  bssop_base=$1
  [ -n "${bssop_base}" ] || return 0
  bssop_parent=$(dirname "${bssop_base}")
  bssop_leaf=$(basename "${bssop_base}")
  # Include every bounded substep and unfinished temporary log. A fixed list
  # silently misses new substeps and lets an old receipt collide after a run.
  set -- "${bssop_base}" "${bssop_base}".* "${bssop_parent}/.${bssop_leaf}".*.tmp.*
  bssop_count=0
  for bssop_prior do
    [ -e "${bssop_prior}" ] || [ -L "${bssop_prior}" ] || continue
    if [ -L "${bssop_prior}" ]; then
      echo "stage2-sanity-error: linked prior evidence: ${bssop_prior}" >&2
      return 1
    fi
    case "${bssop_prior}" in
      "${bssop_base}".superseded-*) [ ! -d "${bssop_prior}" ] || continue ;;
    esac
    if [ ! -f "${bssop_prior}" ]; then
      echo "stage2-sanity-error: non-file prior evidence: ${bssop_prior}" >&2
      return 1
    fi
    bssop_count=$((bssop_count + 1))
  done
  [ "${bssop_count}" -gt 0 ] || return 0
  bssop_archive=${bssop_base}.superseded-$(date -u '+%Y%m%dT%H%M%S')-$$
  if ! mkdir "${bssop_archive}"; then
    echo "stage2-sanity-error: prior evidence archive collision: ${bssop_archive}" >&2
    return 1
  fi
  for bssop_prior do
    [ -e "${bssop_prior}" ] || [ -L "${bssop_prior}" ] || continue
    case "${bssop_prior}" in
      "${bssop_base}".superseded-*) [ ! -d "${bssop_prior}" ] || continue ;;
    esac
    bssop_target=${bssop_archive}/$(basename "${bssop_prior}")
    if [ -L "${bssop_prior}" ] || [ ! -f "${bssop_prior}" ] ||
       [ -e "${bssop_target}" ] || [ -L "${bssop_target}" ] ||
       ! mv "${bssop_prior}" "${bssop_target}"; then
      echo "stage2-sanity-error: cannot archive prior evidence: ${bssop_prior}" >&2
      return 1
    fi
  done
  echo "stage2 sanity: archived ${bssop_count} prior evidence leaf(s) to ${bssop_archive}" >&2
)

# A timed-out Rust native-build leaves every already-published object in its
# producer-scoped cache.  Retry only the one unambiguous recovery case while
# the exact same seed process lineage and cache scope are still available.
# Re-entering the whole bootstrap would rebuild the seed, change the producer
# fingerprint, and strand those valid objects in the prior scope.
bootstrap_stage2_single_timeout_cache_retry_eligible() {
  bsscre_log=$1
  [ -f "${bsscre_log}" ] && [ ! -L "${bsscre_log}" ] || return 1
  awk '
    /^FAILED FILES \([1-9][0-9]*\):$/ {
      failed_headers++
      declared_failures = $0
      sub(/^FAILED FILES \(/, "", declared_failures)
      sub(/\):$/, "", declared_failures)
    }
    /^  - .* => .*: timeout \([0-9]+s\)$/ { timeout_rows++ }
    /^  - .* => .*: NOT_ATTEMPTED: previous native worker timed out; refusing replacement admission$/ {
      deferred_rows++
    }
    /^  - .* => / { failure_rows++ }
    /^Build failed: native-build aborted: [1-9][0-9]* file\(s\) failed to compile$/ {
      failed_summaries++
      summarized_failures = $0
      sub(/^Build failed: native-build aborted: /, "", summarized_failures)
      sub(/ file\(s\) failed to compile$/, "", summarized_failures)
    }
    END {
      exit !(failed_headers == 1 && timeout_rows == 1 &&
             failure_rows == 1 + deferred_rows && failed_summaries == 1 &&
             declared_failures == failure_rows && summarized_failures == failure_rows)
    }
  ' "${bsscre_log}"
}

. "${repo_root}/scripts/bootstrap/bootstrap-logged-process.shs"

run_logged() {
  label=$1
  shift
  log_file="${log_dir}/${label}.log"
  bootstrap_stage3_archive_prior_evidence "${log_file}" \
    "attempt-$(date -u '+%Y%m%dT%H%M%S')-$$" || exit 1
  {
    echo "[$(date -u '+%Y-%m-%dT%H:%M:%SZ')] ${label}"
    echo "cwd: $(pwd)"
    echo "command: $*"
    echo ""
  } >"${log_file}"

  set +e
  case "${os:-}:${label}" in
    windows:rust-seed-build|windows:rust-native-all-build|windows:rust-runtime-nolto-build|windows:rust-compiler-backfill-build)
      bootstrap_logged_windows_cargo "${repo_root}" "${log_file}" "$@" >>"${log_file}" 2>&1
      ;;
    *) "$@" >>"${log_file}" 2>&1 ;;
  esac
  status=$?
  set -e

  echo "  ${label} log: ${log_file}"
  bootstrap_cache_report_log "${log_file}"
  if [ "${status}" -ne 0 ]; then
    echo "error: ${label} failed with exit ${status}" >&2
    if [ "${status}" -ge 128 ]; then
      signal=$((${status} - 128))
      echo "error: ${label} terminated by signal ${signal}" >&2
    fi
    echo "error: see log ${log_file}" >&2
    exit "${status}"
  fi
}

CANDIDATE_FRONTEND_ROOT=${repo_root}
COMPILER_PROBE_TIMEOUT_SECONDS=${COMPILER_PROBE_TIMEOUT_SECONDS:-5}
COMPILER_BUILD_TIMEOUT_SECONDS=${COMPILER_BUILD_TIMEOUT_SECONDS:-180}
COMPILER_EXEC_TIMEOUT_SECONDS=${COMPILER_EXEC_TIMEOUT_SECONDS:-5}
NATIVE_FILE_TIMEOUT_SECONDS=${SIMPLE_NATIVE_FILE_TIMEOUT:-300}   # per-file native-build cap; 0 = wait for completion
NATIVE_LOW_MEMORY=${SIMPLE_NATIVE_LOW_MEMORY:-0}   # Explicit opt-in; default uses selected parallel workers.
COMPILER_CHECK_KILL_GRACE_SECONDS=${COMPILER_CHECK_KILL_GRACE_SECONDS:-1}
. "${repo_root}/scripts/check/cert/redeploy_gate/candidate_frontend_admission.shs"

# bootstrap_sanity_failure_is_reserve_refusal LOG -> 0 when every diagnostic
# in the sanity failure log is the compiler's transient memory-reserve
# refusal ("build refused: ... below the ... reserve"), i.e. the candidate
# never ran. A 24 GiB host idles near the 12 GiB reserve while other lanes
# run, so one refusal used to discard an hour-long Stage 2 build.
bootstrap_sanity_failure_is_reserve_refusal() {
  [ -s "$1" ] || return 1
  grep -q 'build refused: .* below the .* reserve' "$1" || return 1
  ! grep -v -e 'build refused: .* below the .* reserve' \
    -e '^candidate_frontend_smoke: .* failed (raw rc=3)$' -e '^[[:space:]]*$' "$1" | grep -q .
}

# Runs bootstrap_stage_sanity; on a pure reserve refusal waits for headroom
# and retries (SIMPLE_BOOTSTRAP_SANITY_RESERVE_RETRIES, default 6, every
# SIMPLE_BOOTSTRAP_SANITY_RESERVE_WAIT_SECONDS, default 300). The reserve is
# never lowered; any other failure is returned at once.
bootstrap_stage2_sanity_reserve_retry() {
  bssr_left=${SIMPLE_BOOTSTRAP_SANITY_RESERVE_RETRIES:-6}
  bssr_wait=${SIMPLE_BOOTSTRAP_SANITY_RESERVE_WAIT_SECONDS:-300}
  while :; do
    bssr_status=0
    bootstrap_stage_sanity "$@" || bssr_status=$?
    [ "$bssr_status" -ne 0 ] || return 0
    [ "$bssr_left" -gt 0 ] && bootstrap_sanity_failure_is_reserve_refusal "$2.frontend-failure.log" || return "$bssr_status"
    bssr_left=$((bssr_left - 1))
    echo "  Stage 2 sanity: build refused below the memory reserve (candidate never ran); waiting ${bssr_wait}s for headroom, ${bssr_left} retr(ies) left" >&2
    sleep "$bssr_wait"
  done
}

# Print up to SIMPLE_BOOTSTRAP_ADMISSION_DIFF_MAX (default 5) source paths
# whose snapshot record differs between two source-inputs snapshots
# (file-hex:<len>:<hex path>:<exec>:<sha256> records, one per path). A Stage 2
# admission refusal used to say only THAT a snapshot differed; naming a few
# paths turns the 3-run investigations of doc/08_tracking/bug/
# bootstrap_stage2_admission_refused_by_concurrent_source_edits_2026-09-05.md
# into a one-line read.
bootstrap_stage2_source_snapshot_diff_paths() {
  [ "$#" -eq 2 ] || return 2
  [ -f "$1" ] && [ -f "$2" ] || return 2
  SNAP_DIFF_BEFORE=$1 SNAP_DIFF_AFTER=$2 SNAP_DIFF_MAX=${SIMPLE_BOOTSTRAP_ADMISSION_DIFF_MAX:-5} perl -e '
    my ($before, $after) = @ENV{qw(SNAP_DIFF_BEFORE SNAP_DIFF_AFTER)};
    my (%before_records, %after_records);
    my $record_path = sub {
        my ($kind, $field1, $field2) = split /:/, $_[0], 4;
        return undef unless defined $kind;
        # file-hex records carry a path-length field first; link-* records
        # put the relative path hex in the second field.
        my $path_hex = $kind eq "file-hex" ? $field2 : $field1;
        return undef unless defined $path_hex;
        return pack "H*", $path_hex;
    };
    open my $bf, "<", $before or exit 2;
    while (my $line = <$bf>) {
        chomp $line;
        my $path = $record_path->($line);
        next unless defined $path;
        $before_records{$path} = $line;
    }
    close $bf;
    open my $af, "<", $after or exit 2;
    while (my $line = <$af>) {
        chomp $line;
        my $path = $record_path->($line);
        next unless defined $path;
        $after_records{$path} = $line;
    }
    close $af;
    my %diff;
    for my $path (keys %before_records) {
        $diff{$path} = 1
            if !exists $after_records{$path}
            || $after_records{$path} ne $before_records{$path};
    }
    for my $path (keys %after_records) {
        $diff{$path} = 1 if !exists $before_records{$path};
    }
    my $left = $ENV{SNAP_DIFF_MAX};
    for my $path (sort keys %diff) {
        last if $left <= 0;
        print "$path\n";
        $left--;
    }
  '
}

bootstrap_stage_sanity() (
  candidate=$1
  evidence_path=${2:-}
  sanity_home=$3
  sanity_tmpdir=$4
  sanity_path=$5
  # Captured BEFORE the environment scrub below, which unsets everything.
  sanity_repo_root=${repo_root}
  # Also captured before the scrub, same reasoning as sanity_repo_root: on
  # Windows this function used to hand the candidate a Windows-ABI-less,
  # toolchain-less environment, which silently changed WHICH compiler got
  # invoked and whether it could find anything once invoked.
  #
  # SIMPLE_WINDOWS_ABI/SIMPLE_LINKER_FLAVOR: without these,
  # Target::linker_flavor() (common/src/target.rs) falls back to an MSYSTEM
  # heuristic, which is always set under Git Bash -- so a requested
  # --target x86_64-pc-windows-msvc build silently ran GNU flavor and invoked
  # the wrong main-stub C driver. This is the exact "bootstrap_windows_abi_env" fix
  # already applied to the stage2/stage3 native-build invocations (see that
  # variable's own comment above) but never wired into this sanity check.
  # INCLUDE/LIB/LIBPATH: required for cl.exe/clang-cl to find MSVC headers and
  # import libraries at all.
  # SystemRoot/SystemDrive/ProgramData: MSYS/Git Bash exports these in UPPER
  # CASE (SYSTEMROOT/SYSTEMDRIVE/PROGRAMDATA); a native cmd shell's mixed-case
  # spellings are absent, so falling back only to the mixed-case name captures
  # empty. SystemDrive is required for link.exe to resolve drive-rooted LIB
  # entries (bisected 2026-08-24: its absence alone produces
  # LNK1181 'cannot open input file kernel32.lib' even with LIB correct).
  # TEMP/TMP: native (non-MSYS) Windows toolchain binaries resolve their own
  # scratch directory via the Win32 TEMP/TMP
  # environment variables, not the POSIX TMPDIR this function sets below. With
  # both unset, GetTempPath falls back to the Windows install directory, which
  # is not writable without elevation: "Cannot create temporary file in
  # C:\WINDOWS\: Permission denied" -- measured 2026-08-31, the actual cause
  # behind a frontend-smoke failure that used to report no diagnostic text at
  # all (see the frontend_log preservation added just above this function).
  sanity_windows_abi=${SIMPLE_WINDOWS_ABI:-}
  sanity_linker_flavor=${SIMPLE_LINKER_FLAVOR:-}
  # Captured before the scrub, like INCLUDE/LIB below. The backend resolves
  # llc through _env_tool_dirs, which reads these two BEFORE any PATH lookup.
  # Without them the sanity child saw env_dirs=0 (measured), fell through to a
  # shell `where llc`, and the LLVM object stage returned "llc not found" --
  # surfacing only as "backend object-path status 1".
  sanity_llvm_bin=${SIMPLE_LLVM_BIN:-}
  sanity_llvm_prefix=${LLVM_SYS_231_PREFIX:-}
  sanity_include=${INCLUDE:-}
  sanity_lib=${LIB:-}
  sanity_libpath=${LIBPATH:-}
  sanity_system_root=${SystemRoot:-${SYSTEMROOT:-${WINDIR:-${windir:-}}}}
  sanity_system_drive=${SystemDrive:-${SYSTEMDRIVE:-}}
  sanity_program_data=${ProgramData:-${PROGRAMDATA:-}}
  sanity_os_identifier=${OS:-}
  sanity_win_temp=${TEMP:-${TMP:-}}
  sanity_cc=${CC:-}
  sanity_cxx=${CXX:-}
  # Lane-private runtime object cache (runtime_compiler.spl). The scrub below
  # removes LOCALAPPDATA as well, so without this the candidate compiles all
  # runtime C serially on every hello-world build (38.7s of a 63.5s stage2
  # hello-world, measured 2026-10-10). The caller names the directory; entries
  # are keyed by compiler digest, preprocessed TU and flags, so reuse is exact.
  sanity_rt_obj_cache_dir=${SIMPLE_RT_OBJ_CACHE_DIR:-}
  # Darwin native-action admission fails closed without these two
  # (darwin-deployment-or-sdk-missing); the scrub below would drop them.
  sanity_sdkroot=${SDKROOT:-}
  sanity_deployment_target=${MACOSX_DEPLOYMENT_TARGET:-}
  # The stage2 sanity probes are bounded by COMPILER_BUILD_TIMEOUT_SECONDS
  # (admission script default 180s, sized for native hardware). Capture the
  # caller's value before the scrub so an emulated lane (QEMU TCG FreeBSD,
  # where hello-world-positional scans the whole import graph and exceeds
  # 180s) can raise it; without this the scrub always restored the 180s
  # default and the probe timed out with raw_status=124.
  # Admission was sourced before this function. Preserve its initialized
  # control family, including exported caller overrides: unset below removes
  # exported shell variables as well as their environment entries. Export all
  # restored controls because Darwin's pinned smoke starts a fresh shell.
  # This supported caller policy must survive the sanity environment scrub.
  # Preserve absence (the compiler owns its default), but never turn a malformed
  # explicit reserve into a silent default or an overflowing i64 conversion.
  sanity_memory_reserve_present=${SIMPLE_BUILD_MEMORY_RESERVE_BYTES+x}
  sanity_memory_reserve=${SIMPLE_BUILD_MEMORY_RESERVE_BYTES-}
  if [ "$sanity_memory_reserve_present" = x ]; then
    case "$sanity_memory_reserve" in ''|0*|*[!0-9]*)
      echo 'bootstrap-sanity-error: phase=resource-validation reason=invalid-build-memory-reserve raw_status=125' >&2
      return 125 ;;
    esac
    # For a 19-digit value starting with 9, compare its 18-digit tail so
    # the shell never has to parse an overflowing signed integer.
    # The compiler converts bytes to KiB. Reject truncation to a zero floor.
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
  sanity_build_timeout=${COMPILER_BUILD_TIMEOUT_SECONDS}
  sanity_exec_timeout=${COMPILER_EXEC_TIMEOUT_SECONDS}
  sanity_scv_prime_timeout=${COMPILER_SCV_PRIME_TIMEOUT_SECONDS}
  # Diagnostic passthrough (bug=stage2_sanity_module_path_naming_probe_segv_2026_10_22):
  # the no-scope HIR trace env must survive the scrub or the instrumented
  # candidate prints nothing during the failing probe.
  sanity_nscope_hir_trace=${SIMPLE_NSCOPE_HIR_TRACE:-}
  # Documented per-invocation route opt-out (SIMPLE_FILE_WORKERS=0 two-pass
  # shards, 1 per-file pool; 6e0e2049000). The scrub dropped it, so the smoke
  # build always took the per-file pool, which on a 24 GiB host refuses even
  # p2_add (needs >= 30 GB free for 2 x 9 GB workers). Only 0|1 survive.
  sanity_allow_phased_debug=${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-}
  case "${SIMPLE_FILE_WORKERS:-}" in
    0)
      if [ "${sanity_allow_phased_debug}" != "1" ]; then
        echo 'bootstrap-sanity-error: phase=resource-validation reason=phased-debug-build-disabled raw_status=125' >&2
        return 125
      fi
      sanity_file_workers=0
      ;;
    1) sanity_file_workers=1 ;;
    *) sanity_file_workers= ;;
  esac
  # Interface-only HIR admits a zero-or-one worker estimate as one serial
  # worker. Preserve that low-memory route with SIMPLE_FILE_WORKERS or the
  # sanity smoke rejects the pool before compiling its fixture.
  case "${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}" in
    0|1) sanity_mir_interface_hir=${SIMPLE_MIR_SHARD_INTERFACE_HIR} ;;
    *) sanity_mir_interface_hir= ;;
  esac
  # Explicit whole-program admission is the supported low-memory hosted-runner
  # route. Preserve it across the same environment scrub as SIMPLE_FILE_WORKERS
  # or candidate_frontend_smoke silently falls back to the >=30 GiB pool route.
  sanity_bootstrap_whole_program_present=${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM+x}
  sanity_bootstrap_whole_program=${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM-}
  if [ "$sanity_bootstrap_whole_program_present" = x ] &&
     [ "$sanity_bootstrap_whole_program" != 1 ]; then
    echo 'bootstrap-sanity-error: phase=resource-validation reason=invalid-bootstrap-whole-program raw_status=125' >&2
    return 125
  fi
  sanity_probe_timeout=${COMPILER_PROBE_TIMEOUT_SECONDS}
  sanity_kill_grace=${COMPILER_CHECK_KILL_GRACE_SECONDS}
  sanity_max_log_bytes=${CANDIDATE_FRONTEND_MAX_LOG_BYTES}
  sanity_frontend_root=${CANDIDATE_FRONTEND_ROOT}
  # SIMPLE_SCV_INVENTORY_COLD_INIT: the first build in a fresh checkout has no
  # compile-event journal; the compiler's own SCV admission then fails closed
  # with "compile-event-journal-missing ... rerun with
  # SIMPLE_SCV_INVENTORY_COLD_INIT=1". That operator escape hatch must survive
  # the scrub below or the documented rerun can never take effect.
  sanity_scv_cold_init=${SIMPLE_SCV_INVENTORY_COLD_INIT:-}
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
  for sanity_env_name in $(env | sed 's/=.*//'); do
    case "${sanity_env_name}" in
      SIMPLE_BOOTSTRAP_SESSION_ID|SIMPLE_BOOTSTRAP_SESSION_EXEC|SIMPLE_BOOTSTRAP_RSS_CAP_MODE) continue ;;
      ''|[0-9]*|*[!A-Za-z0-9_]*) continue ;;
    esac
    unset "${sanity_env_name}"
  done
  HOME=${sanity_home}
  TMPDIR=${sanity_tmpdir}
  PATH=${sanity_path}
  LC_ALL=C
  LANG=C
  export HOME TMPDIR PATH LC_ALL LANG
  if [ -n "${sanity_llvm_bin}" ]; then
    SIMPLE_LLVM_BIN=${sanity_llvm_bin}
    export SIMPLE_LLVM_BIN
  fi
  if [ -n "${sanity_llvm_prefix}" ]; then
    LLVM_SYS_231_PREFIX=${sanity_llvm_prefix}
    export LLVM_SYS_231_PREFIX
  fi
  if [ "$sanity_memory_reserve_present" = x ]; then
    SIMPLE_BUILD_MEMORY_RESERVE_BYTES=${sanity_memory_reserve}
    export SIMPLE_BUILD_MEMORY_RESERVE_BYTES
  fi
  COMPILER_BUILD_TIMEOUT_SECONDS=${sanity_build_timeout}
  COMPILER_EXEC_TIMEOUT_SECONDS=${sanity_exec_timeout}
  COMPILER_SCV_PRIME_TIMEOUT_SECONDS=${sanity_scv_prime_timeout}
  COMPILER_PROBE_TIMEOUT_SECONDS=${sanity_probe_timeout}
  COMPILER_CHECK_KILL_GRACE_SECONDS=${sanity_kill_grace}
  if [ -n "${sanity_nscope_hir_trace}" ]; then
    SIMPLE_NSCOPE_HIR_TRACE=${sanity_nscope_hir_trace}
    export SIMPLE_NSCOPE_HIR_TRACE
  fi
  if [ -n "${sanity_file_workers}" ]; then
    SIMPLE_FILE_WORKERS=${sanity_file_workers}
    export SIMPLE_FILE_WORKERS
    if [ "${sanity_file_workers}" = "0" ] && [ "${sanity_allow_phased_debug}" = "1" ]; then
      SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1
      export SIMPLE_ALLOW_PHASED_DEBUG_BUILD
    fi
  fi
  if [ -n "${sanity_mir_interface_hir}" ]; then
    SIMPLE_MIR_SHARD_INTERFACE_HIR=${sanity_mir_interface_hir}
    export SIMPLE_MIR_SHARD_INTERFACE_HIR
  fi
  if [ "$sanity_bootstrap_whole_program_present" = x ]; then
    SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=${sanity_bootstrap_whole_program}
    export SIMPLE_BOOTSTRAP_WHOLE_PROGRAM
  fi
  CANDIDATE_FRONTEND_MAX_LOG_BYTES=${sanity_max_log_bytes}
  CANDIDATE_FRONTEND_ROOT=${sanity_frontend_root}
  export COMPILER_BUILD_TIMEOUT_SECONDS COMPILER_EXEC_TIMEOUT_SECONDS
  export COMPILER_SCV_PRIME_TIMEOUT_SECONDS COMPILER_PROBE_TIMEOUT_SECONDS
  export COMPILER_CHECK_KILL_GRACE_SECONDS CANDIDATE_FRONTEND_MAX_LOG_BYTES CANDIDATE_FRONTEND_ROOT
  if [ -n "${sanity_sdkroot}" ]; then
    SDKROOT=${sanity_sdkroot}
    export SDKROOT
  fi
  if [ -n "${sanity_deployment_target}" ]; then
    MACOSX_DEPLOYMENT_TARGET=${sanity_deployment_target}
    export MACOSX_DEPLOYMENT_TARGET
  fi
  if [ -n "${sanity_scv_cold_init}" ]; then
    SIMPLE_SCV_INVENTORY_COLD_INIT=${sanity_scv_cold_init}
    export SIMPLE_SCV_INVENTORY_COLD_INIT
  fi
  if [ -n "${sanity_windows_abi}" ]; then
    SIMPLE_WINDOWS_ABI=${sanity_windows_abi}
    export SIMPLE_WINDOWS_ABI
  fi
  if [ -n "${sanity_linker_flavor}" ]; then
    SIMPLE_LINKER_FLAVOR=${sanity_linker_flavor}
    export SIMPLE_LINKER_FLAVOR
  fi
  # Written as `if ... fi`, not a bare `[ -n ... ] && { ...; }` list. This
  # function runs under the top-level `set -eu` (subshells inherit shell
  # options), and on every non-Windows platform every one of these six
  # variables is genuinely empty by design, so the `[ -n ... ]` test always
  # fails there. POSIX exempts a non-last command of an AND-OR list from
  # errexit, so a bare `[ -n ... ] && { ...; }` does NOT actually abort the
  # subshell (verified directly against this host's `sh`) -- but relying on
  # that exemption rule to hold for every future edit to this block (e.g. an
  # accidental reorder that makes the test the last statement) is exactly
  # the kind of shell subtlety that has already bitten this file once. `if`
  # removes the question entirely at zero cost.
  if [ -n "${sanity_include}" ]; then
    INCLUDE=${sanity_include}
    export INCLUDE
  fi
  if [ -n "${sanity_lib}" ]; then
    LIB=${sanity_lib}
    export LIB
  fi
  if [ -n "${sanity_libpath}" ]; then
    LIBPATH=${sanity_libpath}
    export LIBPATH
  fi
  if [ -n "${sanity_system_root}" ]; then
    SystemRoot=${sanity_system_root}
    export SystemRoot
  fi
  if [ -n "${sanity_system_drive}" ]; then
    SystemDrive=${sanity_system_drive}
    export SystemDrive
  fi
  if [ -n "${sanity_program_data}" ]; then
    ProgramData=${sanity_program_data}
    export ProgramData
  fi
  if [ "${os}" = windows ] && [ -n "${sanity_os_identifier}" ]; then
    OS=${sanity_os_identifier}; export OS
  fi
  if [ -n "${sanity_win_temp}" ]; then
    TEMP=${sanity_win_temp}
    TMP=${sanity_win_temp}
    export TEMP TMP
  fi
  if [ -n "${sanity_rt_obj_cache_dir}" ]; then
    SIMPLE_RT_OBJ_CACHE_DIR=${sanity_rt_obj_cache_dir}
    export SIMPLE_RT_OBJ_CACHE_DIR
  fi
  if [ -n "${sanity_cc}" ]; then
    CC=${sanity_cc}
    export CC
  fi
  if [ "${os}" != windows ] && [ -n "${sanity_cxx}" ]; then
    CXX=${sanity_cxx}
    export CXX
  fi
  sanity_evidence_stem="${evidence_path:-${SIMPLE_BOOTSTRAP_EVIDENCE_ROOT}/bootstrap-sanity}"
  evidence_tmp="${sanity_evidence_stem}.tmp.$$"
  frontend_log="${sanity_evidence_stem}.frontend-driver.log"
  frontend_bootstrap0_log="${sanity_evidence_stem}.frontend-bootstrap-0.log"
  frontend_bootstrap0_status_path="${sanity_evidence_stem}.frontend-bootstrap-0.status.env"
  frontend_bootstrap1_log="${sanity_evidence_stem}.frontend-bootstrap-1.log"
  frontend_bootstrap1_status_path="${sanity_evidence_stem}.frontend-bootstrap-1.status.env"
  bootstrap_stage2_sanity_output_preflight "${evidence_path}" || return 1
  rm -f "${evidence_tmp}" "${frontend_log}" \
    "${frontend_bootstrap0_log}" "${frontend_bootstrap0_status_path}" \
    "${frontend_bootstrap1_log}" "${frontend_bootstrap1_status_path}"
  candidate_sha_before=$(bootstrap_stage3_hash_file "${candidate}") || return 1
  # Expected version is DERIVED, never hardcoded. The literal
  # "simple-bootstrap 1.0.0-beta" used to live here; release commit 9a3f6051996
  # bumped src/app/cli/bootstrap_identity.spl (and ./VERSION) to 1.0.0-RC and did
  # not update this file, making the gate unsatisfiable by ANY correctly-built
  # Stage-2 binary. The failure was invisible because the version comparison had
  # no *_status field in the evidence -- every recorded field read as passing.
  # Fail-closed: an unreadable/empty VERSION, or a VERSION that disagrees with
  # bootstrap_identity.spl, is an ERROR (sanity_status=error), never a pass.
  # The expected FORMAT is bound to the gated entry: Stage 2/3 are built from
  # src/app/cli/main.spl, which prints exactly `Simple v<version>`
  # (scripts/bootstrap/sanity-oracles/full-cli-version.stdout). The retired
  # src/app/cli/bootstrap_main.spl printed `simple-bootstrap <version>`; that
  # marker is not accepted here because this function only runs the current
  # entry's negative control (bootstrap-retired-entry-probe, rc 2).
  version_expect_status=0
  version_expected=$(bootstrap_stage3_canonical_version \
    "${sanity_repo_root}") || version_expect_status=1
  version_status=0
  version=$(run_timeout 10 "${candidate}" --version 2>&1) ||
    version_status=$?
  version_match_status=1
  if [ "${version_expect_status}" -eq 0 ] &&
    [ "${version}" = "Simple v${version_expected}" ]; then
    version_match_status=0
  fi
  # Capture the native process status directly. On MSYS, wrapping this command
  # substitution in an `if` has intermittently reported the assignment's zero
  # status instead of the Windows child's exit 1, even though the candidate
  # emitted the expected diagnostic. Temporarily disabling errexit preserves
  # the actual timeout/child status without weakening any subsequent check.
  set +e
  unsupported=$(run_timeout 10 "${candidate}" bootstrap-retired-entry-probe 2>&1)
  unsupported_status=$?
  set -e
  frontend_status=0
  candidate_frontend_capture_setup "${frontend_bootstrap0_log%/*}" || {
    sanity_capture_status=$?
    echo "bootstrap-sanity-error: phase=frontend-capture reason=capture-setup-failed raw_status=${sanity_capture_status}" >&2
    return "${sanity_capture_status}"
  }
  frontend_log_authority=$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend_log##*/}
  frontend_hash_or_dash() { [ -f "$1" ] && bootstrap_stage3_hash_file "$1" || echo -; }
  # The smoke exercises the FRONTEND through whichever worker binary the lane
  # admits. When the Rust seed was built without the llvm cargo feature (the
  # decoupled lane: SIMPLE_BOOTSTRAP_RUST_LLVM=0, LLVM served to the
  # pure-Simple backends via LLVM-C.dll), the seed-side worker cannot honour
  # --backend llvm, so the smoke drives it with cranelift. The llvm backend
  # admission itself is the K1 composition gate downstream, unaffected here.
  if [ "${llvm_features}" = "" ]; then
    frontend_smoke_backend=cranelift
  else
    frontend_smoke_backend=${backend}
  fi
  CANDIDATE_FRONTEND_BACKEND="${frontend_smoke_backend}" \
    CANDIDATE_FRONTEND_BOOTSTRAP=0 \
    CANDIDATE_FRONTEND_LOG_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend_bootstrap0_log##*/}" \
    CANDIDATE_FRONTEND_LOG_DISPLAY_PATH="${frontend_bootstrap0_log}" \
    CANDIDATE_FRONTEND_STATUS_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend_bootstrap0_status_path##*/}" \
    candidate_frontend_pinned_smoke "${candidate}" "${frontend_log_authority}" ||
    frontend_status=$?
  # Second pass under SIMPLE_BOOTSTRAP=1 -- the EXACT configuration Stage 3
  # invokes this candidate in. The single-pass (SIMPLE_BOOTSTRAP=0) gate
  # certified a configuration Stage 3 never uses, and on 2026-08-09 it admitted
  # a Stage-2 binary that could not lex a two-line file, whose failure then ran
  # unbounded (444 MB log / 32 GB RSS). See doc/08_tracking/bug/
  # stage2_binary_lexer_reads_every_source_as_empty_infinite_parser_loop_2026-08-09.md
  frontend_bootstrap_status=0
  frontend_bootstrap_ran=false
  if [ "${frontend_status}" -eq 0 ]; then
    frontend_bootstrap_ran=true
    CANDIDATE_FRONTEND_BACKEND="${frontend_smoke_backend}" \
      CANDIDATE_FRONTEND_BOOTSTRAP=1 \
      CANDIDATE_FRONTEND_LOG_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend_bootstrap1_log##*/}" \
      CANDIDATE_FRONTEND_LOG_DISPLAY_PATH="${frontend_bootstrap1_log}" \
      CANDIDATE_FRONTEND_STATUS_PATH="$CANDIDATE_FRONTEND_CAPTURE_PARENT/${frontend_bootstrap1_status_path##*/}" \
      candidate_frontend_pinned_smoke "${candidate}" "${frontend_log_authority}" ||
      frontend_bootstrap_status=$?
    frontend_status=${frontend_bootstrap_status}
  fi
  candidate_sha_after=$(bootstrap_stage3_hash_file "${candidate}") || return 1
  # The unknown-command sub-check is a NEGATIVE CONTROL, not a capability
  # probe: the Stage-2 candidate is built from src/app/cli/main.spl (the
  # retired bootstrap entry's routes now live there), whose dispatch fail-closes
  # any token that is neither a known subcommand nor an existing file with rc 2
  # and the exact `file not found:` diagnostic. Asserting that proves the
  # candidate reached its own argv dispatch -- i.e. it is the CLI we asked for
  # and not some other binary. Do not "fix" it into accepting the probe token.
  unsupported_match_status=1
  if [ "${unsupported_status}" -eq 2 ]; then
    case "${unsupported}" in
      *"file not found: bootstrap-retired-entry-probe"*) unsupported_match_status=0 ;;
    esac
  fi
  sha_stable_status=1
  if [ "${candidate_sha_before}" = "${candidate_sha_after}" ]; then
    sha_stable_status=0
  fi
  # Non-vacuity: count the sub-checks actually evaluated. A run that evaluated
  # none is ERROR, never a pass.
  sanity_checks_run=5
  if [ "${version_expect_status}" -ne 0 ]; then
    sanity_status=error
    sanity_checks_run=0
  elif [ "${version_status}" -eq 0 ] &&
    [ "${version_match_status}" -eq 0 ] &&
    [ "${unsupported_match_status}" -eq 0 ] &&
    [ "${frontend_status}" -eq 0 ] &&
    [ "${sha_stable_status}" -eq 0 ]; then
    sanity_status=pass
  else
    sanity_status=fail
  fi
  # Name the failing sub-check. The old gate exited 2 with no diagnostic text at
  # all, which is why a stale version literal cost a full 30-minute bootstrap to
  # even localise.
  if [ "${sanity_status}" != pass ]; then
    [ "${version_expect_status}" -eq 0 ] ||
      echo "error: sanity ERROR - canonical release version or its projections are invalid under ${sanity_repo_root}" >&2
    [ "${version_status}" -eq 0 ] ||
      echo "error: sanity FAIL - --version exited ${version_status}" >&2
    { [ "${version_expect_status}" -ne 0 ] || [ "${version_match_status}" -eq 0 ]; } ||
      echo "error: sanity FAIL - version mismatch: got '${version}', want 'Simple v${version_expected}'" >&2
    [ "${unsupported_match_status}" -eq 0 ] ||
      echo "error: sanity FAIL - 'run' negative control: rc ${unsupported_status}, output '${unsupported}'" >&2
    [ "${frontend_status}" -eq 0 ] ||
      echo "error: sanity FAIL - frontend smoke exited ${frontend_status} (bootstrap-mode pass: ${frontend_bootstrap_status})" >&2
    [ "${sha_stable_status}" -eq 0 ] ||
      echo "error: sanity FAIL - candidate binary mutated during sanity" >&2
  fi
  if [ -n "${evidence_path}" ]; then
    {
      echo "schema=simple-bootstrap-sanity-evidence-v1"
      echo "status=${sanity_status}"
      echo "build_memory_reserve_bytes=${sanity_memory_reserve:-compiler-default}"
      echo "build_memory_reserve_source=$([ "$sanity_memory_reserve_present" = x ] && echo explicit || echo default)"
      echo "candidate_sha256_before=${candidate_sha_before}"
      echo "version_status=${version_status}"
      echo "version_output=${version}"
      echo "version_expected=${version_expected}"
      echo "version_expect_status=${version_expect_status}"
      echo "version_match_status=${version_match_status}"
      echo "unsupported_status=${unsupported_status}"
      printf 'unsupported_output_sha256=%s\n' \
        "$(printf '%s' "${unsupported}" | bootstrap_stage3_hash_stream)"
      echo "frontend_smoke_status=${frontend_status}"
      echo "frontend_smoke_backend=${backend}"
      echo "frontend_smoke_bootstrap0_raw_status=$([ -f "${frontend_bootstrap0_status_path}" ] && sed -n 's/^raw_status=//p' "${frontend_bootstrap0_status_path}" || echo "${frontend_status}")"
      echo "frontend_smoke_bootstrap0_log_path=${frontend_bootstrap0_log}"
      echo "frontend_smoke_bootstrap0_log_sha256=$(frontend_hash_or_dash "${frontend_bootstrap0_log}")"
      echo "frontend_smoke_bootstrap0_status_path=${frontend_bootstrap0_status_path}"
      echo "frontend_smoke_bootstrap0_status_sha256=$(frontend_hash_or_dash "${frontend_bootstrap0_status_path}")"
      echo "unsupported_match_status=${unsupported_match_status}"
      echo "frontend_smoke_bootstrap_mode_status=${frontend_bootstrap_status}"
      echo "frontend_smoke_bootstrap1_ran=${frontend_bootstrap_ran}"
      echo "frontend_smoke_bootstrap1_raw_status=$([ -f "${frontend_bootstrap1_status_path}" ] && sed -n 's/^raw_status=//p' "${frontend_bootstrap1_status_path}" || echo not-run)"
      echo "frontend_smoke_bootstrap1_log_path=$([ "${frontend_bootstrap_ran}" = true ] && echo "${frontend_bootstrap1_log}" || echo -)"
      echo "frontend_smoke_bootstrap1_log_sha256=$([ "${frontend_bootstrap_ran}" = true ] && frontend_hash_or_dash "${frontend_bootstrap1_log}" || echo -)"
      echo "frontend_smoke_bootstrap1_status_path=$([ "${frontend_bootstrap_ran}" = true ] && echo "${frontend_bootstrap1_status_path}" || echo -)"
      echo "frontend_smoke_bootstrap1_status_sha256=$([ "${frontend_bootstrap_ran}" = true ] && frontend_hash_or_dash "${frontend_bootstrap1_status_path}" || echo -)"
      echo "frontend_smoke_output_sha256=$(frontend_hash_or_dash "${frontend_log}")"
      echo "frontend_smoke_driver_log_path=${frontend_log}"
      echo "frontend_smoke_driver_log_sha256=$(frontend_hash_or_dash "${frontend_log}")"
      echo "candidate_sha256_after=${candidate_sha_after}"
      echo "sha_stable_status=${sha_stable_status}"
      echo "checks_run=${sanity_checks_run}"
    } >"${evidence_tmp}" || return 1
    mv "${evidence_tmp}" "${evidence_path}"
  fi
  if [ "${sanity_status}" != pass ]; then
    echo "bootstrap-sanity-error: version_status=${version_status} version_output=${version} unsupported_status=${unsupported_status} frontend_status=${frontend_status} candidate_unchanged=$([ "${candidate_sha_before}" = "${candidate_sha_after}" ] && echo true || echo false)" >&2
    # The frontend log used to be unconditionally rm'd below with nothing ever
    # having printed its content -- only its sha256 landed in the evidence
    # file. That is what made a failing frontend smoke UNDIAGNOSABLE: the gate
    # reported frontend_status=1 with no error text of any kind. Preserve a
    # durable copy next to the evidence file (never in $TMPDIR, which this
    # subshell's own caller may clean up) and echo a bounded excerpt to
    # stderr so the real compiler/linker error is visible in the run's own
    # log, not just inferable from a hash.
    if [ -s "${frontend_log}" ]; then
      echo "bootstrap-sanity-error: frontend smoke log follows (first 65536 bytes of ${frontend_log}):" >&2
      head -c 65536 "${frontend_log}" >&2
      echo "" >&2
      if [ -n "${evidence_path}" ]; then
        frontend_log_durable="${evidence_path}.frontend-failure.log"
        cp -f "${frontend_log}" "${frontend_log_durable}" 2>/dev/null &&
          echo "bootstrap-sanity-error: full frontend smoke log preserved at ${frontend_log_durable}" >&2
      fi
    else
      echo "bootstrap-sanity-error: frontend smoke log is empty (${frontend_log})" >&2
    fi
  fi
  # A durable sanity receipt binds this original log on both pass and fail.
  # Cleanup only scratch evidence that has no published receipt.
  if [ -z "${evidence_path}" ]; then
    rm -f "${frontend_log}"
  fi
  [ "${sanity_status}" = pass ]
)

# Levelled vector provider for this host (CPU-level SIMD text kernels live
# only there; runtime_simd_utf8.c keeps a scalar baseline). Built once from
# this checkout BEFORE the deployable compiler's runtime is compiled; its
# SHA-256 is the pin Stage 4 bakes into runtime_simd_utf8.c
# (SIMPLE_VECTOR_PROVIDER_DEFAULT_SHA256 -> -DSIMPLE_VECTOR_PROVIDER_PIN_HEX),
# so the deployed compiler admits <exe_dir>/providers/<deploy name> with no
# environment and the pin always comes from this build's own output.
# Idempotent. A deploy refuses without it (scalar text = hot-path regression).
bootstrap_vector_provider_pin=
bootstrap_vector_provider_built=
bootstrap_vector_provider_name=
bootstrap_build_host_vector_provider() {
  [ -z "${bootstrap_vector_provider_pin}" ] || return 0
  bootstrap_vector_provider_dir="$(absolute_path "${output_dir}")/providers/${PLATFORM}"
  mkdir -p "${bootstrap_vector_provider_dir}" || return 1
  bootstrap_vector_provider_clang=
  case "${cc_abs:-}" in *clang|*clang.exe|*-clang|*-clang.exe) bootstrap_vector_provider_clang=${cc_abs} ;; esac
  bootstrap_vector_provider_out=$(CLANG="${bootstrap_vector_provider_clang:-clang}" \
    sh "${repo_root}/scripts/bootstrap/build-vector-provider.shs" "${bootstrap_vector_provider_dir}" \
    2>"${log_dir}/vector-provider-build.log" | tail -n 1) || bootstrap_vector_provider_out=
  case "${bootstrap_vector_provider_out}" in
    [0-9a-f]*) ;;
    *) bootstrap_vector_provider_out= ;;
  esac
  if [ "${#bootstrap_vector_provider_out}" -ne 64 ]; then
    if [ "${deploy}" -eq 1 ] && [ "${SIMPLE_BOOTSTRAP_ALLOW_SCALAR_TEXT:-0}" != 1 ]; then
      echo "error: levelled vector provider build failed; a deploy without it would run scalar text kernels (see ${log_dir}/vector-provider-build.log)" >&2
      return 1
    fi
    echo "warning: levelled vector provider not built; text kernels stay scalar (see ${log_dir}/vector-provider-build.log)" >&2
    return 0
  fi
  for bootstrap_vector_provider_built in "${bootstrap_vector_provider_dir}"/simple_vector_provider_levelled.*; do
    case "${bootstrap_vector_provider_built}" in *.sha256) continue ;; esac
    break
  done
  [ -f "${bootstrap_vector_provider_built}" ] &&
    [ "$(hash_file "${bootstrap_vector_provider_built}")" = "${bootstrap_vector_provider_out}" ] || {
    echo "error: levelled vector provider artifact does not match its reported digest" >&2
    return 1
  }
  bootstrap_vector_provider_pin=${bootstrap_vector_provider_out}
  bootstrap_vector_provider_name="providers/simple_vector_provider_levelled-$(printf '%s' "${bootstrap_vector_provider_pin}" | cut -c1-16).${bootstrap_vector_provider_built##*.}"
  echo "Levelled vector provider: ${bootstrap_vector_provider_built} sha256=${bootstrap_vector_provider_pin}"
}

# Stage the built provider at <dir>/<deploy name> next to a binary whose
# runtime baked the same pin; refuse a binary that does not embed the pin.
bootstrap_stage_vector_provider_beside() {
  [ -n "${bootstrap_vector_provider_pin}" ] || return 0
  grep -a -q "${bootstrap_vector_provider_pin}" "$1/simple${exe_suffix}" || {
    echo "error: $1/simple${exe_suffix} does not embed the levelled vector provider pin ${bootstrap_vector_provider_pin}" >&2
    return 1
  }
  mkdir -p "$1/providers" || return 1
  install -m755 "${bootstrap_vector_provider_built}" "$1/${bootstrap_vector_provider_name}" || return 1
  [ "$(hash_file "$1/${bootstrap_vector_provider_name}")" = "${bootstrap_vector_provider_pin}" ]
}

bootstrap_native_build_main() {
  # The focused Stage 4 capsule caps --source at six roots
  # (src/app/cli/bootstrap_focused_native_build.spl). Roots are NOT ignored:
  # the preclosed-alias pass resolves top-level import spellings against them,
  # and the full CLI imports `os.*` (src/app/cli/_CliMain, lint providers), so
  # src/os must be a root or load fails with PRECLOSED_ALIAS_IMPORT_MISSING|os.cli.
  # examples/10_tooling stays out (six-root cap).
  # See doc/08_tracking/bug/stage4_seven_source_roots_rejected_2026-10-24.md
  compiler=$1
  output=$2
  stage4_variant=${3:-release}
  stage4_rss_receipt="${log_dir}/stage4-native-build.log.rss.env"
  stage4_cache_scope="${SIMPLE_CACHE_SCOPE:-stage4}"
  set -- native-build \
    --target "${PLATFORM}" \
    --backend "${backend}" \
    --runtime-bundle core-c-bootstrap \
    ${k1_composition_source_args-} --source "${cuda_source_root}" ${bootstrap_slim_source_args---source src/compositions/core_host_slim} --source src/compiler --source src/app --source src/lib ${bootstrap_stage4_tail_source_args-} \
    --entry-closure \
    --timeout "${NATIVE_FILE_TIMEOUT_SECONDS}" \
    $([ "${NATIVE_LOW_MEMORY}" = 0 ] || printf -- --low-memory)
  if [ "${stage4_variant}" = debug-xray ]; then
    stage4_rss_receipt="${log_dir}/stage4-debug-native-build.log.rss.env"
    stage4_cache_scope="${SIMPLE_CACHE_SCOPE:-stage4-debug}"
    set -- "$@" --profile=dev --debug --no-strip
    case "${backend}:${PLATFORM}" in
      llvm:aarch64-*-linux-*|llvm:x86_64-*-linux-*|\
      llvm:aarch64-apple-darwin*|llvm:arm64-apple-darwin*|llvm:x86_64-apple-darwin*|\
      llvm:aarch64-apple-macosx*|llvm:arm64-apple-macosx*|llvm:x86_64-apple-macosx*|\
      native:aarch64-*-linux-*|native:x86_64-*-linux-*)
        set -- "$@" --xray
        ;;
    esac
  else
    set -- "$@" --profile=prod --release --strip
  fi
  set -- "$@" \
    --threads "${selfhost_jobs}" \
    --cache-dir "${native_cache_dir}" \
    --mode one-binary \
    --entry src/app/cli/main.spl \
    --runtime-path "${bootstrap_runtime_authority_path}" \
    -o "${output}"
  # An outer bootstrap guard already owns the session (including the Rust
  # phase). Keep this subtree monitor in that admitted session. Presence of
  # either variable selects strict inheritance so partial contracts fail closed.
  bootstrap_native_session_mode=new
  if [ "${SIMPLE_BOOTSTRAP_SESSION_ID+x}${SIMPLE_BOOTSTRAP_SESSION_EXEC+x}" != "" ]; then
    bootstrap_native_session_mode=inherit
  fi
  # Same job-scaled cap policy as Stage 2/3, for this stage's worker count.
  bootstrap_tree_rss_resolve "${selfhost_jobs}" "${repo_root}" || {
    echo "error: ${bootstrap_tree_rss_refusal}" >&2
    bootstrap_abort_reason=tree-rss-cap-refused
    return 2
  }
  # A native-build wraps whole-compiler RSS (~10 GB measured), so the default
  # cap is priced by host fraction like the stage2 compiler-tests phase instead
  # of sitting at the floor (doc/08_tracking/bug/
  # tree_rss_cap_floor_applied_to_stage2_native_build_2026-10-23.md). Only raised.
  if [ "${bootstrap_tree_rss_source}" = default ]; then
    bootstrap_native_phase_cap=$(bootstrap_tree_rss_phase_cap_kib "${repo_root}") || return 2
    if [ "${bootstrap_native_phase_cap}" -gt "${bootstrap_tree_rss_cap_kib}" ]; then
      bootstrap_tree_rss_cap_kib=${bootstrap_native_phase_cap}
      bootstrap_tree_rss_bound=host-fraction
      bootstrap_tree_rss_summary="${bootstrap_tree_rss_summary}; raised to phase cap ${bootstrap_tree_rss_cap_kib} KiB"
    fi
  fi
  echo "  process-tree RSS policy: ${bootstrap_tree_rss_summary}" >&2
  # W24/W27: a caller-supplied SIMPLE_FRONTEND_CACHE is transcribed into the
  # (provenance-hashed) build log; unset writes nothing, keeping the log shape.
  [ -z "${stage4_frontend_cache_caller:-}" ] ||
    echo "stage4-frontend-cache: SIMPLE_FRONTEND_CACHE=${stage4_frontend_cache_caller}" >&2
  perl "${repo_root}/scripts/resource/process-tree-rss-watchdog.pl" \
    --session-mode="${bootstrap_native_session_mode}" \
    --rss-cap-mode="${SIMPLE_BOOTSTRAP_RSS_CAP_MODE:-enforce}" \
    --max-rss-kib="${bootstrap_tree_rss_cap_kib}" \
    --compiler-jobs="${selfhost_jobs}" \
    --cap-source="${bootstrap_tree_rss_source}" \
    --cap-bound="${bootstrap_tree_rss_bound}" \
    --interval-ms="${SIMPLE_PROCESS_TREE_RSS_INTERVAL_MS:-100}" \
    --receipt="${stage4_rss_receipt}" -- \
  env RUST_LOG="${RUST_LOG:-error}" \
    SIMPLE_BOOTSTRAP=1 \
    SIMPLE_NO_DEPRECATED_WARNINGS=1 \
    SIMPLE_BOOTSTRAP_STAGE4=1 \
    SIMPLE_BOOTSTRAP_LOW_MEMORY="${NATIVE_LOW_MEMORY}" \
    SIMPLE_STAGE4_STREAMING_SURFACES=1 \
    SIMPLE_NATIVE_STAGED_CODEGEN_BATCH="${bootstrap_stream_batch}" \
    SIMPLE_NATIVE_GO_TO_END="${bootstrap_go_to_end}" \
    SIMPLE_CACHE_SCOPE="${stage4_cache_scope}" \
    SIMPLE_FRONTEND_CACHE="${stage4_frontend_cache:?}" \
    SIMPLE_FRONTEND_CACHE_DIR="${native_cache_dir}/frontend" \
    SIMPLE_HIR_CACHE=1 \
    SIMPLE_HIR_CACHE_DIR="${native_cache_dir}/hir" \
    SIMPLE_NATIVE_ARENA_DECLS=1 \
    SIMPLE_COMPILER_PHASE_PROFILE="${SIMPLE_COMPILER_PHASE_PROFILE:-1}" \
    SIMPLE_MIR_TAG_PROBE="${SIMPLE_MIR_TAG_PROBE:-}" \
    SIMPLE_BUILD_PROGRESS_EVENTS="${build_progress_events}" \
    SIMPLE_NATIVE_BUILD_TARGET="${PLATFORM}" \
    SIMPLE_NATIVE_BUILD_THREADS="${selfhost_jobs}" \
    SIMPLE_NATIVE_BUILD_CACHE_DIR="${native_cache_dir}" \
    SIMPLE_RUNTIME_PATH="${bootstrap_runtime_authority_path}" \
    SIMPLE_VECTOR_PROVIDER_DEFAULT_SHA256="${bootstrap_vector_provider_pin:-}" \
    LLVM_DISABLE_ABI_BREAKING_CHECKS_ENFORCING=1 \
    SIMPLE_NO_STUB_FALLBACK=1 \
    SIMPLE_PACKAGE_INDEX_COLD_INIT=1 \
    SIMPLE_BINARY="$(absolute_path "${compiler}")" \
    "${compiler}" "$@"
}

# ===========================================================================
# Bootstrap pipeline
# ===========================================================================

seed_bin="src/compiler_rust/target/bootstrap/simple${exe_suffix}"
native_all_lib="src/compiler_rust/target/bootstrap/${archive_prefix}simple_native_all${archive_suffix}"
compiler_backfill_lib="src/compiler_rust/target/bootstrap/${archive_prefix}simple_compiler_backfill${archive_suffix}"
rust_authority_lock_root="${repo_root}/src/compiler_rust/target/.bootstrap-authority-locks"
rust_authority_generation_root="${repo_root}/src/compiler_rust/target/bootstrap.generations"
rust_authority_current_marker="${repo_root}/src/compiler_rust/target/bootstrap.current.env"
rust_authority_compatibility_path="${repo_root}/src/compiler_rust/target/bootstrap"

# Shared Cargo caches may belong to a sibling linked worktree. Serialize
# those callers before taking this worktree's publication lock. Cargo keeps
# its own per-crate freshness checks; this lock grants no artifact admission.
bootstrap_acquire_shared_rust_cargo_cache() {
  if [ -n "${rust_shared_cache_root}" ]; then
    rust_cache_common_now=$(bootstrap_authority_rust_cargo_cache_common_dir \
      "${repo_root}" "${rust_shared_cache_root}") || return 1
  else
    rust_cache_common_now=$(bootstrap_authority_default_rust_cargo_lock_domain "${repo_root}" "${os}") || return 1
  fi
  [ "${rust_cache_common_now}" = "${rust_shared_cache_common_dir}" ] || {
    echo "error: shared Rust cargo cache moved during this run: ${rust_shared_cache_common_dir} -> ${rust_cache_common_now}" >&2
    return 1
  }
  if [ -n "${rust_shared_cache_lock_handle}" ]; then
    bootstrap_authority_require_owned_lock "${rust_shared_cache_lock_handle}" || {
      echo "error: shared Rust cargo cache lock ownership was lost" >&2
      return 1
    }
    return 0
  fi
  # Shared cache callers serialize repository-wide; default Windows callers
  # serialize within the checkout whose build/c and publication they share.
  # A silent failure here aborted a
  # Windows Stage 2 lane (2026-11-07) with nothing but "preflight failed".
  bsrcc_lock_dir="${rust_shared_cache_common_dir}/simple-rust-cargo-cache-locks"
  bsrcc_wait=${SIMPLE_BOOTSTRAP_AUTHORITY_LOCK_WAIT_SECONDS:-120}
  portable_lock_acquire "${bsrcc_lock_dir}" authority "${bsrcc_wait}" || {
    bsrcc_rc=$?
    # Return codes are portable_lock_acquire's own (scripts/check/lib/portable-process-lock.shs).
    case "${bsrcc_rc}" in
      75) echo "error: timed out after ${bsrcc_wait}s waiting for the shared Rust cargo cache lock in ${bsrcc_lock_dir} (another worktree's build may hold it; raise SIMPLE_BOOTSTRAP_AUTHORITY_LOCK_WAIT_SECONDS)" >&2 ;;
      64) echo "error: shared Rust cargo cache lock refused its inputs: lock dir '${bsrcc_lock_dir}' or wait '${bsrcc_wait}' (SIMPLE_BOOTSTRAP_AUTHORITY_LOCK_WAIT_SECONDS must be a whole number of seconds)" >&2 ;;
      69) echo "error: shared Rust cargo cache lock helper is missing: PORTABLE_LOCK_ATOMIC_HELPER_PATH='${PORTABLE_LOCK_ATOMIC_HELPER_PATH:-}'" >&2 ;;
      70) echo "error: shared Rust cargo cache lock could not establish this process's identity or nonce" >&2 ;;
      73) echo "error: shared Rust cargo cache lock could not create or link its claim under ${bsrcc_lock_dir}" >&2 ;;
      *) echo "error: shared Rust cargo cache lock in ${bsrcc_lock_dir} was not acquired (portable_lock_acquire rc=${bsrcc_rc})" >&2 ;;
    esac
    return 1
  }
  rust_shared_cache_lock_handle=${PORTABLE_LOCK_HANDLE}
}

bootstrap_acquire_rust_authority() {
  if [ -n "${rust_target_lock_handle}" ]; then
    bootstrap_authority_require_owned_lock "${rust_target_lock_handle}" || {
      echo "error: Rust authority lock ownership was lost" >&2
      return 1
    }
    return 0
  fi
  portable_lock_acquire "${rust_authority_lock_root}" authority \
    "${SIMPLE_BOOTSTRAP_AUTHORITY_LOCK_WAIT_SECONDS:-120}" || {
    echo "error: timed out waiting for shared Rust authority publication" >&2
    return 1
  }
  rust_target_lock_handle=${PORTABLE_LOCK_HANDLE}
}

bootstrap_release_rust_authority() {
  [ -n "${rust_target_lock_handle}" ] || return 0
  portable_lock_release "${rust_target_lock_handle}" || return 1
  rust_target_lock_handle=
}

if [ "${diagnostic_sweep}" -eq 1 ]; then
  if [ "${deploy}" -eq 1 ] || [ "${release_tests}" -eq 1 ] || [ "${full_cli}" -eq 1 ]; then
    echo "error: --diagnostic-sweep is check-only and cannot deploy, release, or relink" >&2
    exit 1
  fi
  if [ ! -x "${seed_bin}" ]; then
    echo "error: diagnostic sweep requires an existing compiler: ${seed_bin}" >&2
    exit 1
  fi
  # Parser and semantic globals cannot safely recover from an arbitrary broken
  # module in-process. Independent compiler processes are therefore the owner
  # boundary; stable per-file cache directories isolate concurrent writers.
  # This mode has no output-artifact or deployment path.
  # shellcheck disable=SC2086
  if sh scripts/check/bootstrap-diagnostic-sweep.shs \
    --compiler="${seed_bin}" --child-compiler="${diagnostic_child_compiler}" \
    --cache-dir="${output_dir}/diagnostic-cache" \
    --evidence-dir="${output_dir}/diagnostic-evidence" \
    --jobs="${jobs}" ${diagnostic_roots}; then
    exit 0
  else
    diagnostic_status=$?
    exit "${diagnostic_status}"
  fi
fi

bootstrap_detect_phase3_compiler() {
  bdp3_phase=${1:-all}
  bootstrap_probe_phase3_binary "${repo_root}" "${output_dir}" "${PLATFORM}" "${exe_suffix}" || return 1
  bootstrap_locate_phase3_runtime_dir "${repo_root}" "${output_dir}" "${detected_p3_bin}" "${bdp3_phase}" || return 1
  return 0
}

bootstrap_run_shared_phase3_phase4() {
  shared_phase="all"
  final_stage="complete"
  if [ "${stop_after_stage3}" -eq 1 ]; then
    shared_phase="p3"
    final_stage="stage3"
  fi
  shared_p4_lmode_arg="--p4-link-mode=one-binary"
  if [ "${bootstrap_mode_explicit}" -eq 1 ] && { [ "${bootstrap_mode}" = "dynload" ] || [ "${bootstrap_mode}" = "one-binary" ]; }; then
    shared_p4_lmode_arg="--p4-link-mode=${bootstrap_mode}"
  fi
  shared_builder="${SIMPLE_SHARED_PHASE34_BUILDER:-${repo_root}/scripts/bootstrap/build-phase3-phase4.shs}"
  echo "Skipping Phase 1 (Cargo seed) & Phase 2 (seed->Stage2): reusing existing Phase 3+ compiler:"
  echo "  compiler: ${detected_p3_bin}"
  echo "  runtime:  ${detected_runtime_dir}"
  echo "  phase:    ${shared_phase} (compile-mode=${compile_mode}, win-config=${win_config})"
  bootstrap_progress_mark shared-phase3-phase4 ""
  sh "${shared_builder}" \
    --non-interactive \
    --phase="${shared_phase}" \
    --compile-mode="${compile_mode}" \
    "${shared_p4_lmode_arg}" \
    --win-config="${win_config}" \
    --target="${PLATFORM}" \
    --backend="${backend:-llvm}" \
    --composition="${bootstrap_composition}" \
    --threads="${selfhost_jobs:-${jobs:-4}}" \
    --p2-bin="${detected_p3_bin}" \
    --seed-dir="${detected_runtime_dir}" \
    --build-root="${output_dir}/phased-selfhost"
  if [ "${deploy}" -eq 1 ]; then
    shared_p4_dir="${output_dir}/phased-selfhost/p4-from-p3b"
    shared_p4_bin="${shared_p4_dir}/bin/simple${exe_suffix}"
    [ -x "${shared_p4_bin}" ] || {
      echo "error: shared Phase 4 output missing for --deploy: ${shared_p4_bin}" >&2
      bootstrap_abort_reason=shared-phase4-missing
      exit 1
    }
    if shared_deploy_plat=$(simple_release_platform_dir "${PLATFORM}" 2>/dev/null); then :; else
      shared_deploy_plat="${PLATFORM}"
    fi
    shared_deploy_dest="${SIMPLE_SHARED_DEPLOY_DIR:-${repo_root}/bin/release/${shared_deploy_plat}}"
    mkdir -p "${shared_deploy_dest}"
    cp -f "${shared_p4_bin}" "${shared_deploy_dest}/simple${exe_suffix}"
    chmod 0755 "${shared_deploy_dest}/simple${exe_suffix}"
    if [ -x "${shared_p4_dir}/bin/simple-debug${exe_suffix}" ]; then
      cp -f "${shared_p4_dir}/bin/simple-debug${exe_suffix}" "${shared_deploy_dest}/simple-debug${exe_suffix}"
      chmod 0755 "${shared_deploy_dest}/simple-debug${exe_suffix}"
    fi
    if [ -d "${shared_p4_dir}/bin/lib" ]; then
      mkdir -p "${shared_deploy_dest}/lib"
      for shared_dylib in \
        "${shared_p4_dir}/bin/lib"/lib*.dylib \
        "${shared_p4_dir}/bin/lib"/lib*.so* \
        "${shared_p4_dir}/bin/lib"/*.dll; do
        [ -f "${shared_dylib}" ] || continue
        shared_dylib_base=$(basename -- "${shared_dylib}")
        cp -f "${shared_dylib}" "${shared_deploy_dest}/lib/${shared_dylib_base}"
        chmod 0755 "${shared_deploy_dest}/lib/${shared_dylib_base}"
      done
    fi
    for shared_ess in simple_test_runner simple_build_runner simple_mcp_server simple_lsp_mcp_server; do
      if [ -x "${shared_p4_dir}/essentials/${shared_ess}${exe_suffix}" ]; then
        cp -f "${shared_p4_dir}/essentials/${shared_ess}${exe_suffix}" "${shared_deploy_dest}/${shared_ess}${exe_suffix}"
        chmod 0755 "${shared_deploy_dest}/${shared_ess}${exe_suffix}"
      fi
    done
    if [ "$(uname -s 2>/dev/null)" = "Darwin" ] && command -v codesign >/dev/null 2>&1; then
      if [ -d "${shared_deploy_dest}/lib" ]; then
        for shared_sign_lib in "${shared_deploy_dest}/lib/"*.dylib; do
          [ -f "${shared_sign_lib}" ] || continue
          if codesign -s - --force "${shared_sign_lib}" >/dev/null 2>&1; then :; fi
        done
      fi
      for shared_sign_bin in \
        "${shared_deploy_dest}/simple${exe_suffix}" \
        "${shared_deploy_dest}/simple-debug${exe_suffix}" \
        "${shared_deploy_dest}/simple_test_runner${exe_suffix}" \
        "${shared_deploy_dest}/simple_build_runner${exe_suffix}" \
        "${shared_deploy_dest}/simple_mcp_server${exe_suffix}" \
        "${shared_deploy_dest}/simple_lsp_mcp_server${exe_suffix}"; do
        [ -f "${shared_sign_bin}" ] || continue
        if codesign -s - --force "${shared_sign_bin}" >/dev/null 2>&1; then :; fi
      done
    fi
    echo "Deployed shared Phase 4 CLI and essentials to ${shared_deploy_dest}"
  fi
  bootstrap_verdict "ADMITTED: stage=${final_stage} mode=shared-phase3-phase4"
  bootstrap_progress_mark complete ""
  exit 0
}

if [ "${force_from_seed}" -eq 0 ] && [ "${full_bootstrap}" -eq 0 ] &&
   [ "${stop_after_seed}" -eq 0 ] && [ "${stop_after_stage2}" -eq 0 ] &&
   [ -z "${resume_stage3_output}" ] && [ -z "${resume_stage4_output}" ] &&
   [ -z "${resume_managed_output:-}" ] && [ "${diagnostic_sweep}" -eq 0 ]; then
  bootstrap_detect_req_phase="all"
  if [ "${stop_after_stage3}" -eq 1 ]; then
    bootstrap_detect_req_phase="p3"
  fi
  if bootstrap_detect_phase3_compiler "${bootstrap_detect_req_phase}"; then
    bootstrap_run_shared_phase3_phase4
  elif [ "${require_existing_phase3}" -eq 1 ]; then
    echo "error: --skip-seed requires an existing Phase 3+ pure-Simple host compiler and runtime directory, none found" >&2
    bootstrap_abort_reason=missing-phase3-compiler
    exit 2
  fi
fi

# Detect stale seed OR stale runtime library by CONTENT, not mtime.
#
# The previous check used `find -newer` (mtime). jj/git operations (reconcile,
# checkout, working-copy snapshots) routinely bump .rs mtimes WITHOUT changing
# content, which made every bootstrap spuriously recompile ~11 Rust crates
# (~5 min of pure waste; measured 2026-06-14: 286s, 0 content changes).
#
# seed_inputs_hash fingerprints everything that determines the seed binary +
# runtime library: all Rust sources, every Cargo.toml, Cargo.lock, the build
# profile/backend/features, and the rustc version. A stamp file beside the seed
# records the fingerprint of the inputs the current seed was built from; we
# rebuild only when the fingerprint differs (or is missing) — never on mtime
# churn. Any doubt (missing stamp, hash failure → empty mismatch) rebuilds: a
# stale seed would silently miscompile, which is worse than a slow build.
seed_stamp="${seed_bin}.inputs.sha256"
seed_fingerprint_details="${seed_stamp}.details.env"
seed_fingerprint_observation_details=\
"${output_dir}/rust-authority-fingerprint-current.details.env"
seed_fingerprint_tmp="${output_dir}/rust-authority-fingerprint-tmp"
seed_fingerprint_error_manifest=\
"${output_dir}/rust-authority-fingerprint-error.manifest"
seed_fingerprint_error=\
"${output_dir}/rust-authority-fingerprint-error.log"
seed_inputs_hash() {
  seed_fingerprint_phase=$1
  # Never overwrite the sidecar bound to the published stamp while deciding
  # whether that stamp is stale.  Current observations remain separate until
  # a rebuilt tuple is committed as a new immutable generation.
  # Prefer the already-resolved admitted LLVM provider's bin/ over the raw
  # ambient PATH for the authority scan inside the fingerprint: on hosts with
  # several llvm-config builds installed (e.g. msys2 LLVM 21 next to the
  # admitted LLVM 23.1.1), a bare PATH scan binds whichever llvm-config sorts
  # first and the Windows 23.1.1 admission then refuses ("found <version>").
  seed_fingerprint_search_path="${PATH}"
  if [ "${LLVM_FOUND:-0}" = "1" ] && [ -n "${LLVM_PREFIX_POSIX:-}" ]; then
    seed_fingerprint_search_path="${LLVM_PREFIX_POSIX}/bin:${PATH}"
  fi
  BOOTSTRAP_STAGE3_FINGERPRINT_DETAILS_PATH="${seed_fingerprint_observation_details}" \
  bootstrap_authority_seed_inputs_fingerprint \
    "${seed_fingerprint_phase}" "${seed_fingerprint_tmp}" \
    "${seed_fingerprint_error_manifest}" "${seed_fingerprint_error}" \
    "${repo_root}" \
    "${backend}" "${llvm_features}" "${seed_fingerprint_search_path}" "${PLATFORM}" || return 1
  # Every phase writes the same observation path, so a `post` run destroys the
  # `pre` categories at exactly the moment the pre/post comparison below needs
  # them -- the refusal could say only THAT an input changed, never WHICH.
  # Keep one copy per phase; they are ~20 lines each.
  cp -f "${seed_fingerprint_observation_details}" \
    "${seed_fingerprint_observation_details}.${seed_fingerprint_phase}" \
    2>/dev/null || :
}
seed_stale=0
rust_rebuilt=0
compiler_backfill_rebuilt=0
if [ -z "${bootstrap_stage2_parent_runtime}" ] &&
   [ -e "${rust_authority_current_marker}.transaction" ]; then
  bootstrap_acquire_rust_authority || exit 1
  bootstrap_authority_recover_or_refuse "${full_bootstrap}" \
    "${rust_authority_generation_root}" "${rust_authority_current_marker}" \
    "${rust_authority_compatibility_path}" \
    "${rust_target_lock_handle}" || {
    if [ "${full_bootstrap}" -eq 0 ]; then
      echo "error: Rust authority publication is incomplete; run --full-bootstrap to recover" >&2
    else
      echo "error: full bootstrap could not recover Rust authority publication" >&2
    fi
    exit 1
  }
  bootstrap_release_rust_authority || exit 1
fi
# (content-hash staleness gate runs below, after backend/llvm_features settle)

# Detect an admitted LLVM 23.1 provider for LLVM backends.
llvm_features=""
if [ "${backend}" = "llvm-lib" ] || [ "${backend}" = "llvm" ]; then
  # LLVM is resolved once by the shared platform interface
  # (scripts/setup/platform-detect.shs, sourced above), which also exports the
  # LLVM_SYS_231_PREFIX used by the Rust build and the runtime's LLVM path.
  if [ "${LLVM_FOUND:-0}" = "1" ]; then
    if [ "$LLVM_VERSION" != 23 ]; then
      echo "error: LLVM backend requires admitted LLVM 23.1, found LLVM ${LLVM_VERSION}" >&2
      exit 1
    fi
    echo "LLVM ${LLVM_VERSION} found: ${LLVM_PREFIX} (provider: ${LLVM_PROVIDER_KIND:-shared}, lib: ${LLVM_LIB})"
    # llvm-config --prefix reports a native spelling (on Windows a C:/... path);
    # consumers that validate POSIX absolute path lists (the seed-input
    # fingerprint) or scan PATH entries need the POSIX form. LLVM_PREFIX
    # itself stays native for the Rust/llvm-sys binding.
    LLVM_PREFIX_POSIX="${LLVM_PREFIX}"
    case "${LLVM_PREFIX_POSIX}" in
      [A-Za-z]:[\\/]*)
        LLVM_PREFIX_POSIX=$(cygpath -u "${LLVM_PREFIX_POSIX}") || {
          echo "error: cannot normalize LLVM prefix ${LLVM_PREFIX}" >&2
          exit 1
        } ;;
    esac
    export LLVM_PREFIX_POSIX
    # The Rust seed's llvm-sys pins one LLVM major (180 -> LLVM 18), while the
    # pure-Simple llvm backend loads LLVM-C.dll directly and tolerates any
    # recent C API. On hosts whose LLVM major differs from the llvm-sys pin,
    # set SIMPLE_BOOTSTRAP_RUST_LLVM=0 to keep LLVM for the pure-Simple
    # backends and build the seed without the llvm feature (the seed does not
    # need it to drive the bootstrap).
    if [ "${SIMPLE_BOOTSTRAP_RUST_LLVM:-1}" = "1" ]; then
      llvm_features="--features llvm"
    else
      llvm_features=""
      echo "LLVM ${LLVM_VERSION} reserved for the pure-Simple backends (SIMPLE_BOOTSTRAP_RUST_LLVM=0; Rust seed builds without the llvm feature)"
    fi
    # macOS needs LIBRARY_PATH for zstd and other Homebrew libs
    if [ "${host_os}" = "Darwin" ]; then
      brew_prefix="$(brew --prefix 2>/dev/null || true)"
      if [ -n "${brew_prefix}" ]; then
        export HOMEBREW_PREFIX="${brew_prefix}"
        export LIBRARY_PATH="${LIBRARY_PATH:+${LIBRARY_PATH}:}${brew_prefix}/lib"
      fi
    fi
  else
    echo "error: admitted LLVM 23 (any 23.x.y) not found (shared platform detection: scripts/setup/platform-detect.shs, versions: ${LLVM_VERSIONS:-23})" >&2
    echo "error: install LLVM or select --backend=cranelift explicitly" >&2
    exit 1
  fi
fi

# Stage 2 native-build admits a Darwin action only with an explicit SDK and
# deployment target (compile_targets.spl, darwin-deployment-or-sdk-missing).
# Default both to the host macOS SDK; an explicit caller value wins.
if [ "${host_os}" = "Darwin" ]; then
  export SDKROOT="${SDKROOT:-$(xcrun --sdk macosx --show-sdk-path 2>/dev/null || true)}"
  export MACOSX_DEPLOYMENT_TARGET="${MACOSX_DEPLOYMENT_TARGET:-$(xcrun --sdk macosx --show-sdk-version 2>/dev/null || true)}"
fi

# Content-hash staleness gate (see seed_inputs_hash above). Runs here so the
# backend/features are final before they enter the fingerprint. If the seed or
# runtime library is missing, the cargo branch below rebuilds regardless.
# Bind Windows GNU Cargo tools before the pre-build fingerprint. The same
# exported canonical paths pass into Cargo and remain present for the post and
# commit fingerprints, so tool-name spelling cannot create input drift.
cc_abs=""
if [ "${os}" = windows ] && [ "${PLATFORM_ABI}" = gnu ]; then
  cc_abs=$(bootstrap_stage3_target_c_compiler "${PLATFORM}") || {
    echo "error: no C compiler found for Rust authority target ${PLATFORM}" >&2
    exit 1
  }
  mingw_tools=$(bootstrap_stage3_windows_gnu_cargo_tools "${cc_abs}") || {
    echo "error: could not resolve canonical Windows GNU Cargo tools" >&2
    exit 1
  }
  mingw_linker=$(printf '%s\n' "${mingw_tools}" | sed -n 's/^linker=//p')
  mingw_cc=$(printf '%s\n' "${mingw_tools}" | sed -n 's/^cc=//p')
  mingw_ar=$(printf '%s\n' "${mingw_tools}" | sed -n 's/^ar=//p')
  mingw_target=x86_64-w64-windows-gnu
  mingw_cflags=--target=${mingw_target}
  mingw_rustflags="-C link-arg=--target=${mingw_target}"
  [ -n "${mingw_linker}" ] && [ -n "${mingw_cc}" ] && [ -n "${mingw_ar}" ] || {
    echo "error: incomplete Windows GNU Cargo tool authority" >&2
    exit 1
  }
  # Cargo builds the seed as x86_64-pc-windows-gnullvm (PLATFORM_RUST_TRIPLE):
  # its std links compiler-rt + libunwind natively, so no libgcc is needed.
  mingw_rustflags="${mingw_rustflags} -C link-arg=-fuse-ld=lld"
  # LLVM's SDK may share its library directory with a different MinGW CRT.
  # Rust link-search paths precede Clang's defaults, so bind this driver's CRT
  # first rather than letting LLVM's dependency metadata select SDK CRT files.
  mingw_crt_archive=$("${mingw_linker}" --target="${mingw_target}" \
    --print-file-name=libmingw32.a) || exit 1
  mingw_crt_archive=$(printf '%s\n' "${mingw_crt_archive}" | tr -d '\r') || exit 1
  mingw_crt_archive=$(cygpath -m "${mingw_crt_archive}") || exit 1
  mingw_crt_libdir=$(dirname "${mingw_crt_archive}")
  [ -s "${mingw_crt_archive}" ] && [ -s "${mingw_crt_libdir}/libmingwex.a" ] || {
    echo "error: Windows GNU C driver did not resolve its MinGW CRT archives" >&2
    exit 1
  }
  mingw_rustflags="-Lnative=${mingw_crt_libdir} ${mingw_rustflags}"
  # Cargo's ordinary RUSTFLAGS strings split on whitespace. Preserve native
  # paths containing spaces with its unit-separated encoding, including all
  # canonical target/link arguments. Ambient flags retain their precedence.
  mingw_encoded_rustflags=$(printf '%s\037%s\037%s\037%s\037%s' \
    "-Lnative=${mingw_crt_libdir}" -C "link-arg=--target=${mingw_target}" \
    -C link-arg=-fuse-ld=lld)
  mingw_ambient_encoded=${CARGO_ENCODED_RUSTFLAGS:-}
  if [ "${CARGO_ENCODED_RUSTFLAGS+x}" != x ] && [ -n "${RUSTFLAGS:-}" ]; then
    mingw_ambient_encoded=$(printf '%s' "${RUSTFLAGS}" | awk '
      BEGIN { RS="[ \t\r\n]+" }
      length($0) { if (n++) printf "\037"; printf "%s", $0 }
    ')
  fi
  if [ -n "${mingw_ambient_encoded}" ]; then
    mingw_encoded_rustflags="${mingw_encoded_rustflags}$(printf '\037')${mingw_ambient_encoded}"
  fi
  export CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER="${mingw_linker}"
  export CC_x86_64_pc_windows_gnullvm="${mingw_cc}"
  export AR_x86_64_pc_windows_gnullvm="${mingw_ar}"
  export CFLAGS_x86_64_pc_windows_gnullvm="${mingw_cflags}"
  export CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_RUSTFLAGS="${mingw_rustflags}"
  # Normal bootstrap and --full-bootstrap share the same Windows GNU linker
  # owner. Bind CC before fingerprinting so both modes reach the canonical
  # Clang C-driver authority.
  bootstrap_windows_cc_env="CC=${mingw_cc}"
  CC=${mingw_cc}
  export CC
fi
# Bind the Windows MSVC Stage 2 C compiler and SDK environment in both normal
# and full bootstrap modes. The stage 2 argument list carries each assignment
# as one quoted word: CC commonly contains `C:/Program Files/...`, and the
# admitted environment contract requires INCLUDE, LIB, and LIBPATH by name
# even when LIBPATH is empty.
if [ "${os}" = windows ] && [ "${PLATFORM_ABI}" = msvc ]; then
  cc_abs=$(bootstrap_stage3_target_c_compiler "${PLATFORM}") || {
    echo "error: no C compiler found for bootstrap target ${PLATFORM}" >&2
    exit 1
  }
  bootstrap_windows_cc_env="CC=${cc_abs}"
  bootstrap_windows_include_env="INCLUDE=${INCLUDE:-}"
  bootstrap_windows_lib_env="LIB=${LIB:-}"
  bootstrap_windows_libpath_env="LIBPATH=${LIBPATH:-}"
  CC=${cc_abs}
  export CC
fi
seed_inputs_fingerprint=not-used-by-admitted-stage4-resume
if [ -z "${resume_stage4_output}" ] && [ -z "${bootstrap_stage2_parent_runtime}" ]; then
  bootstrap_progress_mark fingerprint ""
  bootstrap_step_mark fingerprint-start
  seed_inputs_fingerprint=$(seed_inputs_hash pre) || {
    echo "error: failed to fingerprint Rust seed inputs" >&2
    exit 1
  }
  bootstrap_step_mark seed-inputs-hash-pre
fi
if [ -z "${resume_stage4_output}" ] && [ -z "${bootstrap_stage2_parent_runtime}" ] &&
   [ -x "${seed_bin}" ] && [ -f "${native_all_lib}" ]; then
  if ! bootstrap_stage3_verify_seed_stamp "${seed_stamp}" \
    "${seed_inputs_fingerprint}" "${seed_bin}" "${native_all_lib}" \
    "${compiler_backfill_lib}"; then
    seed_stale=1
    if [ "${full_bootstrap}" -eq 1 ]; then
      echo "Seed/runtime stale (recorded seed input fingerprint changed). Full bootstrap will rebuild Rust."
    else
      if [ "${SIMPLE_ALLOW_STALE_RUST_SEED:-0}" = "1" ]; then
        echo "WARNING: Seed/runtime stale, not --full-bootstrap; reusing the stale Rust seed because SIMPLE_ALLOW_STALE_RUST_SEED=1. Both runtime-side fixes under src/compiler_rust/runtime/** and compiler-side fixes under src/compiler_rust/compiler/** compiled into Stage 2 are NOT in this build (for example, pre-b5432743bec seeds miscompile Dict.clear() so Stage 2 run leaks recycled scopes). The new Stage 2 will still be refused if check-stage2-interp-scope-reuse fails." >&2
      else
        echo "error: Seed/runtime stale (recorded seed input fingerprint changed) and this is not --full-bootstrap. Refusing to reuse the stale Rust runtime archive: runtime-side edits would be silent no-ops (stage3_links_stale_rust_runtime_archive_runtime_fixes_are_noops_2026-08-17). Re-run with --full-bootstrap, or set SIMPLE_ALLOW_STALE_RUST_SEED=1 to override explicitly." >&2
        exit 1
      fi
    fi
  else
    echo "Seed/runtime current (input content hash matches); skipping Rust rebuild."
  fi
fi
bootstrap_step_mark seed-stale-check

if [ "${full_bootstrap}" -eq 1 ]; then
  rust_authority_root="${output_dir}/rust-authority-${seed_inputs_fingerprint}"
  # rust_authority_target/profile_dir are computed further below, once the
  # Rust toolchain and LLVM authorities are resolved: the shared
  # CARGO_TARGET_DIR is keyed by build CONFIGURATION (rustc/cargo identity,
  # target, backend/features, LLVM version, C toolchain), not by
  # seed_inputs_fingerprint (which also hashes source content) -- see
  # bootstrap_authority_rust_build_config_key in bootstrap-authority-wiring.shs.
  rust_authority_home="${rust_authority_root}/home"
  rust_authority_cargo_home="${rust_authority_root}/cargo-home"
  rust_authority_tmp="${rust_authority_root}/tmp"
  rust_toolchain_authority=$(
    bootstrap_stage3_resolve_rust_toolchain "${repo_root}" "${PATH}"
  ) || {
    echo "error: could not resolve canonical Rust toolchain" >&2
    exit 1
  }
  bootstrap_step_mark rust-toolchain-resolve
  rust_sysroot=$(
    printf '%s\n' "${rust_toolchain_authority}" |
      sed -n 's/^rust-sysroot=//p'
  )
  rustc_abs=$(
    printf '%s\n' "${rust_toolchain_authority}" |
      sed -n 's/^rustc-path=//p'
  )
  cargo_abs=$(
    printf '%s\n' "${rust_toolchain_authority}" |
      sed -n 's/^cargo-path=//p'
  )
  rust_authority_dylib="${rust_authority_root}/rust-helper-lib-$(
    printf '%s\n' "${rust_toolchain_authority}" | sed -n 's/^rust-llvm-dylib-sha256=//p'
  )"
  [ -x "${rustc_abs}" ] && [ -x "${cargo_abs}" ] || {
    echo "error: Rust toolchain binaries missing under sysroot: ${rust_sysroot}" >&2
    exit 1
  }
  if [ -z "${cc_abs}" ]; then
    cc_abs=$(bootstrap_stage3_target_c_compiler "${PLATFORM}") || {
      echo "error: no C compiler found for Rust authority target ${PLATFORM}" >&2
      exit 1
    }
  fi
  if [ "${os}" != windows ] || [ "${PLATFORM_ABI}" != gnu ]; then
    mingw_linker="${CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER:-clang}"
    mingw_cc="${CC_x86_64_pc_windows_gnullvm:-clang}"
    mingw_ar="${AR_x86_64_pc_windows_gnullvm:-llvm-ar}"
    mingw_cflags="${CFLAGS_x86_64_pc_windows_gnullvm:-}"
    mingw_rustflags="${CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_RUSTFLAGS:-}"
  fi
  windows_include="${INCLUDE:-}"
  windows_lib="${LIB:-}"
  windows_libpath="${LIBPATH:-}"
  # MSYS / Git Bash exports the Windows names in UPPER CASE (SYSTEMROOT,
  # SYSTEMDRIVE, PROGRAMDATA); the mixed-case spellings a native cmd shell has
  # are absent, so reading only those captured EMPTY and the hermetic `env -i`
  # below handed the toolchain a Windows-less environment.
  windows_system_root="${SystemRoot:-${SYSTEMROOT:-${WINDIR:-${windir:-}}}}"
  # SystemDrive is REQUIRED for the MSVC lane. Without it every drive-rooted
  # LIB entry fails to resolve and link.exe reports `LNK1181: cannot open
  # input file 'kernel32.lib'` even though LIB is correct and the file exists
  # (bisected 2026-08-24: adding SystemDrive alone flips the identical rustc
  # invocation from exit 1 to exit 0). ProgramData is forwarded for the same
  # class of drive-rooted resolution.
  windows_system_drive="${SystemDrive:-${SYSTEMDRIVE:-}}"
  windows_program_data="${ProgramData:-${PROGRAMDATA:-}}"
  windows_temp="${TEMP:-${rust_authority_tmp}}"
  # The shared platform detection above already resolved and admitted the LLVM
  # provider (honoring host config), so put its bin/ ahead of the ambient PATH
  # for the authority scan: on hosts with several llvm-config builds installed
  # (e.g. msys2 LLVM 21 next to the admitted LLVM 23.1.1), a bare PATH scan
  # binds whichever llvm-config sorts first and the Windows 23.1.1 admission
  # then refuses with "found <other version>".
  rust_llvm_search_path="${PATH}"
  if [ "${LLVM_FOUND:-0}" = "1" ] && [ -n "${LLVM_PREFIX_POSIX:-}" ]; then
    rust_llvm_search_path="${LLVM_PREFIX_POSIX}/bin:${PATH}"
  fi
  rust_llvm_authority=$(
    bootstrap_stage3_resolve_llvm_build_authority \
      "${rust_llvm_search_path}" "${llvm_features}"
  ) || {
    echo "error: could not resolve deterministic LLVM build authority" >&2
    exit 1
  }
  rust_llvm_status=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-build-status=//p'
  )
  rust_llvm_major=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-major=//p'
  )
  rust_llvm_prefix=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-prefix=//p'
  )
  rust_llvm_version=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-version=//p'
  )
  rust_llvm_link_kind=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-link-kind=//p'
  )
  rust_llvm_clang_cl_path=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-clang-cl-path=//p'
  )
  rust_llvm_clang_cl_version=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-clang-cl-version=//p'
  )
  rust_llvm_sdkroot=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-sdkroot=//p'
  )
  rust_llvm_homebrew_prefix=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-homebrew-prefix=//p'
  )
  rust_llvm_library_path=$(
    printf '%s\n' "${rust_llvm_authority}" |
      sed -n 's/^llvm-library-path=//p'
  )
  if [ "${rust_llvm_status}" = enabled ]; then
    [ "${rust_llvm_major}" = 23 ] || {
      echo "error: Rust LLVM authority must be major 23, got ${rust_llvm_major}" >&2
      exit 1
    }
    if [ -n "${rust_llvm_version}" ] &&
       ! _llvm23_version_admitted "${rust_llvm_version}"; then
      echo "error: Rust LLVM authority has unadmitted LLVM version ${rust_llvm_version} (major 23 required)" >&2
      exit 1
    fi
    if [ "${os}" = windows ] &&
       [ "${rust_llvm_link_kind}" != dynamic-c-api ]; then
      echo "error: Windows Rust LLVM authority must use dynamic-c-api" >&2
      exit 1
    fi
    if [ "${os}" = windows ] && [ "${PLATFORM_ABI}" = msvc ]; then
      [ -x "${rust_llvm_clang_cl_path}" ] || {
        echo "error: Windows Rust LLVM authority lacks physical clang-cl: ${rust_llvm_clang_cl_path}" >&2
        exit 1
      }
      _llvm23_version_admitted "${rust_llvm_clang_cl_version:-unknown}" || {
        echo "error: Windows Rust LLVM authority must bind clang-cl 23.x, got ${rust_llvm_clang_cl_version:-unknown}" >&2
        exit 1
      }
      # Keep the C ABI owner in the same immutable LLVM 23.1.1 package as
      # llvm-config and LLVM-C. An ambient clang-cl is never carried forward.
      cc_abs=${rust_llvm_clang_cl_path}
      bootstrap_windows_cc_env="CC=${cc_abs}"
      CC=${cc_abs}
      export CC
    fi
    rust_llvm_path="${rust_llvm_prefix}/bin:${PATH}"
  fi
  bootstrap_step_mark rust-llvm-authority-resolve

  # Compute the shared CARGO_TARGET_DIR now that every build-configuration
  # input (toolchain identity, target, backend/features, LLVM version, C
  # toolchain) has settled -- see bootstrap_authority_rust_build_config_key
  # in bootstrap-authority-wiring.shs for exactly what is folded in and why.
  # --verbose (not bare --version) is required: it is what actually carries
  # the commit hash, host tuple and rustc's embedded LLVM version.
  rust_authority_rustc_version=$("${rustc_abs}" --version --verbose) || {
    echo "error: could not query Rust seed toolchain identity" >&2
    exit 1
  }
  rust_authority_cargo_version=$("${cargo_abs}" --version) || {
    echo "error: could not query Cargo seed toolchain identity" >&2
    exit 1
  }
  rust_authority_cargo_config_sha256=$(
    bootstrap_stage3_hash_file \
      "${repo_root}/src/compiler_rust/.cargo/config.toml"
  ) || {
    echo "error: could not hash src/compiler_rust/.cargo/config.toml" >&2
    exit 1
  }
  # toolchain_extra: THE definitive list of every OTHER input folded into the
  # shared-target-dir config key, kept next to this assembly so the two
  # cannot drift (bootstrap_authority_rust_build_config_key's header comment
  # points back here rather than duplicating this list). Each of these can
  # change a Cargo build's output bytes for fixed-name artifacts:
  #   - simple_abi_cflags: forwarded as CFLAGS (SIMPLE_ABI_VERSION defines).
  #   - mingw_linker/cc/ar/cflags/rustflags: the resolved Windows-GNU C
  #     toolchain and its per-target RUSTFLAGS.
  #   - CXX (non-Windows only), AR/LD/LLVM_CONFIG: forwarded verbatim into the
  #     Cargo environment by run_rust_authority_env whenever ambiently set.
  #   - rust_llvm_prefix (LLVM_SYS_231_PREFIX) and rust_llvm_link_kind
  #     (static vs dynamic-c-api): which LLVM install/link mode Cargo builds
  #     LLVM-dependent crates against.
  #   - RUSTFLAGS, the macOS CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS
  #     passthrough, and CARGO_ENCODED_RUSTFLAGS: ambient rustflags that can
  #     reach Cargo (directly, or via run_rust_authority_env's macOS branch).
  #   - SDKROOT/MACOSX_DEPLOYMENT_TARGET/INCLUDE/LIB: header/library search paths a build script's
  #     compiled objects depend on.
  #   - a sha256 of src/compiler_rust/.cargo/config.toml's contents (registry
  #     replacement, vendor directory, any [build] settings it carries).
  rust_authority_cxx=${CXX:-}
  if [ "${os}" = windows ]; then rust_authority_cxx=; fi
  rust_authority_toolchain_extra="cc=${cc_abs};macos_deployment_target=${MACOSX_DEPLOYMENT_TARGET:-};mingw_linker=${mingw_linker:-};mingw_cc=${mingw_cc:-};mingw_ar=${mingw_ar:-};mingw_cflags=${mingw_cflags:-};mingw_rustflags=${mingw_rustflags:-};mingw_encoded_rustflags=${mingw_encoded_rustflags:-};abi_cflags=${simple_abi_cflags:-};cxx=${rust_authority_cxx};ar_env=${AR:-};ld_env=${LD:-};llvm_config_env=${LLVM_CONFIG:-};llvm_sys_231_prefix=${rust_llvm_prefix:-};llvm_link_kind=${rust_llvm_link_kind:-};rustflags=${RUSTFLAGS:-};darwin_rustflags=${CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS:-};encoded_rustflags=${CARGO_ENCODED_RUSTFLAGS:-};sdkroot=${SDKROOT:-${rust_llvm_sdkroot:-}};include=${windows_include:-};lib=${windows_lib:-};cargo_config_sha256=${rust_authority_cargo_config_sha256}"
  rust_authority_config_key=$(
    bootstrap_authority_rust_build_config_key \
      "${rust_authority_rustc_version}" "${rust_authority_cargo_version}" \
      "${PLATFORM}" "${backend}" "${llvm_features}" "${rust_llvm_version:-}" \
      "${rust_authority_toolchain_extra}"
  ) || {
    echo "error: could not compute Rust build configuration key" >&2
    exit 1
  }
  rust_authority_target=$(bootstrap_authority_rust_cargo_target \
    "${repo_root}" "${os}" "${seed_inputs_fingerprint}" \
    "${rust_authority_root}" "${rust_authority_config_key}" \
    "${rust_shared_cache_root}") || exit 1
  rust_authority_profile_dir="${rust_authority_target}/${PLATFORM_RUST_TRIPLE}/bootstrap"
  echo "rust_cargo_cache_root=${rust_shared_cache_root:-default}"
  echo "rust_cargo_config_key=${rust_authority_config_key}"
  echo "rust_cargo_target_dir=${rust_authority_target}"
fi
bootstrap_step_mark rust-authority-target-key

rust_authority_workspace_prepared=0
prepare_rust_authority_workspace() {
  if [ "${rust_authority_workspace_prepared}" -eq 1 ]; then
    return 0
  fi

  bootstrap_stage3_preflight_generation_storage "${rust_authority_generation_root}" || return 1

  # Both the authority root and Cargo target bind every Rust seed input.
  # Preserve its Cargo target so an interrupted/retried build with the same
  # fingerprint can reuse dependency artifacts. Ephemeral HOME/config/tmp state
  # is recreated below; a changed fingerprint selects a different root.
  rm -rf "${rust_authority_home}" "${rust_authority_cargo_home}" \
    "${rust_authority_tmp}"
  mkdir -p "${rust_authority_target}" "${rust_authority_home}" \
    "${rust_authority_cargo_home}" "${rust_authority_tmp}"
  vendored_sources_absolute=$(
    CDPATH= cd -- "${repo_root}/src/compiler_rust/vendor" && pwd -P
  )
  if [ "${os}" = "windows" ]; then
    # env -i strips TMP, while MSYS may expose TEMP as /tmp. Native MSVC
    # needs a Windows path; keep its temporary files in this authority scope.
    windows_temp=$(cygpath -m "$(absolute_path "${rust_authority_tmp}")") || {
      echo "error: could not convert Rust authority temporary path for Windows" >&2
      exit 1
    }
    [ -n "${windows_system_root}" ] || {
      echo "error: Windows SystemRoot is missing from the build environment" >&2
      exit 1
    }
    windows_system_root=$(cygpath -m "${windows_system_root}") || exit 1
    vendored_sources_absolute=$(cygpath -m "${vendored_sources_absolute}") || {
      echo "error: could not convert vendored Cargo source path for Windows" >&2
      exit 1
    }
  fi
  cargo_authority_config="${rust_authority_cargo_home}/config.toml"
  awk -v vendored_sources="${vendored_sources_absolute}" '
    {
      config_line = $0
      sub(/\r$/, "", config_line)
    }
    config_line == "directory = \"vendor\"" {
      print "directory = \"" vendored_sources "\""
      replaced += 1
      next
    }
    { print }
    END { if (replaced != 1) exit 1 }
  ' "${repo_root}/src/compiler_rust/.cargo/config.toml" \
    >"${cargo_authority_config}" || {
    echo "error: could not create private offline Cargo configuration" >&2
    exit 1
  }
  if [ "${os}" = macos ]; then
    bootstrap_stage3_rust_macos_helper_prepare \
      "${rust_toolchain_authority}" "${rust_authority_dylib}" || {
      echo "error: Rust macOS helper/library authority invalid" >&2
      exit 1
    }
    printf '%s\n' "${rust_toolchain_authority}" \
      >"${rust_authority_root}/rust-toolchain-authority.env"
    if printf '%s\n' "${rust_toolchain_authority}" | grep -qx 'rust-helper-library-mode=private-dylib'; then
      printf 'rust-helper-capsule-path=%s\nrust-helper-copied-dylib-sha256=%s\n' \
        "${rust_authority_dylib}" \
        "$(bootstrap_stage3_hash_file "${rust_authority_dylib}/libLLVM.dylib")" \
        >>"${rust_authority_root}/rust-toolchain-authority.env"
    else
      printf 'rust-helper-capsule-path=absent\nrust-helper-copied-dylib-sha256=absent\n' \
        >>"${rust_authority_root}/rust-toolchain-authority.env"
    fi
  fi
  rust_authority_workspace_prepared=1
}

# Forward only explicitly selected tools; unset tools keep target-aware Cargo
# defaults (notably clang-cl and llvm-lib on Windows MSVC).
run_rust_authority_env() {
  rust_env_log=$1
  shift
  if [ "${os}" = windows ] && [ "${PLATFORM_ABI}" = gnu ] &&
      [ -n "${mingw_encoded_rustflags:-}" ]; then
    set -- "CARGO_ENCODED_RUSTFLAGS=${mingw_encoded_rustflags}" "$@"
  fi
  if [ "${rust_env_log}" = bootstrap-preflight ] && [ -n "${rust_shared_cache_root}" ]; then
    set -- "SIMPLE_BOOTSTRAP_RUST_CARGO_CACHE_ROOT=${rust_shared_cache_root}" "$@"
  fi
  # Preflight must capture the same materialized Windows authority dialect as
  # the parent before/after snapshots. env -i otherwise silently drops it.
  if [ "$rust_env_log" = bootstrap-preflight ] && [ "${os}" = windows ] &&
      [ -n "${SIMPLE_WINDOWS_MATERIALIZED_LINKS_RECEIPT:-}" ]; then
    set -- "SIMPLE_WINDOWS_MATERIALIZED_LINKS_RECEIPT=$SIMPLE_WINDOWS_MATERIALIZED_LINKS_RECEIPT" "$@"
  fi
  # Preserve an explicit bounded consumer budget through preflight's env -i.
  # The native consumer still validates the value and enforces its ceiling.
  if [ "$rust_env_log" = bootstrap-preflight ] && [ "${os}" = windows ] &&
      [ -n "${BOOTSTRAP_STAGE3_GIT_MAX_MILLISECONDS:-}" ]; then
    set -- "BOOTSTRAP_STAGE3_GIT_MAX_MILLISECONDS=$BOOTSTRAP_STAGE3_GIT_MAX_MILLISECONDS" "$@"
  fi
  # Preserve an explicit disk floor through preflight's env -i: the check
  # reads MIN_FREE_GB / SIMPLE_BOOTSTRAP_MIN_FREE_GB, and the sanitized
  # environment otherwise silently drops both (preflight then enforces the
  # 20 GiB default on hosts the wrapper explicitly relaxed).
  if [ "$rust_env_log" = bootstrap-preflight ] &&
      [ -n "${SIMPLE_BOOTSTRAP_MIN_FREE_GB:-}" ]; then
    set -- "MIN_FREE_GB=$SIMPLE_BOOTSTRAP_MIN_FREE_GB" "$@"
  fi
  if [ "${os}" != windows ] && [ "${CXX+x}" = x ]; then set -- "CXX=$CXX" "$@"; fi
  if [ "${AR+x}" = x ]; then set -- "AR=$AR" "$@"; fi
  if [ "${LD+x}" = x ]; then set -- "LD=$LD" "$@"; fi
  if [ "${LLVM_CONFIG+x}" = x ]; then set -- "LLVM_CONFIG=$LLVM_CONFIG" "$@"; fi
  if [ "${os}" != macos ] && [ "${RUSTFLAGS+x}" = x ]; then
    set -- "RUSTFLAGS=$RUSTFLAGS" "$@"
  fi
  if [ "${os}" = macos ]; then
    # Without this the C objects in the runtime archives target the SDK version.
    if [ -n "${MACOSX_DEPLOYMENT_TARGET:-}" ]; then
      set -- "MACOSX_DEPLOYMENT_TARGET=${MACOSX_DEPLOYMENT_TARGET}" "$@"
    fi
    bootstrap_stage3_rust_macos_helper_validate \
      "${rust_toolchain_authority}" "${rust_authority_dylib}" || return 1
    for rust_env_arg in "$@"; do
      case "$rust_env_arg" in DYLD_*=*) echo 'error: unadmitted Rust DYLD assignment' >&2; return 1 ;; esac
    done
    if printf '%s\n' "${rust_toolchain_authority}" | grep -qx 'rust-helper-library-mode=private-dylib'; then
      set -- "DYLD_LIBRARY_PATH=${rust_authority_dylib}" "$@"
    fi
    set -- "CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER=${CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER:-$cc_abs}" "$@"
    if [ "${CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS+x}${RUSTFLAGS+x}" != '' ]; then
      set -- "CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS=${CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS:-${RUSTFLAGS:-}}" "$@"
    fi
  fi
  run_logged "$rust_env_log" env -i "$@"
  if [ "${os}" = macos ]; then
    bootstrap_stage3_rust_macos_helper_validate \
      "${rust_toolchain_authority}" "${rust_authority_dylib}" || return 1
    if grep -Fq 'stripping debug info with `rust-objcopy` failed' \
      "${log_dir}/${rust_env_log}.log"; then
      echo "error: Rust objcopy stripping failed despite Cargo success" >&2
      return 1
    fi
  fi
}

run_rust_authority_cargo() {
  rust_cargo_log=$1
  rust_cargo_lto=$2
  shift 2
  if [ "${os}" = windows ]; then
    set -- "$@" --target "${PLATFORM_RUST_TRIPLE}"
  fi
  run_rust_authority_command "$rust_cargo_log" "$rust_cargo_lto" "${cargo_abs}" "$@"
}

run_rust_authority_command() {
  bootstrap_acquire_shared_rust_cargo_cache || return 1
  # Cargo outputs are shared across output roots on Windows. Acquire the
  # existing authority lock before even preparing the workspace, and retain
  # it across every Cargo call, immutable snapshot, publication and runtime
  # normalization. Lock order stays output -> authority; later acquisitions
  # revalidate this same handle instead of trying to acquire a second lock.
  if [ "${os}" = windows ] || [ -n "${rust_shared_cache_root}" ]; then
    bootstrap_acquire_rust_authority || return 1
  fi
  rust_authority_log=$1
  rust_authority_lto=$2
  shift 2
  if [ -n "${progress_log}" ]; then
    case "${rust_authority_log}" in
      bootstrap-preflight) rust_authority_milestone=bootstrap-preflight ;;
      *) rust_authority_milestone="rust-${rust_authority_log}" ;;
    esac
    bootstrap_progress_mark "${rust_authority_milestone}" \
      "$(absolute_path "${log_dir}/${rust_authority_log}.log")"
  fi
  prepare_rust_authority_workspace || return 1
  if [ "${rust_llvm_status:-disabled}" = enabled ]; then
    if [ "${rust_authority_lto}" = off ]; then
      run_rust_authority_env "${rust_authority_log}" \
        HOME="$(absolute_path "${rust_authority_home}")" \
        CARGO_HOME="$(absolute_path "${rust_authority_cargo_home}")" \
        CARGO_TARGET_DIR="$(absolute_path "${rust_authority_target}")" \
        TMPDIR="$(absolute_path "${rust_authority_tmp}")" PATH="${rust_llvm_path}" \
        RUSTC="${rustc_abs}" CC="${cc_abs}" CFLAGS="${simple_abi_cflags}" CARGO_BUILD_JOBS="${jobs}" LC_ALL=C LANG=C \
        CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER="${mingw_linker}" \
        CC_x86_64_pc_windows_gnullvm="${mingw_cc}" \
        AR_x86_64_pc_windows_gnullvm="${mingw_ar}" \
        CFLAGS_x86_64_pc_windows_gnullvm="${mingw_cflags}" \
        CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_RUSTFLAGS="${mingw_rustflags}" \
        INCLUDE="${windows_include}" LIB="${windows_lib}" \
        LIBPATH="${windows_libpath}" SystemRoot="${windows_system_root}" SystemDrive="${windows_system_drive}" ProgramData="${windows_program_data}" \
        TEMP="${windows_temp}" TMP="${windows_temp}" \
        "LLVM_SYS_231_PREFIX=${rust_llvm_prefix}" \
        "HOMEBREW_PREFIX=${rust_llvm_homebrew_prefix}" \
        "LIBRARY_PATH=${rust_llvm_library_path}" \
        "SDKROOT=${rust_llvm_sdkroot}" CARGO_PROFILE_BOOTSTRAP_LTO=off \
        "$@"
    else
      run_rust_authority_env "${rust_authority_log}" \
        HOME="$(absolute_path "${rust_authority_home}")" \
        CARGO_HOME="$(absolute_path "${rust_authority_cargo_home}")" \
        CARGO_TARGET_DIR="$(absolute_path "${rust_authority_target}")" \
        TMPDIR="$(absolute_path "${rust_authority_tmp}")" PATH="${rust_llvm_path}" \
        RUSTC="${rustc_abs}" CC="${cc_abs}" CFLAGS="${simple_abi_cflags}" CARGO_BUILD_JOBS="${jobs}" LC_ALL=C LANG=C \
        CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER="${mingw_linker}" \
        CC_x86_64_pc_windows_gnullvm="${mingw_cc}" \
        AR_x86_64_pc_windows_gnullvm="${mingw_ar}" \
        CFLAGS_x86_64_pc_windows_gnullvm="${mingw_cflags}" \
        CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_RUSTFLAGS="${mingw_rustflags}" \
        INCLUDE="${windows_include}" LIB="${windows_lib}" \
        LIBPATH="${windows_libpath}" SystemRoot="${windows_system_root}" SystemDrive="${windows_system_drive}" ProgramData="${windows_program_data}" \
        TEMP="${windows_temp}" TMP="${windows_temp}" \
        "LLVM_SYS_231_PREFIX=${rust_llvm_prefix}" \
        "HOMEBREW_PREFIX=${rust_llvm_homebrew_prefix}" \
        "LIBRARY_PATH=${rust_llvm_library_path}" \
        "SDKROOT=${rust_llvm_sdkroot}" \
        "$@"
    fi
  elif [ "${rust_authority_lto}" = off ]; then
    run_rust_authority_env "${rust_authority_log}" \
      HOME="$(absolute_path "${rust_authority_home}")" \
      CARGO_HOME="$(absolute_path "${rust_authority_cargo_home}")" \
      CARGO_TARGET_DIR="$(absolute_path "${rust_authority_target}")" \
      TMPDIR="$(absolute_path "${rust_authority_tmp}")" PATH="${PATH}" \
      RUSTC="${rustc_abs}" CC="${cc_abs}" CFLAGS="${simple_abi_cflags}" CARGO_BUILD_JOBS="${jobs}" LC_ALL=C LANG=C \
      CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER="${mingw_linker}" \
      CC_x86_64_pc_windows_gnullvm="${mingw_cc}" \
      AR_x86_64_pc_windows_gnullvm="${mingw_ar}" \
      CFLAGS_x86_64_pc_windows_gnullvm="${mingw_cflags}" \
      CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_RUSTFLAGS="${mingw_rustflags}" \
      INCLUDE="${windows_include}" LIB="${windows_lib}" \
      LIBPATH="${windows_libpath}" SystemRoot="${windows_system_root}" \
      SystemDrive="${windows_system_drive}" ProgramData="${windows_program_data}" \
      TEMP="${windows_temp}" TMP="${windows_temp}" \
      CARGO_PROFILE_BOOTSTRAP_LTO=off "$@"
  else
    run_rust_authority_env "${rust_authority_log}" \
      HOME="$(absolute_path "${rust_authority_home}")" \
      CARGO_HOME="$(absolute_path "${rust_authority_cargo_home}")" \
      CARGO_TARGET_DIR="$(absolute_path "${rust_authority_target}")" \
      TMPDIR="$(absolute_path "${rust_authority_tmp}")" PATH="${PATH}" \
      RUSTC="${rustc_abs}" CC="${cc_abs}" CFLAGS="${simple_abi_cflags}" CARGO_BUILD_JOBS="${jobs}" LC_ALL=C LANG=C \
      CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_LINKER="${mingw_linker}" \
      CC_x86_64_pc_windows_gnullvm="${mingw_cc}" \
      AR_x86_64_pc_windows_gnullvm="${mingw_ar}" \
      CFLAGS_x86_64_pc_windows_gnullvm="${mingw_cflags}" \
      CARGO_TARGET_X86_64_PC_WINDOWS_GNULLVM_RUSTFLAGS="${mingw_rustflags}" \
      INCLUDE="${windows_include}" LIB="${windows_lib}" \
      LIBPATH="${windows_libpath}" SystemRoot="${windows_system_root}" \
      SystemDrive="${windows_system_drive}" ProgramData="${windows_program_data}" \
      TEMP="${windows_temp}" TMP="${windows_temp}" \
      "$@"
  fi
}

if [ "${full_bootstrap}" -eq 0 ] && [ -z "${resume_stage4_output}" ] &&
   [ -z "${bootstrap_stage2_parent_runtime}" ]; then
  # Default/pure-Simple rebuild: reuse the existing Rust seed and runtime
  # library, never invoke cargo. Whether the existing seed CAN build the changed
  # pure-Simple is proven by Stage 2 below: if the new .spl needs a Rust feature
  # the seed lacks, Stage 2 fails — rerun with --full-bootstrap.
  if [ ! -x "${seed_bin}" ] || [ ! -f "${native_all_lib}" ]; then
    echo "error: bootstrap needs an existing Rust seed and runtime library:" >&2
    echo "  seed:    ${seed_bin}" >&2
    echo "  runtime: ${native_all_lib}" >&2
    echo "Normal bootstrap does not rebuild Rust. Re-run with --full-bootstrap to build them." >&2
    exit 1
  fi
  if [ "${full_cli}" -eq 1 ] && [ ! -f "${compiler_backfill_lib}" ]; then
    echo "error: full CLI bootstrap needs the compiler backfill archive: ${compiler_backfill_lib}" >&2
    echo "Re-run with --full-bootstrap to build it." >&2
    exit 1
  fi
  if [ "${full_cli}" -eq 1 ] && [ "${seed_stale}" -eq 1 ]; then
    echo "error: full CLI bootstrap refuses a stale compiler backfill; re-run with --full-bootstrap" >&2
    exit 1
  fi
  if [ "${seed_stale}" -eq 1 ]; then
    echo "WARNING: Rust sources changed; reusing the existing seed because --full-bootstrap was not given."
  fi
  echo "Pure-Simple mode: ${bootstrap_mode}; reusing Rust seed, rebuilding only pure-Simple stages."
elif [ "${full_bootstrap}" -eq 1 ] && bootstrap_stage3_rust_tuple_requires_complete_rebuild \
  "${seed_bin}" "${native_all_lib}" "${compiler_backfill_lib}" \
  "${seed_stale}"; then
  echo "Building Rust seed compiler + runtime library..."
  # Split into two cargo invocations to defeat feature unification:
  # `simple-native-all` enables `driver-hooks` on `simple-runtime`, which gates
  # out the `not(driver-hooks)` `#[no_mangle]` def of rt_cli_run_file. Building
  # both packages in a single `cargo build -p A -p B` call unifies features,
  # leaving the `simple-driver` bin with an undefined `rt_cli_run_file` symbol
  # (the C symbol is provided by `simple-native-all`, which the seed bin does
  # not link). Separate invocations keep simple-runtime's feature set per-bin.
  run_rust_authority_cargo rust-seed-build default \
    build --locked --offline \
    --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap \
    --target "${PLATFORM_RUST_TRIPLE}" -p simple-driver ${llvm_features}
  # spl_hosted_runtime is selected alongside simple-native-all because the
  # authority tuple freezes deps/libspl_hosted_runtime-*.rlib: cargo < 1.100
  # left it in deps/ as a byproduct of these invocations, but the cargo >=
  # 1.100 build-dir layout only materializes artifacts of SELECTED packages,
  # so the hosted rlib must be selected explicitly or the publish step has
  # nothing to freeze. Same features as the simple-compiler dependency
  # (win32-real on Windows), so feature unification is unchanged.
  run_rust_authority_cargo rust-native-all-build default \
    build --locked --offline \
    --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap \
    --target "${PLATFORM_RUST_TRIPLE}" -p simple-native-all -p spl_hosted_runtime ${llvm_features}
  # Rebuild simple-runtime LAST with LTO off so deps/libsimple_runtime.a holds
  # machine-code symbol definitions. Under the bootstrap profile's thin-LTO the
  # rlib members export symbols only inside embedded `__bitcode` sections, which
  # the stage4 `-r` capsule link cannot LTO-compile — every runtime root then
  # audits as "0 definitions". The last cargo invocation wins the deps/ archive
  # slot, so this must stay after the driver and native-all builds.
  run_rust_authority_cargo rust-runtime-nolto-build off \
    build --locked --offline \
    --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap \
    --target "${PLATFORM_RUST_TRIPLE}" -p simple-runtime --features runtime-symbol-table
  rust_rebuilt=1
fi

if [ "${full_bootstrap}" -eq 1 ] \
   && { [ ! -f "${compiler_backfill_lib}" ] || [ "${seed_stale}" -eq 1 ] || [ "${rust_rebuilt}" -eq 1 ]; }; then
  run_rust_authority_cargo rust-compiler-backfill-build default \
    build --locked --offline \
    --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap \
    --target "${PLATFORM_RUST_TRIPLE}" -p simple-compiler-backfill
  if [ "${os}" = "windows" ] && [ "${PLATFORM_ABI:-}" = "gnu" ]; then
    sh "${script_dir}/localize-windows-compiler-backfill.shs" \
      "${rust_authority_profile_dir}/${archive_prefix}simple_compiler_backfill${archive_suffix}" \
      "${rust_authority_profile_dir}/${archive_prefix}simple_compiler_backfill${archive_suffix}" || {
      echo "error: failed to localize Windows compiler backfill capsule" >&2
      exit 1
    }
  fi
  compiler_backfill_rebuilt=1
fi
if [ "${rust_rebuilt}" -eq 1 ] || [ "${compiler_backfill_rebuilt}" -eq 1 ]; then
  seed_inputs_fingerprint_after=$(seed_inputs_hash post) || {
    echo "error: failed to re-fingerprint Rust seed inputs after Cargo" >&2
    exit 1
  }
  if [ "${seed_inputs_fingerprint_after}" != "${seed_inputs_fingerprint}" ]; then
    echo "error: Rust inputs changed during full bootstrap; refusing to publish a stale seed" >&2
    echo "  pre=${seed_inputs_fingerprint}" >&2
    echo "  post=${seed_inputs_fingerprint_after}" >&2
    if [ -f "${seed_fingerprint_observation_details}.pre" ] &&
      [ -f "${seed_fingerprint_observation_details}.post" ]; then
      echo "  categories that differ:" >&2
      diff "${seed_fingerprint_observation_details}.pre" \
        "${seed_fingerprint_observation_details}.post" |
        grep -E '^[<>] category_' | sed 's/^/    /' >&2
    fi
    exit 1
  fi
  seed_inputs_fingerprint="${seed_inputs_fingerprint_after}"
  BOOTSTRAP_STAGE3_FINGERPRINT_DETAILS_SOURCE="${seed_fingerprint_observation_details}"
  export BOOTSTRAP_STAGE3_FINGERPRINT_DETAILS_SOURCE
  rust_generation_nonce=$(od -An -N16 -tx1 /dev/urandom 2>/dev/null | tr -d ' \n')
  case "${rust_generation_nonce}" in
    [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
    *) echo "error: could not generate Rust authority nonce" >&2; exit 1 ;;
  esac
  BOOTSTRAP_STAGE3_LLVM_FEATURES="${llvm_features:-}"
  export BOOTSTRAP_STAGE3_LLVM_FEATURES
  bootstrap_stage3_prepare_seed_generation \
    "${rust_authority_profile_dir}" "${rust_authority_generation_root}" \
    "${seed_inputs_fingerprint}" "simple${exe_suffix}" \
    "${archive_prefix}simple_native_all${archive_suffix}" \
    "${archive_prefix}simple_compiler_backfill${archive_suffix}" \
    "${rust_generation_nonce}" "${PLATFORM}" "${rust_llvm_authority:-}" || {
    echo "error: could not prepare immutable Rust authority generation" >&2
    exit 1
  }
  bootstrap_acquire_rust_authority || exit 1
  seed_inputs_fingerprint_commit=$(seed_inputs_hash commit) || {
    echo "error: failed to fingerprint Rust inputs before authority commit" >&2
    exit 1
  }
  [ "${seed_inputs_fingerprint_commit}" = "${seed_inputs_fingerprint}" ] || {
    echo "error: Rust inputs changed while waiting to publish authority" >&2
    exit 1
  }
  bootstrap_stage3_publish_seed_generation \
    "${BOOTSTRAP_STAGE3_PREPARED_STAGING}" \
    "${BOOTSTRAP_STAGE3_PREPARED_GENERATION}" \
    "${rust_authority_current_marker}" "${seed_inputs_fingerprint}" \
    "${BOOTSTRAP_STAGE3_PREPARED_HASH}" \
    "${seed_inputs_fingerprint_commit}" \
    "${rust_authority_compatibility_path}" || {
    echo "error: could not commit immutable Rust authority generation" >&2
    exit 1
  }
  bootstrap_stage3_resolve_committed_seed \
    "${rust_authority_generation_root}" \
    "${rust_authority_current_marker}" || {
    echo "error: committed Rust authority generation failed verification" >&2
    exit 1
  }
  seed_bin="src/compiler_rust/target/bootstrap/simple${exe_suffix}"
  native_all_lib="src/compiler_rust/target/bootstrap/${archive_prefix}simple_native_all${archive_suffix}"
  compiler_backfill_lib="src/compiler_rust/target/bootstrap/${archive_prefix}simple_compiler_backfill${archive_suffix}"
  seed_stamp="${seed_bin}.inputs.sha256"
  seed_fingerprint_details="${seed_stamp}.details.env"
  seed_fingerprint_observation_details=\
"${output_dir}/rust-authority-fingerprint-current.details.env"
fi
bootstrap_step_mark cargo-build-or-skip

# Cargo is itself the producer of the selected Rust seed, so the authoritative
# preflight must run after that seed is rebuilt/published and before any
# pure-Simple compiler stage starts. The cleanup traps and output lock are
# already active here, making every refusal release ownership correctly.
bootstrap_preflight_bindings=
stage2_preflight_context_env=
stage2_preflight_context_recorded=
if [ "${full_bootstrap}" -eq 1 ]; then
  bootstrap_progress_mark bootstrap-preflight ""
  bootstrap_preflight_receipt="${output_dir}/bootstrap-preflight.env"
  bootstrap_preflight_bindings="${output_dir}/bootstrap-preflight-bindings"
  rm -f "${bootstrap_preflight_receipt}"
  rm -rf "${bootstrap_preflight_bindings}"
  . "${repo_root}/scripts/bootstrap/lib/preflight-configuration.shs"
  bootstrap_preflight_config=$(bootstrap_preflight_configuration_v1 \
    "${PLATFORM}" "${backend}" "${bootstrap_mode}" \
    "${PLATFORM_RUST_TRIPLE}" "${llvm_features}") || exit 1
  run_rust_authority_command bootstrap-preflight default \
    sh "${repo_root}/scripts/check/check-bootstrap-preflight.shs" \
    --cargo-bin="${cargo_abs}" --cargo-profile=bootstrap --cargo-target="${PLATFORM_RUST_TRIPLE}" \
    --cargo-features="${llvm_features#--features }" \
    --seed="${seed_bin}" --config="${bootstrap_preflight_config}" \
    --receipt="${bootstrap_preflight_receipt}" \
    --bindings-out="${bootstrap_preflight_bindings}" || {
    echo "error: authoritative bootstrap preflight failed; no pure-Simple stage was started" >&2
    exit 1
  }
  stage2_preflight_context_env="SIMPLE_BOOTSTRAP_PREFLIGHT_CONTEXT_V1=${bootstrap_preflight_config}"
  stage2_preflight_context_recorded=1
  SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT=${bootstrap_preflight_receipt}
  SIMPLE_BOOTSTRAP_PREFLIGHT_EXPECTED_CONFIG=${bootstrap_preflight_config}
  export SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT \
    SIMPLE_BOOTSTRAP_PREFLIGHT_EXPECTED_CONFIG
fi
bootstrap_step_mark bootstrap-preflight

if [ "${stop_after_seed}" -eq 1 ]; then
  . "${bootstrap_entry_dir}/bootstrap-seed-handoff.shs"
  bootstrap_seed_handoff_publish "${repo_root}" "$(absolute_path "${seed_bin}")" \
    "$(absolute_path "${bootstrap_preflight_receipt}")" \
    "$(absolute_path "${output_dir}")/phase1-seed.env" || exit 1
  echo 'Rust seed/runtime prerequisite prepared; Phase 1 whole tests and pure-Simple phases remain pending.'
  bootstrap_verdict 'PREPARED: stage=seed exit=0 signal=none reason=stop-after-seed; tests-and-pure-stages-pending'
  exit 0
fi

# Mirror native_project's strict LLVM archive prerequisite before source
# compilation. cc_detect probes these non-Windows candidates in this order and
# ignores AR; accepting GNU ar or an AR override here would give false assurance.
bootstrap_native_archive_works_v1() {
  "$1" --version >/dev/null 2>&1
}
bootstrap_linux_native_archive_preflight_v1() {
  for bootstrap_archive_candidate in \
    /opt/homebrew/opt/llvm/bin/llvm-ar \
    /opt/homebrew/opt/llvm@18/bin/llvm-ar \
    /usr/local/opt/llvm/bin/llvm-ar llvm-ar; do
    if bootstrap_native_archive_works_v1 "$bootstrap_archive_candidate"; then
      return 0
    fi
  done
  echo 'error: Linux native bootstrap requires a working llvm-ar before source compilation; GNU ar and AR overrides do not satisfy the native archive owner' >&2
  return 1
}
if [ "${os}" = linux ]; then
  bootstrap_linux_native_archive_preflight_v1 || exit 1
fi

# Force manual bootstrap — ensures SIMPLE_RUNTIME_PATH is used for linking
# The full CLI `build bootstrap` command doesn't forward the runtime path
can_full_bootstrap=0

export SIMPLE_RUNTIME_PATH="${bootstrap_runtime_authority_path}"
export SIMPLE_BOOTSTRAP=1
echo "Running bootstrap pipeline..."
echo "  runtime:  ${SIMPLE_RUNTIME_PATH}"
echo "  platform: ${PLATFORM}"
echo "  backend:  ${backend}"
echo "  ps-mode:  ${bootstrap_mode}"
echo "  strategy: ${bootstrap_strategy} (${bootstrap_failure_policy})"
echo "  diagnose: ${diagnostics_mode}"
echo "  output:   ${output_dir}"
if [ "${full_bootstrap}" -eq 1 ]; then
  echo "  rust:     full-bootstrap enabled; seed/runtime may be rebuilt"
else
  echo "  rust:     seed/runtime reuse only; cargo disabled"
fi

if [ -n "${resume_stage4_output}" ]; then
  echo "error: direct Stage 4 resume bypasses the admitted Phase 2 build manager" >&2
  exit 1
fi
# The manual Phase 2 path exposes its exact admission receipt before any
# successor starts. The high-level seed bootstrap had hidden direct Stage 3/4
# compilation, so every full run now takes this manager handoff path.
echo "  mode:     admitted Phase 2 → managed Phase 3 and Phase 4"
  if [ -z "${bootstrap_stage2_parent_override}" ] && [ ! -x "${seed_bin}" ]; then
    echo "error: Rust seed required for manual bootstrap (${seed_bin})" >&2
    echo "Run: scripts/bootstrap/bootstrap-from-scratch.sh --full-bootstrap" >&2
    exit 1
  fi

  # Capture the complete source authority before either staged compiler runs.
  # The manifest is emitted only after an identical post-Stage-3 snapshot.
  stage3_published_verified=0
  stage3_provenance_dir="${output_dir}/stage3/${PLATFORM}"
  stage3_provenance_manifest="${stage3_provenance_dir}/provenance.env"
  stage3_source_before="${stage3_provenance_dir}/source-inputs-before.txt"
  stage3_source_after="${stage3_provenance_dir}/source-inputs-after.txt"
  stage3_git_before="${stage3_provenance_dir}/git-state-before.env"
  stage3_git_after="${stage3_provenance_dir}/git-state-after.env"
  stage2_command_transcript="${stage3_provenance_dir}/stage2-command.transcript"
  stage3_command_transcript="${stage3_provenance_dir}/stage3-command.transcript"
  stage2_sanity_evidence="${stage3_provenance_dir}/stage2-sanity.env"
  stage2_receiver_evidence="${stage3_provenance_dir}/stage2-receiver.env"
  stage2_receiver_log="${stage3_provenance_dir}/stage2-receiver.log"
  stage3_sanity_evidence="${stage3_provenance_dir}/stage3-sanity.env"
  # Compiler-capsule caches. Tool closures (full CLI and test runner) are
  # deliberately separate and producer-bound; see bootstrap_parallel_handoff.md.
  # A later phase must not inherit a writable tool cache from its parent phase.
  stage2_provenance_cache="${stage3_provenance_dir}/stage2-native-cache"
  stage3_provenance_cache="${stage3_provenance_dir}/stage3-native-cache"
  stage2_provenance_home="${stage3_provenance_dir}/stage2-home"
  stage2_provenance_tmp="${stage3_provenance_dir}/stage2-tmp"
  stage3_provenance_home="${stage3_provenance_dir}/stage3-home"
  stage3_provenance_tmp="${stage3_provenance_dir}/stage3-tmp"
  stage2_admitted_dir="${stage3_provenance_dir}/stage2-admitted"
  stage2_admitted_bin="${stage2_admitted_dir}/simple${exe_suffix}"
  stage2_admission_receipt="${stage2_admitted_dir}/admission.env"
  stage2_runtime_authority="${stage3_provenance_dir}/stage2-runtime-authority"
  runtime_origin_before="${stage3_provenance_dir}/runtime-origin-before.txt"
  runtime_origin_after="${stage3_provenance_dir}/runtime-origin-after.txt"
  runtime_admitted_snapshot="${stage3_provenance_dir}/runtime-admitted.txt"
  tool_authority_before="${stage3_provenance_dir}/tool-authority-before.txt"
  tool_authority_after="${stage3_provenance_dir}/tool-authority-after.txt"
  mkdir -p "${stage3_provenance_dir}"
  chmod u+w "${stage3_provenance_dir}" || exit 1
  # Bounded retention: keep SIMPLE_BOOTSTRAP_KEEP_ATTEMPTS (default 2) attempts
  # including the one about to be created.
  bootstrap_keep_attempts=${SIMPLE_BOOTSTRAP_KEEP_ATTEMPTS:-2}
  case "$bootstrap_keep_attempts" in ""|*[!0-9]*|0) echo "bootstrap: SIMPLE_BOOTSTRAP_KEEP_ATTEMPTS must be a positive integer" >&2; exit 1 ;; esac
  bootstrap_cache_prune_attempts "${stage3_provenance_dir}" $((bootstrap_keep_attempts - 1)) || exit 1
  attempt_archive="${stage3_provenance_dir}/attempts/attempt-$(date -u '+%Y%m%dT%H%M%S')-$$"
  mkdir -p "${attempt_archive}"
  for prior in "${stage3_provenance_dir}"/*.env "${stage3_provenance_dir}"/*.txt \
    "${stage3_provenance_dir}"/*.transcript "${stage3_provenance_dir}"/*.log \
    "${stage2_admitted_dir}" "${stage2_runtime_authority}" \
    "${log_dir}/stage2-native-build.log" "${log_dir}/stage3-native-build.log"; do
    bootstrap_cache_archive_prior "$prior" "${attempt_archive}" || exit 1
  done
  # HOME/TMP are mutable working state, separate from sealed authority. Keep
  # them beside their old paths and record placement, without admitting their
  # contents as immutable evidence or destroying retained legacy caches.
  for working in "${stage2_provenance_home}" "${stage2_provenance_tmp}" \
    "${stage3_provenance_home}" "${stage3_provenance_tmp}"; do
    [ ! -e "$working" ] && [ ! -L "$working" ] && continue
    bootstrap_cache_new_path_validate "$(absolute_path "$working")" || exit 1
    retained_working="$working.working-${attempt_archive##*/}"
    [ ! -e "$retained_working" ] && [ ! -L "$retained_working" ] || exit 1
    mv "$working" "$retained_working" || exit 1
    printf '%s\t%s\n' "${working##*/}" "${retained_working##*/}" \
      >> "${attempt_archive}/mutable-working-state-locations.tsv" || exit 1
  done
  # Caches are prepared only after current producer/runtime/tool inputs bind.
  if [ -n "${SIMPLE_BOOTSTRAP_STAGE2_CLEANUP_MARKER:-}" ]; then
    stage2_cleanup_marker_tmp="${SIMPLE_BOOTSTRAP_STAGE2_CLEANUP_MARKER}.tmp.$$"
    {
      echo schema=simple-bootstrap-stage2-cleanup-v1
      echo status=ready
      echo output_dir="${output_dir}"
    } >"${stage2_cleanup_marker_tmp}"
    chmod 400 "${stage2_cleanup_marker_tmp}"
    mv "${stage2_cleanup_marker_tmp}" \
      "${SIMPLE_BOOTSTRAP_STAGE2_CLEANUP_MARKER}"
  fi
  # Cache cleanup occurs only after binding and acquiring the selected writer.
  mkdir -p "${stage2_provenance_home}" "${stage2_provenance_tmp}" \
    "${stage3_provenance_home}" "${stage3_provenance_tmp}"
  if [ -n "${bootstrap_stage2_parent_runtime}" ]; then
    # The complete canonical parent admission was checked before this lane
    # started. Carry its immutable runtime forward, without selecting another
    # seed/runtime tuple or mutating the original producer stamp.
    runtime_origin_absolute=$(bootstrap_stage3_physical_directory \
      "${bootstrap_stage2_parent_runtime}") || exit 1
    bootstrap_stage2_parent_runtime_verify \
      "$(absolute_path "${runtime_origin_before}")" || {
      echo "error: admitted parent runtime no longer matches its recorded snapshot" >&2
      exit 1
    }
    seed_inputs_fingerprint=$(bootstrap_stage3_manifest_value inputs_fingerprint \
      "${runtime_origin_absolute}/simple${exe_suffix}.inputs.sha256") || exit 1
    [ -n "${seed_inputs_fingerprint}" ] || exit 1
  else
  bootstrap_acquire_rust_authority || exit 1
  bootstrap_authority_require_owned_lock "${rust_target_lock_handle}" || {
    echo "error: Rust authority lock ownership was lost before legacy normalization" >&2
    exit 1
  }
  runtime_origin_absolute=$(bootstrap_stage3_physical_directory \
    "$(absolute_path src/compiler_rust/target/bootstrap)") || {
    echo "error: missing Rust runtime authority" >&2
    exit 1
  }
  runtime_bootstrap_self_link="${runtime_origin_absolute}/bootstrap"
  if [ -L "${runtime_bootstrap_self_link}" ]; then
    runtime_bootstrap_self_target=$(readlink "${runtime_bootstrap_self_link}") ||
      exit 1
    case "${runtime_bootstrap_self_target}" in
      /*)
        runtime_bootstrap_self_target=$(
          CDPATH= cd -- "${runtime_bootstrap_self_target}" && pwd -P
        ) || exit 1
        ;;
      *)
        runtime_bootstrap_self_target=$(
          CDPATH= cd -- \
            "${runtime_origin_absolute}/${runtime_bootstrap_self_target}" &&
            pwd -P
        ) || exit 1
        ;;
    esac
    [ "${runtime_bootstrap_self_target}" = "${runtime_origin_absolute}" ] || {
      echo "error: unexpected Rust runtime authority symlink" >&2
      exit 1
    }
    rm -f "${runtime_bootstrap_self_link}"
  fi
  runtime_compiler_archive_link="${runtime_origin_absolute}/libsimple_compiler.a"
  if [ -L "${runtime_compiler_archive_link}" ]; then
    runtime_compiler_archive_target=$(readlink \
      "${runtime_compiler_archive_link}") || exit 1
    [ "${runtime_compiler_archive_target}" = "deps/libsimple_compiler.a" ] || {
      echo "error: unexpected Rust compiler archive authority symlink" >&2
      exit 1
    }
    [ -f "${runtime_origin_absolute}/${runtime_compiler_archive_target}" ] || {
      echo "error: missing Rust compiler archive authority target" >&2
      exit 1
    }
    bootstrap_authority_materialize_legacy_file \
      "${rust_target_lock_handle}" "${runtime_compiler_archive_link}" || {
      echo "error: could not materialize Rust compiler archive under authority lock" >&2
      exit 1
    }
  fi
  if [ ! -f "${rust_authority_current_marker}" ]; then
    bootstrap_stage3_verify_seed_stamp "${seed_stamp}" \
      "${seed_inputs_fingerprint}" "${seed_bin}" "${native_all_lib}" \
      "${compiler_backfill_lib}" || {
      echo "error: markerless legacy Rust authority is incomplete or stale" >&2
      echo "Run with --full-bootstrap to publish a complete immutable tuple." >&2
      exit 1
    }
    legacy_generation_nonce=$(od -An -N16 -tx1 /dev/urandom 2>/dev/null | tr -d ' \n')
    legacy_observed_fingerprint=$(seed_inputs_hash commit) || exit 1
    bootstrap_authority_migrate_complete_legacy \
      "${runtime_origin_absolute}" "${rust_authority_generation_root}" \
      "${rust_authority_current_marker}" \
      "${rust_authority_compatibility_path}" \
      "${seed_inputs_fingerprint}" \
      "simple${exe_suffix}" \
      "${archive_prefix}simple_native_all${archive_suffix}" \
      "${archive_prefix}simple_compiler_backfill${archive_suffix}" \
      "${legacy_generation_nonce}" "${rust_target_lock_handle}" \
      "${legacy_observed_fingerprint}" "${PLATFORM}" "${rust_llvm_authority:-}" || {
      echo "error: complete legacy Rust authority migration failed" >&2
      exit 1
    }
    runtime_origin_absolute=${BOOTSTRAP_STAGE3_COMMITTED_AUTHORITY}
  fi
  if [ -f "${rust_authority_current_marker}" ]; then
    bootstrap_stage3_resolve_committed_seed \
      "${rust_authority_generation_root}" \
      "${rust_authority_current_marker}" || {
      echo "error: committed Rust authority is not admissible" >&2
      exit 1
    }
    runtime_origin_absolute=${BOOTSTRAP_STAGE3_COMMITTED_AUTHORITY}
  fi
  bootstrap_stage3_directory_snapshot \
    "$(absolute_path "${runtime_origin_before}")" \
    "${runtime_origin_absolute}" || {
    echo "error: could not snapshot Rust runtime authority" >&2
    exit 1
  }
  fi
  bootstrap_step_mark runtime-origin-before
  bootstrap_stage3_copy_authority "${runtime_origin_absolute}" \
    "$(absolute_path "${stage2_runtime_authority}")" || {
    echo "error: could not freeze Stage 2 runtime authority" >&2
    exit 1
  }
  bootstrap_stage3_verify_hosted_runtime_authority \
    "$(absolute_path "${stage2_runtime_authority}")" || {
    echo "error: frozen Stage 2 authority lacks one admitted hosted runtime" >&2
    exit 1
  }
  stage2_hosted_runtime_relative_path=\
${BOOTSTRAP_STAGE3_HOSTED_RUNTIME_RELATIVE_PATH}
  stage2_hosted_runtime_sha256=${BOOTSTRAP_STAGE3_HOSTED_RUNTIME_SHA256}
  case "${PLATFORM}" in
    *apple-darwin*)
      # Cocoa has one dynamic owner. Audit the just-frozen native-all archive
      # before spending a Stage 2 compile on duplicate static definitions.
      # LLVM nm must match the pinned bitcode toolchain (Apple nm cannot read
      # the Rust LLVM 23 archive members).
      bootstrap_cocoa_tool_dir=$("${LLVM_CONFIG:-llvm-config}" --bindir) || exit 1
      case "${bootstrap_cocoa_tool_dir}" in /*) ;; *) exit 1 ;; esac
      [ -x "${bootstrap_cocoa_tool_dir}/llvm-nm" ] || {
        echo "error: pinned LLVM nm is unavailable for Cocoa ownership audit" >&2
        exit 1
      }
      run_logged macos-cocoa-owner sh "${repo_root}/scripts/bootstrap/run-process-group-timeout.shs" 60 2 \
        env "NM=${bootstrap_cocoa_tool_dir}/llvm-nm" \
        sh "${repo_root}/scripts/check/check-macos-cocoa-runtime-owner.shs" \
        "${stage2_runtime_authority}/libsimple_runtime.dylib" \
        "${stage2_runtime_authority}/libsimple_native_all.a"
      ;;
  esac
  bootstrap_stage3_compare_bind || {
    echo "error: could not bind canonical Stage 3 comparator" >&2
    exit 1
  }
  bootstrap_stage3_directory_snapshot \
    "$(absolute_path "${runtime_origin_after}")" \
    "${runtime_origin_absolute}" || exit 1
  bootstrap_stage3_directory_snapshot \
    "$(absolute_path "${runtime_admitted_snapshot}")" \
    "$(absolute_path "${stage2_runtime_authority}")" || exit 1
  bootstrap_stage3_require_equal "Rust runtime authority private-admission origin" \
    "${runtime_origin_before}" "${runtime_origin_after}" &&
    bootstrap_stage3_require_equal "Rust runtime authority private-admission snapshot" \
      "${runtime_origin_after}" "${runtime_admitted_snapshot}" || {
    echo "error: Rust runtime authority changed during private admission" >&2
    exit 1
  }
  # Reclaim stale immutable Rust authority generations while the authority
  # lock is still held (never before acquisition -- see
  # bootstrap_authority_prune_generations in bootstrap-authority-wiring.shs).
  # Best-effort: a reclaim failure is disk hygiene, not correctness, and must
  # not turn an otherwise-successful bootstrap into a failure.
  if [ -z "${bootstrap_stage2_parent_runtime}" ]; then
    bootstrap_authority_prune_generations \
      "${rust_authority_generation_root}" "${rust_authority_current_marker}" \
      "${rust_target_lock_handle}" ||
      echo "warning: could not prune stale Rust authority generations" >&2
  fi
  bootstrap_release_rust_authority || {
    echo "error: could not release Rust authority after private admission" >&2
    exit 1
  }
  if [ -n "${rust_shared_cache_lock_handle}" ]; then
    portable_lock_release "${rust_shared_cache_lock_handle}" || exit 1
    rust_shared_cache_lock_handle=
  fi
  bootstrap_authority_pin_stage4 \
    "$(absolute_path "${stage2_runtime_authority}")" \
    "simple${exe_suffix}" \
    "${archive_prefix}simple_native_all${archive_suffix}" \
    "${archive_prefix}simple_compiler_backfill${archive_suffix}" || {
    echo "error: private admitted Rust authority is incomplete" >&2
    exit 1
  }
  [ "${BOOTSTRAP_STAGE4_HOSTED_RUNTIME_RELATIVE_PATH}" = \
      "${stage2_hosted_runtime_relative_path}" ] &&
    [ "${BOOTSTRAP_STAGE4_HOSTED_RUNTIME_SHA256}" = \
      "${stage2_hosted_runtime_sha256}" ] || {
    echo "error: hosted runtime identity changed while pinning Stage 2 authority" >&2
    exit 1
  }
  bootstrap_step_mark private-admission-and-pin-stage4
  stage_runtime_absolute=${BOOTSTRAP_STAGE4_RUNTIME_PATH}
  stage2_seed_absolute=${BOOTSTRAP_STAGE4_SEED}
  seed_bin=${BOOTSTRAP_STAGE4_SEED}
  native_all_lib=${BOOTSTRAP_STAGE4_NATIVE_ALL}
  compiler_backfill_lib=${BOOTSTRAP_STAGE4_BACKFILL}
  seed_stamp="${seed_bin}.inputs.sha256"
  SIMPLE_RUNTIME_PATH=${stage_runtime_absolute}
  bootstrap_runtime_authority_path=${stage_runtime_absolute}
  export SIMPLE_RUNTIME_PATH
  bootstrap_stage3_tool_authority_snapshot \
    "$(absolute_path "${tool_authority_before}")" "${PATH}" \
    "${repo_root}" || {
    # Bounded retry, for the same reason bootstrap_stage3_native_metadata_probe
    # already retries: the snapshot runs ~15 `env -i <tool> --version` probes,
    # and on MSYS a fork/exec can transiently fail under memory pressure --
    # `env` itself exits 125 without the tool ever running. Measured
    # 2026-09-26: a bind that aborted phase 1 succeeded in full on the very
    # next call, with cargo-version probes reporting shell-status=125 just
    # before it. A transient fork failure must not abort a 15-minute run.
    #
    # Retrying is safe: the snapshot truncates its own `.tmp.$$` and only
    # renames it over the receipt once every probe has succeeded, so a failed
    # attempt leaves no partial authority behind.
    #
    # The snapshot has ~20 distinct `return 1` sites (PATH canonicality,
    # rustc/cargo resolution, the clang admission, per-tool abs_path/file
    # probes) and its bare failure message names none of them -- which sent
    # two separate investigations looking at PATH. So the final attempt runs
    # under xtrace and reports the last commands that ran.
    tool_authority_bound=0
    for tool_authority_attempt in 2 3; do
      sleep 2
      if bootstrap_stage3_tool_authority_snapshot         "$(absolute_path "${tool_authority_before}")" "${PATH}"         "${repo_root}"; then
        echo "warning: bootstrap tool authority bound on attempt ${tool_authority_attempt}" >&2
        tool_authority_bound=1
        break
      fi
    done
    [ "${tool_authority_bound}" -eq 1 ] || {
      tool_authority_trace="${log_dir}/tool-authority-bind.trace"
      (
        set -x
        bootstrap_stage3_tool_authority_snapshot           "$(absolute_path "${tool_authority_before}")" "${PATH}"           "${repo_root}"
      ) >"${tool_authority_trace}" 2>&1 || {
        echo "error: could not bind bootstrap tool authority" >&2
        echo "  last commands (${tool_authority_trace}):" >&2
        tail -n 15 "${tool_authority_trace}" | sed 's/^/  /' >&2
        exit 1
      }
      echo "warning: bootstrap tool authority bound on the traced attempt" >&2
    }
  }
  bootstrap_step_mark tool-authority-before
  # Reuse the preflight's agreeing capture as the "before" snapshots instead
  # of re-walking ~110k files. That capture is two independent walks that
  # compared byte-identical (start + write capture), the same guarantee
  # bootstrap_stage3_source_snapshot gives, taken by the same functions over
  # the same root. It is admitted only when it hash-equals the passing
  # receipt written in this run; the before/after equality checks after
  # Stage 3 then cover a strictly wider window. Anything else recomputes.
  bootstrap_preflight_reuse_capture() {
    [ -n "${bootstrap_preflight_bindings}" ] &&
      [ -f "${bootstrap_preflight_receipt:-}" ] &&
      [ ! -L "${bootstrap_preflight_receipt}" ] &&
      [ -f "${bootstrap_preflight_bindings}/$1" ] &&
      [ ! -L "${bootstrap_preflight_bindings}/$1" ] || return 1
    [ "$(bootstrap_stage3_manifest_value status "${bootstrap_preflight_receipt}")" = pass ] ||
      return 1
    bpr_expected=$(bootstrap_stage3_manifest_value "$2" \
      "${bootstrap_preflight_receipt}") || return 1
    [ -n "${bpr_expected}" ] || return 1
    cp "${bootstrap_preflight_bindings}/$1" "$3.reuse.$$" || return 1
    [ "$(bootstrap_stage3_hash_file "$3.reuse.$$")" = "${bpr_expected}" ] &&
      mv -f "$3.reuse.$$" "$3" || {
      rm -f "$3.reuse.$$"
      return 1
    }
  }
  if bootstrap_preflight_reuse_capture git-state.env git_state_sha256 \
      "${stage3_git_before}"; then
    echo "  git-state-before: reused preflight capture"
  else
    bootstrap_stage3_git_state "${repo_root}" "${stage3_git_before}" || {
      echo "error: could not bind Stage 3 git HEAD/dirty state" >&2
      exit 1
    }
  fi
  bootstrap_step_mark git-state-before
  if bootstrap_preflight_reuse_capture source-inputs.txt source_snapshot_sha256 \
      "${stage3_source_before}"; then
    echo "  source-inputs-before: reused preflight capture"
  else
    bootstrap_stage3_source_snapshot "${stage3_source_before}" "${repo_root}" || {
      echo "error: could not snapshot Stage 3 source authority" >&2
      exit 1
    }
  fi
  bootstrap_cuda_source_snapshot_require "${stage3_source_before}" || exit 1
  bootstrap_step_mark source-inputs-before
  bootstrap_build_host_vector_provider || exit 1

  # Stage 2: the admitted parent compiles main.spl.
  # Stage 2 uses the configured backend; LLVM is the default and Cranelift is
  # an explicit supported alternative.
  mkdir -p "${output_dir}/stage2/${PLATFORM}"
  echo "Stage 2: admitted parent → main.spl"
  # Preserve the verified phase-1 (seed) compiler as an immutable lineage snapshot.
  if [ -z "${bootstrap_stage2_parent_override}" ] &&
     [ -x "${repo_root}/scripts/bootstrap/preserve-phase-binary.shs" ]; then
    sh "${repo_root}/scripts/bootstrap/preserve-phase-binary.shs" "${seed_bin}" phase1 || \
      echo "  warning: phase1 snapshot preservation failed (non-fatal)" >&2
  fi
  bootstrap_step_mark phase1-snapshot-preserve
  bootstrap_progress_mark stage2 "$(absolute_path "${log_dir}/stage2-native-build.log")"
  bootstrap_cache_new_path_validate "$(absolute_path "${stage2_provenance_cache}")" &&
    bootstrap_cache_new_path_validate "$(absolute_path "${stage3_provenance_cache}")" || {
      echo 'error: noncanonical Phase 2/3 cache selection; no cache files changed' >&2; exit 1;
    }
  mkdir -p "${stage2_provenance_cache}"
  # M3 manifests bind canonical filesystem roots, not unresolved future path
  # spellings. Create the separate Phase 3 ownership root before Phase 2 emits
  # its immutable manifest; Phase 2 still never writes within that root.
  mkdir -p "${stage3_provenance_cache}"
  # Stage 2 failure is reported before Stage 3; no later stage may claim it.
  # the self-hosting frontend now fails closed instead of linking a ret-0 stub
  # (doc/08_tracking/bug/bootstrap_stage2_empty_mir_bodies_2026-07-05.md), so a
  # stage-2 build error must not abort the whole pipeline.
  stage2_bin="$(absolute_path \
    "${output_dir}/stage2/${PLATFORM}/simple${exe_suffix}")"
  stage3_bin="$(absolute_path \
    "${output_dir}/stage3/${PLATFORM}/simple${exe_suffix}")"
  native_verbose_arg=""
  if [ "${verbose}" -eq 1 ]; then
    native_verbose_arg="--verbose"
  fi
  stage_build_rust_log="${RUST_LOG:-error}"
  if [ -n "${bootstrap_stage2_parent_override}" ]; then
    stage2_seed_absolute=${bootstrap_stage2_parent_override}
  else
    stage2_seed_absolute="$(absolute_path \
      "${stage2_runtime_authority}/simple${exe_suffix}")"
  fi
  stage2_output_absolute="${stage2_bin}"
  stage3_output_absolute="${stage3_bin}"
  stage2_admitted_absolute="$(absolute_path "${stage2_admitted_bin}")"
  stage2_admission_receipt_absolute="$(absolute_path \
    "${stage2_admission_receipt}")"
  stage_runtime_absolute="$(absolute_path "${stage2_runtime_authority}")"
  stage2_cache_absolute="$(absolute_path "${stage2_provenance_cache}")"
  stage3_cache_absolute="$(absolute_path "${stage3_provenance_cache}")"
  stage2_compatibility_manifest="${stage3_provenance_dir}/phase2-compatibility.manifest"
  stage2_compatibility_manifest_absolute="$(absolute_path "${stage2_compatibility_manifest}")"
  stage2_home_absolute="$(absolute_path "${stage2_provenance_home}")"
  stage2_tmp_absolute="$(absolute_path "${stage2_provenance_tmp}")"
  stage3_home_absolute="$(absolute_path "${stage3_provenance_home}")"
  stage3_tmp_absolute="$(absolute_path "${stage3_provenance_tmp}")"
  stage_build_path="${PATH:?PATH is required}"
  case "${stage_build_path}" in
    /*) ;;
    *) echo "error: bootstrap PATH must contain absolute entries only" >&2; exit 1 ;;
  esac
  if printf '%s\n' "${stage_build_path}" | grep -Eq '(^|:)([^/]|$)'; then
    echo "error: bootstrap PATH must contain absolute entries only" >&2
    exit 1
  fi
  bootstrap_link_library_path=""
  bootstrap_link_compat_sha256=absent
  if [ "${os}" = "linux" ]; then
    bootstrap_unwind_link_name=$(
      "${cc_abs:-cc}" -print-file-name=libunwind.so 2>/dev/null || true
    )
    bootstrap_unwind_runtime=$(
      "${cc_abs:-cc}" -print-file-name=libunwind.so.8 2>/dev/null || true
    )
    if [ "${bootstrap_unwind_link_name}" = "libunwind.so" ] &&
       [ -f "${bootstrap_unwind_runtime}" ]; then
      bootstrap_link_compat_dir="${stage3_provenance_dir}/link-compat"
      rm -rf "${bootstrap_link_compat_dir}"
      mkdir -p "${bootstrap_link_compat_dir}"
      cp -pL "${bootstrap_unwind_runtime}" \
        "${bootstrap_link_compat_dir}/libunwind.so"
      bootstrap_link_library_path=$(
        absolute_path "${bootstrap_link_compat_dir}"
      )
      bootstrap_link_compat_sha256=$(
        bootstrap_stage3_hash_file \
          "${bootstrap_link_compat_dir}/libunwind.so"
      ) || exit 1
    fi
  fi
  # Per-file native-build timeout shared by fresh Stage 2 and Stage 3. OPT-IN via
  # SIMPLE_NATIVE_FILE_TIMEOUT (unset => empty => pinned argv byte-identical),
  # mirroring stage3_timeout_args in resume-stage3-from-admitted.sh, whose
  # stage2 args-hash formula must stay word-for-word identical to this one.
  stage2_timeout_args=
  # Every macOS tool name is passed even when blank: the canonical env name
  # list (bootstrap_stage3_stage2_canonical_env_names) and the resume args-hash
  # in resume-stage3-from-admitted.sh both require all six. A blank CC/CXX is
  # handled by the seed's cc_detect (nonblank_tool_override falls back to
  # target detection), so omitting names here only broke the pre-exec check.
  bootstrap_stage2_darwin_env=
  case "${PLATFORM}" in *apple-darwin*) bootstrap_stage2_darwin_env=1 ;; esac
  case "${SIMPLE_NATIVE_FILE_TIMEOUT:-}" in
    '') ;;
    *[!0-9]*)
      echo "error: SIMPLE_NATIVE_FILE_TIMEOUT must be a number" >&2
      exit 1
      ;;
    *) stage2_timeout_args="--timeout ${SIMPLE_NATIVE_FILE_TIMEOUT}" ;;
  esac
  stage2_cold_init_env=
  compiler_ceiling_env=$(bootstrap_stage3_compiler_ceiling_environment) || {
    echo 'error: invalid SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB' >&2; exit 1;
  }
  case "${SIMPLE_SCV_INVENTORY_COLD_INIT:-}" in
    '') ;;
    1) stage2_cold_init_env=SIMPLE_SCV_INVENTORY_COLD_INIT=1 ;;
    *) echo 'error: SIMPLE_SCV_INVENTORY_COLD_INIT must be unset or exactly 1' >&2; exit 1 ;;
  esac
  stage2_diagnostic_env=$(bootstrap_stage3_stage2_diagnostic_environment "${NATIVE_LOW_MEMORY}") || {
    echo 'error: invalid Stage 2 diagnostics: require paired safe snapshot/run ID, private absent destination, low-memory=1, and M4 unset or 1' >&2
    exit 1
  }
  stage2_diagnostic_names=
  if [ -n "$stage2_diagnostic_env" ]; then
    stage2_diagnostic_names=$(bootstrap_stage3_env_assignment_names ${stage2_diagnostic_env}) || exit 1
  fi
  stage2_build_args_sha256=$(
    bootstrap_stage3_args_sha256 \
      "SIMPLE_LLVM_BIN=${SIMPLE_LLVM_BIN:-}" \
      "SIMPLE_LLVM_PATH=${SIMPLE_LLVM_PATH:-}" \
      "MIMALLOC_EAGER_COMMIT=${MIMALLOC_EAGER_COMMIT:-0}" \
      "MIMALLOC_ARENA_EAGER_COMMIT=0" \
      "MIMALLOC_PURGE_DELAY=0" \
      "MIMALLOC_PURGE_DECOMMITS=1" \
      "LLVM_SYS_231_PREFIX=${LLVM_SYS_231_PREFIX:-}" \
      "PATH=${stage_build_path}" \
      "RUST_LOG=${stage_build_rust_log}" \
      "LIBRARY_PATH=${bootstrap_link_library_path}" \
      "SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256=${bootstrap_link_compat_sha256}" \
      "SIMPLE_BOOTSTRAP=1" \
      "SIMPLE_ABI_POLICY=${simple_abi_policy}" \
      "SIMPLE_PLUGIN_MANIFEST_POLICY=${SIMPLE_PLUGIN_MANIFEST_POLICY}" \
      "SIMPLE_KERNEL_K1_POLICY=${SIMPLE_KERNEL_K1_POLICY}" \
      "SIMPLE_COVERAGE_CUTOVER_STATE=${SIMPLE_COVERAGE_CUTOVER_STATE}" \
      "SIMPLE_K1_COMPOSITION_SHA256_BEFORE=${k1_composition_sha256_before}" \
      "SIMPLE_NO_DEPRECATED_WARNINGS=1" \
      "SIMPLE_NATIVE_BUILD_RUST=1" \
      "SIMPLE_NO_STUB_FALLBACK=1" \
      "SIMPLE_BUILD_PROGRESS_EVENTS=${build_progress_events}" \
      "SIMPLE_FRONTEND_CACHE=1" \
      "SIMPLE_FRONTEND_CACHE_DIR=${stage2_cache_absolute}/frontend" \
      "SIMPLE_HIR_CACHE=1" \
      "SIMPLE_HIR_CACHE_DIR=${stage2_cache_absolute}/hir" \
      ${bootstrap_stage2_darwin_env:+"CC=${CC:-}"} \
      ${bootstrap_stage2_darwin_env:+"CXX=${CXX:-}"} \
      ${bootstrap_stage2_darwin_env:+"AR=${AR:-}"} \
      ${bootstrap_stage2_darwin_env:+"LD=${LD:-}"} \
      ${bootstrap_stage2_darwin_env:+"LLVM_CONFIG=${LLVM_CONFIG:-}"} \
      ${bootstrap_stage2_darwin_env:+"SIMPLE_LLVM_REQUIRED_VERSION=${SIMPLE_LLVM_REQUIRED_VERSION:-}"} \
      ${bootstrap_windows_abi_env} \
      ${bootstrap_windows_cc_env:+"${bootstrap_windows_cc_env}"} \
      ${bootstrap_windows_include_env:+"${bootstrap_windows_include_env}"} \
      ${bootstrap_windows_lib_env:+"${bootstrap_windows_lib_env}"} \
      ${bootstrap_windows_libpath_env:+"${bootstrap_windows_libpath_env}"} \
      ${bootstrap_windows_os_env:+"${bootstrap_windows_os_env}"} \
      "SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_WRITE=${stage2_compatibility_manifest_absolute}" \
      "SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT=${stage3_cache_absolute}" \
      "SIMPLE_BINARY=${stage2_seed_absolute}" \
      ${stage2_cold_init_env:+"${stage2_cold_init_env}"} \
      ${compiler_ceiling_env:+"${compiler_ceiling_env}"} \
      ${stage2_preflight_context_env:+"${stage2_preflight_context_env}"} \
      ${stage2_diagnostic_env} \
      native-build --target "${PLATFORM}" --backend "${backend}" \
      --runtime-bundle core-c-bootstrap \
      ${k1_composition_source_args} --source "${cuda_source_root}" ${bootstrap_slim_source_args---source src/compositions/core_host_slim} --source src/compiler --source src/app --source src/lib ${bootstrap_stage2_tail_source_args-} \
      --entry-closure --threads "${jobs}" \
      ${native_verbose_arg} \
      ${stage2_timeout_args} \
      --cache-dir "${stage2_cache_absolute}" \
      $([ "${NATIVE_LOW_MEMORY}" = 0 ] || printf -- --low-memory) \
      --mode "${bootstrap_mode}" --entry src/app/cli/main.spl \
      --runtime-path "${stage_runtime_absolute}" \
      -o "${stage2_bin}"
  )
  stage3_evidence_run_id="stage3-${PLATFORM}-$$"
  bootstrap_prepare_phase_cache "${stage3_provenance_dir}" stage2 \
    "${stage2_provenance_cache}" "${stage2_seed_absolute}" bootstrap-main
  # A prior admitted Stage 2 sealed stage2-native-cache read-only (chmod -R a-w).
  # Once reuse lineage validation passes above, restore owner-write before the
  # Stage 2 rebuild runs; admission re-seals the cache below.
  if [ "${bootstrap_selected_action:-}" = reuse ] &&
     [ -d "${stage2_cache_absolute}" ] && [ ! -w "${stage2_cache_absolute}" ]; then
    chmod -R u+w "${stage2_cache_absolute}" || exit 1
  fi
  stage3_memory_snapshot="${stage3_provenance_dir}/memory-snapshot-v1.events"
  stage3_phase_profile="${stage3_provenance_dir}/phase-profile-v1.events"
  # Narrowly-scoped diagnostic pass-through for Stage 3.  Computed ONCE here and
  # word-split into both the args-hash vector below and the real invocation, so
  # the two can never disagree.  Values are constrained to the literal `1` and
  # names to a fixed print-only allowlist by bootstrap_stage3_diagnostic_env, so
  # unquoted expansion is safe and no glob character can occur.  Empty by
  # default => both uses are byte-identical to before this existed.
  stage3_diagnostic_env=$(bootstrap_stage3_diagnostic_env SIMPLE_MIR_TAG_PROBE) || exit 1
  # Allocatable mission-critical mode for Stage 3 (step 1, 2026-08-28).
  # OPT-IN via SIMPLE_STAGE3_MISSION_CRITICAL=1: pins SIMPLE_SAFETY_PROFILE=
  # critical (read by driver_types.spl into CompileContext.assurance_policy)
  # and SIMPLE_ASSURANCE_WARNING_PHASE=1 (safety_pass_severity_phased drops the
  # critical Deny to Warn), so the recompile stays green while every violation
  # is printed.  Same opt-in in resume-stage3-from-admitted.sh; unset keeps the
  # args hash byte-identical.  Default-on is a separate lane (hash change).
  stage3_mc_env=
  case "${SIMPLE_STAGE3_MISSION_CRITICAL:-}" in
    '') ;;
    1) stage3_mc_env="SIMPLE_SAFETY_PROFILE=critical SIMPLE_ASSURANCE_WARNING_PHASE=1" ;;
    *) echo "error: SIMPLE_STAGE3_MISSION_CRITICAL must be unset or exactly 1" >&2; exit 1 ;;
  esac
  # Lowering lane (2026-10-25). Per-file src->obj is the default: Stage 3
  # lowers each module to its own object (per-module object cache under
  # SIMPLE_NATIVE_BUILD_CACHE_DIR, SIMPLE_NATIVE_BUILD_THREADS = selfhost_jobs,
  # i.e. host.sdn max_build_jobs) and links them. SIMPLE_BOOTSTRAP is passed
  # EMPTY to the Stage 3 child on that lane: under SIMPLE_BOOTSTRAP=1 the HIR
  # shard workers fail ("HIR cache identity unavailable for shard") and
  # single-process HIR leaves cross-module imports unresolved, so scripts must
  # not force the bootstrap_fixed shortcut. SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1
  # opts back into the single-instance whole-program lane (SIMPLE_BOOTSTRAP=1).
  # Same knob in resume-stage3-from-admitted.sh; both values are hashed.
  # Per-file pipeline knob (P-F): SIMPLE_FILE_WORKERS env > config/bootstrap.sdn
  # stage3_file_workers > unset (compiler default NATIVE_PER_FILE_PIPELINE_DEFAULT_V1
  # in native_file_worker_v1.spl); bootstrap_select_stage3_file_workers in
  # bootstrap-jobs.shs. A selected value (exactly 0 or 1) is passed to the
  # Stage 3 child AND hashed into the args receipt; unset adds nothing.
  stage3_per_file_env= stage3_per_file_lane=
  bootstrap_select_stage3_file_workers "${bootstrap_early_repo_root}/config/bootstrap.sdn" || exit 1
  echo "Stage 3 file workers: ${stage3_file_workers:-compiler default} (source: $stage3_file_workers_source)"
  if [ -n "$stage3_file_workers" ]; then
    stage3_per_file_env="SIMPLE_FILE_WORKERS=$stage3_file_workers"
    stage3_per_file_lane=":fw=$stage3_file_workers"
  fi
  stage3_bootstrap_flag= stage3_whole_program_env=
  case "${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM:-}" in
    '') ;;
    1) stage3_bootstrap_flag=1 stage3_whole_program_env=SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 ;;
    *) echo "error: SIMPLE_BOOTSTRAP_WHOLE_PROGRAM must be unset or exactly 1" >&2; exit 1 ;;
  esac
  # Library-unit activation opt-in (semantic_library_units.md §6): the only
  # value passed to the env -i Stage 3 child is exactly 1; it is hashed into
  # the args receipt like the whole-program knob. Unset adds nothing.
  stage3_lib_units_env=
  case "${SIMPLE_LIB_UNITS_ACTIVATE:-}" in
    '') ;;
    1) stage3_lib_units_env=SIMPLE_LIB_UNITS_ACTIVATE=1 ;;
    *) echo "error: SIMPLE_LIB_UNITS_ACTIVATE must be unset or exactly 1" >&2; exit 1 ;;
  esac
  # Windows shard-worker warm-cache workaround (W24/W27, 2026-11-23): MIR shard
  # workers AV reading back the frontend parse cache; the working setting is
  # SIMPLE_MIR_SHARDING=1 + SIMPLE_FRONTEND_CACHE=0. Validated (unset | 0 | 1)
  # single-variable pass-throughs, hashed and transcribed; unset keeps the
  # pinned argv byte-for-byte (SIMPLE_MIR_SHARDING absent, SIMPLE_FRONTEND_CACHE
  # at its pinned 1). Same knobs in resume-stage3-from-admitted.sh.
  # Host config mir_sharding/mir_shard_count/mir_shard_worker_kib fill an unset
  # env var (W36); frontend_cache was resolved at entry into
  # bootstrap_caller_frontend_cache.
  bootstrap_host_apply_matrix_settings "${bootstrap_early_repo_root}" || exit 64
  stage3_mir_sharding_env= stage3_frontend_cache=1
  case "${SIMPLE_MIR_SHARDING:-}" in
    '') ;;
    1) [ "${SIMPLE_ALLOW_PHASED_DEBUG_BUILD:-0}" = 1 ] || { echo "error: SIMPLE_MIR_SHARDING=1 is a phased-route debug knob; set SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 to use it" >&2; exit 1; }
       stage3_mir_sharding_env="SIMPLE_MIR_SHARDING=1" ;;
    0) stage3_mir_sharding_env="SIMPLE_MIR_SHARDING=0" ;;
    *) echo "error: SIMPLE_MIR_SHARDING must be unset, 0 or 1" >&2; exit 1 ;;
  esac
  # The caller's value (captured at entry): Stage 2 cache setup has since
  # exported SIMPLE_FRONTEND_CACHE=1 into this shell.
  case "${bootstrap_caller_frontend_cache:-}" in
    '') ;;
    0|1) stage3_frontend_cache=${bootstrap_caller_frontend_cache} ;;
    *) echo "error: SIMPLE_FRONTEND_CACHE must be unset, 0 or 1" >&2; exit 1 ;;
  esac
  BSTAGE3_FOCUSED_WHOLE_PROGRAM=${stage3_bootstrap_flag:-0}
  BSTAGE3_FOCUSED_LIB_UNITS_ACTIVATE=${SIMPLE_LIB_UNITS_ACTIVATE:-0}
  BSTAGE3_FOCUSED_FILE_WORKERS=$stage3_file_workers
  BSTAGE3_FOCUSED_PROGRESS=0
  [ -z "$build_progress_events" ] || BSTAGE3_FOCUSED_PROGRESS=1
  BSTAGE3_FOCUSED_SOURCE_ROOTS="$k1_composition_source_root:$cuda_source_root${bootstrap_slim_source_args:+:$slim_composition_source_root}:src/compiler:src/app:src/lib"
  BSTAGE3_FOCUSED_SLIM_SOURCE=0
  [ -z "$bootstrap_slim_source_args" ] || BSTAGE3_FOCUSED_SLIM_SOURCE=1
  stage3_build_args_sha256=$(
    bootstrap_stage3_args_sha256 \
      "RUST_LOG=${stage_build_rust_log}" \
      "LIBRARY_PATH=${bootstrap_link_library_path}" \
      "SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256=${bootstrap_link_compat_sha256}" \
      "SIMPLE_BOOTSTRAP=${stage3_bootstrap_flag}" ${stage3_whole_program_env} ${stage3_lib_units_env} ${stage3_per_file_env} \
      "SIMPLE_BOOTSTRAP_STAGE3=1" \
      "SIMPLE_ABI_POLICY=${simple_abi_policy}" \
      "SIMPLE_ABI_ADMISSION_RECEIPT=${stage2_admission_receipt_absolute}" \
      "SIMPLE_PLUGIN_MANIFEST_POLICY=${SIMPLE_PLUGIN_MANIFEST_POLICY}" \
      "SIMPLE_KERNEL_K1_POLICY=${SIMPLE_KERNEL_K1_POLICY}" \
      "SIMPLE_COVERAGE_CUTOVER_STATE=${SIMPLE_COVERAGE_CUTOVER_STATE}" \
      "SIMPLE_K1_COMPOSITION_SHA256_BEFORE=${k1_composition_sha256_before}" \
      "SIMPLE_NO_DEPRECATED_WARNINGS=1" \
      "SIMPLE_STAGE3_STREAMING_SURFACES=0" \
      "SIMPLE_NATIVE_STAGED_CODEGEN_BATCH=${bootstrap_stream_batch}" \
      "SIMPLE_NATIVE_GO_TO_END=${bootstrap_go_to_end}" \
      "SIMPLE_CACHE_SCOPE=stage3" \
      "SIMPLE_KEEP_SOURCE_CONTENTS=${SIMPLE_KEEP_SOURCE_CONTENTS:-}" \
      "SIMPLE_MIR_TAG_PROBE=${SIMPLE_MIR_TAG_PROBE:-}" ${stage3_mir_sharding_env} \
      "SIMPLE_FRONTEND_CACHE=${stage3_frontend_cache}" \
      "SIMPLE_FRONTEND_CACHE_DIR=${stage3_cache_absolute}/frontend" \
      "SIMPLE_HIR_CACHE=1" \
      "SIMPLE_HIR_CACHE_DIR=${stage3_cache_absolute}/hir" \
      "SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_READ=${stage2_compatibility_manifest_absolute}" \
      "SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT=${stage3_cache_absolute}" \
      "MALLOC_ARENA_MAX=2" "MALLOC_TRIM_THRESHOLD_=0" \
      "SIMPLE_NATIVE_ARENA_DECLS=1" \
      "SIMPLE_NO_STUB_FALLBACK=1" \
      "SIMPLE_PACKAGE_INDEX_COLD_INIT=1" \
      ${stage3_mc_env} \
      "SIMPLE_BUILD_PROGRESS_EVENTS=${build_progress_events}" \
      "SIMPLE_COMPILER_PHASE_PROFILE=1" \
      "SIMPLE_COMPILER_PHASE_PROFILE_FILE=${stage3_phase_profile}" \
      "SIMPLE_MEM_SNAPSHOT_FILE=${stage3_memory_snapshot}" \
      "SIMPLE_EVIDENCE_RUN_ID=${stage3_evidence_run_id}" \
      "LLVM_DISABLE_ABI_BREAKING_CHECKS_ENFORCING=1" \
      "SIMPLE_NATIVE_BUILD_TARGET=${PLATFORM}" \
      "SIMPLE_NATIVE_BUILD_THREADS=${selfhost_jobs}" \
      "SIMPLE_NATIVE_BUILD_CACHE_DIR=${stage3_cache_absolute}" \
      "SIMPLE_RUNTIME_PATH=${stage_runtime_absolute}" \
      "SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap" \
      ${bootstrap_windows_abi_env} \
      ${bootstrap_windows_cc_env:+"${bootstrap_windows_cc_env}"} \
      ${bootstrap_windows_include_env:+"${bootstrap_windows_include_env}"} \
      ${bootstrap_windows_lib_env:+"${bootstrap_windows_lib_env}"} \
      ${bootstrap_windows_libpath_env:+"${bootstrap_windows_libpath_env}"} \
      ${bootstrap_windows_os_env:+"${bootstrap_windows_os_env}"} \
      "SIMPLE_BINARY=${stage2_admitted_absolute}" \
      ${stage3_diagnostic_env} \
      ${compiler_ceiling_env:+"${compiler_ceiling_env}"} \
      native-build --target "${PLATFORM}" --backend "${backend}" \
      --runtime-bundle core-c-bootstrap \
      ${k1_composition_source_args} --source "${cuda_source_root}" \
      ${bootstrap_slim_source_args---source src/compositions/core_host_slim} \
      --source src/compiler --source src/app --source src/lib \
      --entry-closure --threads "${selfhost_jobs}" \
      ${stage2_timeout_args} \
      --cache-dir "${stage3_cache_absolute}" --mode "${bootstrap_mode}" \
      $([ "${NATIVE_LOW_MEMORY}" = 0 ] || printf -- --low-memory) \
      --runtime-path "${stage_runtime_absolute}" \
      --entry src/app/cli/main.spl -o "${stage3_bin}"
  )
  # The Stage 3 output directory is shared by the final compiler and its DSOs.
  bootstrap_stage3_prepare_unit_output "$stage3_bin" "$stage3_provenance_dir" "$attempt_archive" "${SIMPLE_LIB_UNITS_ACTIVATE:-0}" || exit 1
  bootstrap_cache_archive_prior "$stage3_bin" "$attempt_archive" || exit 1
  rm -f "${stage2_bin}"
  bootstrap_stage3_directory_snapshot \
    "${stage3_provenance_dir}/runtime-before-stage2.txt" \
    "${stage_runtime_absolute}" || exit 1
  bootstrap_stage3_require_equal "Rust runtime authority before Stage 2" \
    "${runtime_admitted_snapshot}" \
    "${stage3_provenance_dir}/runtime-before-stage2.txt" || exit 1
  stage2_native_log="$(absolute_path "${log_dir}/stage2-native-build.log")"
  # A pre-execution transcript refusal produces no build log. Remove the prior
  # attempt before entering the runner so failure diagnostics cannot attribute
  # stale compiler output to this invocation.
  # The pre-exec refusal reason is written to its own file (not the build log,
  # whose absence is itself the "nothing executed" signal) and handed to
  # check-stage-log-diagnosable.shs, which scans secondary logs when the build
  # log was never created.
  stage2_refusal_log="${stage2_native_log}.refusal"
  rm -f "${stage2_native_log}" "${stage2_refusal_log}"
  bootstrap_run_stage2_native() {
    # Recheck the captured destination immediately before execution; do not read
    # a changed ambient diagnostic vector after computing its command identity.
    for stage2_diagnostic_assignment in ${stage2_diagnostic_env}; do
      case "$stage2_diagnostic_assignment" in
        SIMPLE_MEM_SNAPSHOT_FILE=*)
          bootstrap_stage3_stage2_snapshot_destination_valid "${stage2_diagnostic_assignment#*=}" "${NATIVE_LOW_MEMORY}" || {
            echo 'error: stage2 pre-exec refusal: snapshot destination is no longer exclusive' > "${stage2_refusal_log}"
            cat "${stage2_refusal_log}" >&2
            return 1
          } ;;
      esac
    done
    set -- \
      "SIMPLE_LLVM_BIN=${SIMPLE_LLVM_BIN:-}" \
      "SIMPLE_LLVM_PATH=${SIMPLE_LLVM_PATH:-}" \
      "MIMALLOC_EAGER_COMMIT=${MIMALLOC_EAGER_COMMIT:-0}" \
      "MIMALLOC_ARENA_EAGER_COMMIT=0" \
      "MIMALLOC_PURGE_DELAY=0" \
      "MIMALLOC_PURGE_DECOMMITS=1" \
      "LLVM_SYS_231_PREFIX=${LLVM_SYS_231_PREFIX:-}" \
      "PATH=${stage_build_path}" \
      "RUST_LOG=${stage_build_rust_log}" \
      "LIBRARY_PATH=${bootstrap_link_library_path}" \
      "SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256=${bootstrap_link_compat_sha256}" \
      SIMPLE_BOOTSTRAP=1 \
      "SIMPLE_ABI_POLICY=${simple_abi_policy}" \
      "SIMPLE_PLUGIN_MANIFEST_POLICY=${SIMPLE_PLUGIN_MANIFEST_POLICY}" \
      "SIMPLE_KERNEL_K1_POLICY=${SIMPLE_KERNEL_K1_POLICY}" \
      "SIMPLE_COVERAGE_CUTOVER_STATE=${SIMPLE_COVERAGE_CUTOVER_STATE}" \
      "SIMPLE_K1_COMPOSITION_SHA256_BEFORE=${k1_composition_sha256_before}" \
      SIMPLE_NO_DEPRECATED_WARNINGS=1 \
      SIMPLE_NATIVE_BUILD_RUST=1 \
      SIMPLE_NO_STUB_FALLBACK=1 \
      "SIMPLE_BUILD_PROGRESS_EVENTS=${build_progress_events}" \
      SIMPLE_FRONTEND_CACHE=1 \
      "SIMPLE_FRONTEND_CACHE_DIR=${stage2_cache_absolute}/frontend" \
      SIMPLE_HIR_CACHE=1 \
      "SIMPLE_HIR_CACHE_DIR=${stage2_cache_absolute}/hir" \
      ${bootstrap_stage2_darwin_env:+"CC=${CC:-}"} \
      ${bootstrap_stage2_darwin_env:+"CXX=${CXX:-}"} \
      ${bootstrap_stage2_darwin_env:+"AR=${AR:-}"} \
      ${bootstrap_stage2_darwin_env:+"LD=${LD:-}"} \
      ${bootstrap_stage2_darwin_env:+"LLVM_CONFIG=${LLVM_CONFIG:-}"} \
      ${bootstrap_stage2_darwin_env:+"SIMPLE_LLVM_REQUIRED_VERSION=${SIMPLE_LLVM_REQUIRED_VERSION:-}"} \
      ${bootstrap_windows_abi_env} \
      ${bootstrap_windows_cc_env:+"${bootstrap_windows_cc_env}"} \
      ${bootstrap_windows_include_env:+"${bootstrap_windows_include_env}"} \
      ${bootstrap_windows_lib_env:+"${bootstrap_windows_lib_env}"} \
      ${bootstrap_windows_libpath_env:+"${bootstrap_windows_libpath_env}"} \
      ${bootstrap_windows_os_env:+"${bootstrap_windows_os_env}"} \
      "SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_WRITE=${stage2_compatibility_manifest_absolute}" \
      "SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT=${stage3_cache_absolute}" \
      "SIMPLE_BINARY=${stage2_seed_absolute}" \
      ${stage2_cold_init_env:+"${stage2_cold_init_env}"} \
      ${compiler_ceiling_env:+"${compiler_ceiling_env}"} \
      ${stage2_preflight_context_env:+"${stage2_preflight_context_env}"} \
      ${stage2_diagnostic_env}
    # These three guards are the ONLY pre-exec refusal on this path, and they
    # used to be bare `|| return 1`. A mismatch therefore produced no build log
    # and no reason anywhere, and the script's own failure diagnosis correctly
    # but uselessly reported "UNDIAGNOSABLE: no reason was recorded for the
    # refusal" across 8 empty logs. Fail closed exactly as before, but say what
    # differed -- a fail-closed check that cannot be diagnosed is a dead end.
    # Printing to stderr alone was still not enough: stderr reaches only the
    # terminal, so the stage diagnosis (which reads files) kept reporting
    # UNDIAGNOSABLE while the reason sat in scrollback. Each refusal now writes
    # its reason to ${stage2_refusal_log} first, then echoes that file.
    stage2_env_names=$(bootstrap_stage3_env_assignment_names "$@") || {
      echo "error: stage2 pre-exec refusal: env assignment names could not be derived" \
        > "${stage2_refusal_log}"
      cat "${stage2_refusal_log}" >&2
      return 1
    }
    stage2_expected_env_names=$(bootstrap_stage3_stage2_canonical_env_names "${PLATFORM}" "${SIMPLE_SCV_INVENTORY_COLD_INIT:-}" "${SIMPLE_BOOTSTRAP_COMPILER_RSS_CEILING_KIB:-}" "${stage2_diagnostic_names}" "${stage2_preflight_context_recorded:+SIMPLE_BOOTSTRAP_PREFLIGHT_CONTEXT_V1}") || {
      echo "error: stage2 pre-exec refusal: no canonical stage2 env name list for ${PLATFORM}" \
        > "${stage2_refusal_log}"
      cat "${stage2_refusal_log}" >&2
      return 1
    }
    [ "${stage2_env_names}" = "${stage2_expected_env_names}" ] || {
      {
        echo "error: stage2 pre-exec refusal: env assignment names do not match the canonical list for ${PLATFORM}"
        echo "  (builder: bootstrap_run_stage2_native in scripts/bootstrap/bootstrap-from-scratch.sh;"
        echo "   canonical list: bootstrap_stage3_stage2_canonical_env_names in scripts/check/lib/bootstrap-stage3/authority.shs)"
        printf '  actual:   %s\n' "${stage2_env_names}"
        printf '  expected: %s\n' "${stage2_expected_env_names}"
        for stage2_env_name in ${stage2_expected_env_names}; do
          case " ${stage2_env_names} " in
            *" ${stage2_env_name} "*) ;;
            *) printf '  missing:  %s\n' "${stage2_env_name}" ;;
          esac
        done
        for stage2_env_name in ${stage2_env_names}; do
          case " ${stage2_expected_env_names} " in
            *" ${stage2_env_name} "*) ;;
            *) printf '  unexpected: %s\n' "${stage2_env_name}" ;;
          esac
        done
      } > "${stage2_refusal_log}"
      cat "${stage2_refusal_log}" >&2
      return 1
    }
    bootstrap_stage3_run_transcribed \
    "$(absolute_path "${stage2_command_transcript}")" "${repo_root}" \
    "${stage2_native_log}" \
    "${stage2_home_absolute}" "${stage2_tmp_absolute}" "${stage_build_path}" \
    "$@" -- \
    "${stage2_seed_absolute}" native-build \
    --target "${PLATFORM}" \
    --backend "${backend}" \
    --runtime-bundle core-c-bootstrap \
    ${k1_composition_source_args} --source "${cuda_source_root}" ${bootstrap_slim_source_args---source src/compositions/core_host_slim} --source src/compiler --source src/app --source src/lib ${bootstrap_stage2_tail_source_args-} \
    --entry-closure \
    --threads "${jobs}" \
    ${native_verbose_arg} \
    ${stage2_timeout_args} \
    --cache-dir "${stage2_cache_absolute}" \
    $([ "${NATIVE_LOW_MEMORY}" = 0 ] || printf -- --low-memory) \
    --mode "${bootstrap_mode}" \
    --entry src/app/cli/main.spl \
    --runtime-path "${stage_runtime_absolute}" \
    -o "${stage2_bin}"
  }
  set +e
  bootstrap_run_stage2_native
  stage2_status=$?
  set -e
  if [ "${stage2_status}" -ne 0 ] &&
    bootstrap_stage2_single_timeout_cache_retry_eligible \
      "${stage2_native_log}"; then
    echo "  Stage 2: one worker timed out; retrying once with the same producer-scoped cache"
    cp "${stage2_native_log}" \
      "${stage2_tmp_absolute}/stage2-native-build.before-cache-retry.log"
    cp "${stage2_native_log}.rss.env" \
      "${stage2_tmp_absolute}/stage2-native-build.before-cache-retry.log.rss.env" || exit 89
    set +e
    bootstrap_run_stage2_native
    stage2_status=$?
    set -e
  fi
  bootstrap_stage3_directory_snapshot \
    "${stage3_provenance_dir}/runtime-after-stage2.txt" \
    "${stage_runtime_absolute}" || exit 1
  bootstrap_stage3_require_equal "Rust runtime authority after Stage 2" \
    "${runtime_admitted_snapshot}" \
    "${stage3_provenance_dir}/runtime-after-stage2.txt" || {
    echo "error: frozen runtime authority changed during Stage 2" >&2
    exit 1
  }
  if [ "${stage2_status}" -ne 0 ]; then
    if [ -s "${stage2_refusal_log}" ]; then
      bootstrap_abort_reason=stage2-pre-exec-refusal
      echo "  stage2 pre-exec refusal (nothing was executed):" >&2
      sed 's/^/    /' "${stage2_refusal_log}" >&2
    elif grep -q '^status=policy-refused$' "${stage2_native_log}.rss.env" 2>/dev/null; then
      bootstrap_abort_reason=stage2-rss-policy-refused
      sed -n 's/^refusal_reason=/  stage2 RSS watchdog refusal: /p' "${stage2_native_log}.rss.env" >&2
    elif grep -q '^status=rss-cap-exceeded$' "${stage2_native_log}.rss.env" 2>/dev/null; then
      bootstrap_abort_reason=stage2-rss-cap-exceeded
    fi
  fi
  echo "  stage2-native-build log: ${log_dir}/stage2-native-build.log"
  bootstrap_cache_report_log "${log_dir}/stage2-native-build.log"
  bootstrap_prune_stale_seed_scope_dirs \
    "${stage2_status}" "${stage2_native_log}" "${stage2_cache_absolute}"
  if [ "${stage2_status}" -eq 0 ] && [ -x "${stage2_bin}" ]; then
    echo "  Stage 2: running bootstrap compiler sanity"
    # Code that refers to address -1 is a reference into a section the link
    # discarded (2026-10-19: mold -r dropped the capsule's string literals and
    # Stage 2 SEGV'd in snprintf). Refuse it before executing anything. ELF
    # hosts only; the guard itself SKIPs (exit 0) where it has no pattern or
    # tool and fails closed on Linux x86_64/aarch64.
    stage2_tombstone_status=0
    case "$(uname -s)" in
      Linux|FreeBSD)
        sh "${repo_root}/scripts/check/check-linked-tombstone-refs.shs" "${stage2_bin}" >&2 ||
          stage2_tombstone_status=$? ;;
    esac
    stage2_scope_reuse_status=0
    if [ "${stage2_tombstone_status}" -eq 0 ]; then
      # Reject any Stage 2 whose `run` leaks variables of a finished call
      # (built by a stale seed older than b5432743bec), even when
      # SIMPLE_ALLOW_STALE_RUST_SEED=1 bypassed the seed fingerprint check.
      sh "${repo_root}/scripts/check/check-stage2-interp-scope-reuse.shs" --stage2 "${stage2_bin}" >&2 ||
        stage2_scope_reuse_status=$?
    fi
    if [ "${stage2_tombstone_status}" -ne 0 ] ||
      [ "${stage2_scope_reuse_status}" -ne 0 ] ||
      ! SIMPLE_RT_OBJ_CACHE_DIR="${stage2_cache_absolute}/rt-obj" \
      bootstrap_stage2_sanity_reserve_retry "${stage2_bin}" \
      "$(absolute_path "${stage2_sanity_evidence}")" \
      "${stage2_home_absolute}" "${stage2_tmp_absolute}" \
      "${stage_build_path}"; then
      echo "error: Stage 2 bootstrap compiler sanity failed" >&2
      stage2_status=2
      # Preserve, do not destroy: the old `rm -f` deleted the only copy of the
      # artifact and with it all post-mortem value. Renaming keeps the failed
      # candidate off every downstream `-x "${stage2_bin}"` guard (which is what
      # the delete was actually for) while leaving it on disk for diagnosis.
      rm -f "${stage2_bin}.rejected"
      if mv "${stage2_bin}" "${stage2_bin}.rejected"; then
        echo "  rejected Stage 2 binary preserved: ${stage2_bin}.rejected" >&2
      else
        rm -f "${stage2_bin}"
      fi
    fi
  fi
  if [ "${stage2_status}" -eq 0 ] && [ -x "${stage2_bin}" ]; then
    echo "  Stage 2: proving struct receiver/runtime capability"
    stage2_receiver_sha_before=$(bootstrap_stage3_hash_file "${stage2_bin}")
    set +e
    env HOME="${stage2_home_absolute}" TMPDIR="${stage2_tmp_absolute}" \
      PATH="${stage_build_path}" LC_ALL=C LANG=C \
      SIMPLE_BOOTSTRAP=1 SIMPLE_NO_DEPRECATED_WARNINGS=1 \
      sh "${repo_root}/scripts/check/check-bootstrap-stage2-struct-receiver.shs" \
        "${stage2_bin}" "${stage_runtime_absolute}" "${PLATFORM}" "${backend}" \
        >"${stage2_receiver_log}" 2>&1
    stage2_receiver_status=$?
    set -e
    stage2_receiver_sha_after=$(bootstrap_stage3_hash_file "${stage2_bin}")
    bootstrap_stage3_directory_snapshot \
      "${stage3_provenance_dir}/runtime-after-stage2-receiver.txt" \
      "${stage_runtime_absolute}" || exit 1
    receiver_status=fail
    receiver_compare_status=0
    if [ "${stage2_receiver_status}" -eq 0 ] &&
      [ "${stage2_receiver_sha_before}" = "${stage2_receiver_sha_after}" ]; then
      if bootstrap_stage3_require_equal "Rust runtime authority after receiver" \
          "${runtime_admitted_snapshot}" \
          "${stage3_provenance_dir}/runtime-after-stage2-receiver.txt"; then
        receiver_status=pass
      else
        receiver_compare_status=$?
      fi
    fi
    bootstrap_stage3_write_receiver_evidence_receipt \
      "${stage2_receiver_evidence}" "${receiver_status}" "${receiver_compare_status}" \
      "${stage2_receiver_status}" "${stage2_receiver_sha_before}" "${stage2_receiver_sha_after}" \
      "${runtime_admitted_snapshot}" "${stage2_receiver_log}"

    if [ "${receiver_status}" != pass ]; then
      if [ "${receiver_compare_status}" -gt 1 ]; then
        echo "error: Stage 2 receiver admission comparator infrastructure failed (status=${receiver_compare_status})" >&2
      else
        echo "error: Stage 2 struct receiver/runtime capability failed" >&2
      fi
      stage2_status=3
      stage2_rejected_dir="${output_dir}/stage2-rejected/${PLATFORM}"
      stage2_rejected_bin="${stage2_rejected_dir}/simple${exe_suffix}"
      stage2_rejected_receipt="${stage2_rejected_dir}/rejection.env"
      mkdir -p "${stage2_rejected_dir}"
      # A previous rejection left both artifacts chmod 400/0500, so `mv` onto the
      # binary and `>` onto the receipt both fail with "Permission denied" and the
      # run silently keeps the PREVIOUS run's rejection.env -- a stale receipt that
      # reads as authoritative. Clear them first so every run records truthfully.
      rm -f "${stage2_rejected_bin}" "${stage2_rejected_receipt}"
      mv "${stage2_bin}" "${stage2_rejected_bin}"
      chmod 400 "${stage2_rejected_bin}"
      {
        echo "schema=simple-bootstrap-rejected-stage2-v1"
        echo "status=rejected"
        echo "reason=stage2-struct-receiver-failed"
        echo "candidate=${stage2_rejected_bin}"
        echo "candidate_sha256=$(bootstrap_stage3_hash_file "${stage2_rejected_bin}")"
        echo "sanity_evidence=${stage2_sanity_evidence}"
        echo "receiver_evidence=${stage2_receiver_evidence}"
      } >"${stage2_rejected_receipt}"
      chmod 400 "${stage2_rejected_receipt}"
    fi
  fi
  if [ "${stage2_status}" -eq 0 ] && [ -x "${stage2_bin}" ]; then
    bootstrap_stage3_tool_authority_snapshot \
      "$(absolute_path "${tool_authority_after}")" "${PATH}" "${repo_root}" || exit 1
    bootstrap_stage3_git_state "${repo_root}" "${stage3_git_after}" || exit 1
    bootstrap_stage3_source_snapshot "${stage3_source_after}" "${repo_root}" || exit 1
    stage2_tool_compare_status=0
    if bootstrap_stage3_require_equal "Stage 2 tool authority" "${tool_authority_before}" "${tool_authority_after}"; then :; else
      stage2_tool_compare_status=$?
    fi
    stage3_source_compare_status=0
    if bootstrap_stage3_require_equal "Stage 3 source snapshot" "${stage3_source_before}" "${stage3_source_after}"; then :; else
      stage3_source_compare_status=$?
    fi
    if [ "${stage2_tool_compare_status}" -ne 0 ] ||
       [ "${stage3_source_compare_status}" -ne 0 ] ||
       ! grep -qx 'status=pass' "${stage2_sanity_evidence}" ||
       ! grep -qx 'status=pass' "${stage2_receiver_evidence}"; then
      if [ "${stage2_tool_compare_status}" -gt 1 ] || [ "${stage3_source_compare_status}" -gt 1 ]; then
        echo "error: refused Stage 2 admission: comparator infrastructure failure" >&2
      else
        echo "error: refused incomplete Stage 2 admission provenance" >&2
        if [ "${stage2_tool_compare_status}" -ne 0 ]; then
          echo "error: admission input drifted: tool-authority snapshot" >&2
          echo "  before: $(absolute_path "${tool_authority_before}")" >&2
          echo "  after:  $(absolute_path "${tool_authority_after}")" >&2
        fi
        if [ "${stage3_source_compare_status}" -ne 0 ]; then
          echo "error: admission input drifted: source-inputs snapshot; first differing source paths:" >&2
          bootstrap_stage2_source_snapshot_diff_paths "${stage3_source_before}" "${stage3_source_after}" 2>/dev/null | sed 's/^/  /' || :
        fi
        grep -qx 'status=pass' "${stage2_sanity_evidence}" ||
          echo "error: admission input not passing: sanity evidence ${stage2_sanity_evidence}" >&2
        grep -qx 'status=pass' "${stage2_receiver_evidence}" ||
          echo "error: admission input not passing: receiver evidence ${stage2_receiver_evidence}" >&2
      fi
      stage2_status=4
    else
      stage2_origin_sha_before=$(bootstrap_stage3_hash_file "${stage2_bin}")
      mkdir -p "${stage2_admitted_dir}"
      cp -p "${stage2_bin}" "${stage2_admitted_bin}"
      chmod 500 "${stage2_admitted_bin}"
      stage2_origin_sha_after=$(bootstrap_stage3_hash_file "${stage2_bin}")
      [ "${stage2_origin_sha_before}" = "${stage2_origin_sha_after}" ] &&
        [ "${stage2_origin_sha_before}" = \
          "$(bootstrap_stage3_hash_file "${stage2_admitted_bin}")" ] || {
        echo "error: Stage 2 compiler changed during private admission" >&2
        exit 1
      }
      # Re-snapshot after publication: a concurrent source edit invalidates
      # the private copy and prevents a stop-after-stage2 false admission.
      bootstrap_stage3_source_snapshot "${stage3_source_after}" "${repo_root}" || exit 1
      if ! bootstrap_stage3_require_equal "Stage 3 source snapshot" "${stage3_source_before}" "${stage3_source_after}"; then
        chmod u+w "${stage2_admitted_bin}"
        rm -f "${stage2_admitted_bin}"
        rmdir "${stage2_admitted_dir}" 2>/dev/null || true
        echo "error: refused incomplete Stage 2 admission provenance" >&2
        echo "error: admission input drifted: source-inputs snapshot changed during private admission; first differing source paths:" >&2
        bootstrap_stage2_source_snapshot_diff_paths "${stage3_source_before}" "${stage3_source_after}" 2>/dev/null | sed 's/^/  /' || :
        stage2_status=4
      elif ! bootstrap_stage3_write_stage2_admission_receipt \
        "${stage2_admission_receipt_absolute}" \
        "${stage2_admission_receipt_absolute}" \
        "${stage2_admitted_absolute}" "${stage2_admitted_absolute}" \
        "$(absolute_path "${stage3_source_before}")" "$(absolute_path "${stage3_source_before}")" \
        "$(absolute_path "${runtime_admitted_snapshot}")" "$(absolute_path "${runtime_admitted_snapshot}")" \
        "${stage_runtime_absolute}" "${stage_runtime_absolute}" \
        "$(absolute_path "${tool_authority_before}")" "$(absolute_path "${tool_authority_before}")" \
        "${stage2_build_args_sha256}" \
        "$(absolute_path "${stage2_sanity_evidence}")" \
        "$(absolute_path "${stage2_sanity_evidence}")" \
        "$(dirname -- "$(absolute_path "${stage2_sanity_evidence}")")" \
        "$(absolute_path "${stage2_receiver_evidence}")" "$(absolute_path "${stage2_receiver_evidence}")" \
        "$(dirname -- "$(absolute_path "${stage2_receiver_evidence}")")/stage2-receiver.log" \
        "$(dirname -- "$(absolute_path "${stage2_receiver_evidence}")")/stage2-receiver.log" \
        "${repo_root}"; then
        chmod u+w "${stage2_admitted_bin}"
        rm -f "${stage2_admitted_bin}" "${stage2_admission_receipt}"
        rmdir "${stage2_admitted_dir}" 2>/dev/null || true
        echo "error: could not publish immutable Stage 2 admission receipt" >&2
        stage2_status=4
      else
        # Publish the platform's runtime names and bind the exact capsule to
        # this admission before exposing a completed Stage 2 to verification.
        sh "${repo_root}/scripts/bootstrap/phase2-runtime-binding.shs" publish \
          "${stage2_admitted_absolute}" "${stage_runtime_absolute}" \
          "$(absolute_path "${output_dir}")/phase2-runtime-capsules" || {
          echo "error: could not publish the admitted Phase 2 runtime capsule" >&2
          exit 1
        }
        # Preserve the admitted phase-2 compiler as an immutable lineage snapshot.
        if [ -x "${repo_root}/scripts/bootstrap/preserve-phase-binary.shs" ]; then
          sh "${repo_root}/scripts/bootstrap/preserve-phase-binary.shs" "${stage2_admitted_bin}" phase2 || \
            echo "  warning: phase2 snapshot preservation failed (non-fatal)" >&2
        fi
        # Downstream parent/planner publication can fail. Seal this completed
        # admission first so the next attempt can archive its exact evidence.
        chmod 500 "${stage2_admitted_dir}"
        if [ "${bootstrap_stage2_trust_root}" -eq 1 ]; then
          stage2_parent_dir=$(dirname -- "${stage2_bin}")
          stage2_parent_sanity="${stage2_parent_dir}/stage2-sanity.receipt"
          stage2_parent_provenance="${stage2_parent_dir}/stage2-provenance.receipt"
          # The publisher is fail-closed on the CANDIDATE PATH: it asserts
          # `[ "$(field candidate_path)" = "$candidate" ]`, and the admission
          # receipt above recorded `${stage2_admitted_absolute}`. Passing
          # `${stage2_bin}` instead offered a byte-identical copy at a DIFFERENT
          # path, the assertion exited under `set -eu`, the parent receipts were
          # never written, and Stage 3 then refused with
          # `parent-stage2-sanity-unavailable` on a Stage 2 that WAS admitted.
          # Both sides must read the same variable -- see
          # doc/08_tracking/bug/stage2_parent_receipt_publish_passes_wrong_candidate_path_2026-09-13.md
          # and scripts/check/check-stage2-parent-receipt-candidate-binding.shs.
          # The receipts still land beside ${stage2_bin} (stage2_parent_dir
          # above); only the identity argument changes.
          sh "${repo_root}/scripts/bootstrap/publish-stage2-parent-receipts.shs" \
            "${stage2_admitted_absolute}" \
            "${stage2_admission_receipt_absolute}" \
            "$(absolute_path "${stage3_source_before}")" \
            "$(absolute_path "${runtime_admitted_snapshot}")" \
            "$(absolute_path "${tool_authority_before}")" \
            "$(absolute_path "${stage2_parent_sanity}")" \
            "$(absolute_path "${stage2_parent_provenance}")" \
            "${bootstrap_stage2_parent_authority}" || {
            echo "error: could not publish producer-bound Stage 2 parent receipts" >&2
            exit 1
          }
          # Close the operational gap recorded in
          # doc/08_tracking/bug/stage3_resume_receipt_chain_unreachable_from_seed_producer_2026-09-13.md
          # (site 20): every receipt the Stage 3 gate reads now has a producer,
          # but nothing invoked the LAST one, so a seed-rooted lane admitted a
          # Stage 2 and then had no way to reach Stage 3. The producer below
          # re-verifies the parent authority itself (stage2 binary + the two
          # receipts published immediately above) and refuses on any mismatch,
          # so invoking it here grants no trust the operator did not already
          # establish -- it only removes a manual transcription step. The typed
          # reason is still the operator's: no default, no invention.
          if [ -n "${produce_stage3_receipt_reason}" ]; then
            stage3_planner_receipt="${output_dir}/stage3-planner-admission.receipt"
            rm -f "${stage3_planner_receipt}"
            # The producer allowlists its --bootstrap-output to <repo>/build/**
            # or to the root named by SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT.
            # Centralized storage puts this run's output outside <repo>/build,
            # so without this the producer refuses its own lane's directory with
            # bootstrap-output-outside-allowlisted-root. The value passed is not
            # a caller-chosen path: it is exactly ${output_dir}, the directory
            # this script already selected, created and locked, so the allowlist
            # is narrowed to this run's own output and nothing else. An
            # explicitly configured root still wins.
            if ! env "SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT=${SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT:-${output_dir}}" \
              sh "${repo_root}/scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs" \
              "--target=//bootstrap:stage3" \
              "--reason=${produce_stage3_receipt_reason}" \
              "--planner-backend=${backend}" \
              "--parent-compiler=${stage2_bin}" \
              "--bootstrap-output=${output_dir}" \
              "--out=${stage3_planner_receipt}"; then
              echo "error: could not produce the Stage 3 planner admission receipt" >&2
              rm -f "${stage3_planner_receipt}"
              exit 1
            fi
            [ -f "${stage3_planner_receipt}" ] || {
              echo "error: Stage 3 planner admission producer wrote no receipt" >&2
              exit 1
            }
            echo "bootstrap-policy: stage3-planner-receipt=${stage3_planner_receipt}"
            echo "bootstrap-policy: resume with: sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted=${output_dir} --bootstrap-receipt=${stage3_planner_receipt}"
          fi
          if [ -n "${produce_managed_receipt_reason}" ]; then
            managed_stage4_planner_receipt="$(absolute_path "${output_dir}/managed-stage4-planner-admission-v2.env")"
            if ! env "SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT=${SIMPLE_BOOTSTRAP_EXTERNAL_OUTPUT_ROOT:-${output_dir}}" \
              sh "${repo_root}/scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs" \
              "--target=//bootstrap:stage4" \
              "--reason=${produce_managed_receipt_reason}" \
              "--planner-backend=${backend}" \
              "--parent-compiler=${stage2_bin}" \
              "--bootstrap-output=${output_dir}" \
              "--out=${managed_stage4_planner_receipt}"; then
              echo "error: could not produce the managed Stage 4 planner admission" >&2
              exit 1
            fi
            [ -f "${managed_stage4_planner_receipt}" ] || {
              echo "error: managed Stage 4 planner admission producer wrote no receipt" >&2
              exit 1
            }
            echo "bootstrap-policy: managed-stage4-planner-receipt=${managed_stage4_planner_receipt}"
            echo "bootstrap-policy: resume with: sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-managed-from-admitted=${output_dir} --bootstrap-receipt=${managed_stage4_planner_receipt}"
          fi
        fi
      fi
    fi
  fi
  if [ "${stage2_status}" -ne 0 ]; then
    # A failing stage must say WHY. Before this, stage2 could exit 1 with a
    # 0-byte stage2-native-build.log and no error text anywhere, and the three
    # distinct causes (wrapper precondition refusal / compiler died unflushed /
    # exit-125 post-run verification) were indistinguishable and all silent.
    # The classification is a separate guard so it is exercisable by
    # `--selftest` without running a bootstrap.
    # doc/08_tracking/bug/bootstrap_stage2_silent_exit1_empty_log_2026-08-17.md
    #
    # Pass EVERY log a stage-2 sub-step can write, not just the native-build
    # one. `stage2_status` is set by the native-build AND by the post-build
    # sanity gate, the receiver check and the admission publish, each of which
    # writes its own file. On 2026-09-07 the build SUCCEEDED ("Build complete:
    # 834 compiled, 0 cached, 0 failed") and the SANITY GATE failed with
    # `native-capsule-source-mutated:...hello_world`; because only the
    # native-build log was passed, this guard scanned a clean success log and
    # reported UNDIAGNOSABLE, sending two separate runs to the wrong file. The
    # guard now scans every `--log` and names the one that carried the reason.
    sh "${repo_root}/scripts/check/check-stage-log-diagnosable.shs" \
      --stage stage2 \
      --status "${stage2_status}" \
      --log "${log_dir}/stage2-native-build.log" \
      --log "${log_dir}/stage2-native-build.log.refusal" \
      --log "${stage2_sanity_evidence}.frontend-failure.log" \
      --log "${stage2_sanity_evidence}.frontend-driver.log" \
      --log "${stage2_sanity_evidence}.frontend-bootstrap-0.log.hello-world-positional" \
      --log "${stage2_sanity_evidence}.frontend-bootstrap-1.log.hello-world-positional" \
      --log "${stage2_sanity_evidence}.frontend-bootstrap-0.log" \
      --log "${stage2_sanity_evidence}.frontend-bootstrap-1.log" \
      --log "${stage2_receiver_log}" \
      --transcript "${stage3_provenance_dir}/stage2-command.transcript" >&2
    stage2_diag_status=$?
    if [ "${stage2_diag_status}" -ne 0 ]; then
      echo "error: stage2 failed with NO diagnostic text (see the block above);" >&2
      echo "       this is itself a defect — a stage that dies must leave evidence." >&2
    fi
    if [ "${strict_bootstrap}" -eq 1 ]; then
      echo "error: strict bootstrap stage2 failed (exit ${stage2_status}); refusing seed fallback" >&2
      exit "${stage2_status}"
    fi
    echo "  warning: stage2 native-build failed (exit ${stage2_status}); Stage 3/full CLI unavailable" >&2
    echo "  warning: see the stage2 logs above; a sanity \"frontend smoke exited 124\" is a slow 1-module build, not empty MIR bodies (raise host config sanity_build_timeout_seconds, or COMPILER_BUILD_TIMEOUT_SECONDS; doc/08_tracking/bug/stage2_one_module_build_276s_vs_10s_first_object_2026-11-19.md). Empty-MIR stubs: doc/08_tracking/bug/bootstrap_stage2_empty_mir_bodies_2026-07-05.md" >&2
  fi

  if [ "${stage2_status}" -eq 0 ]; then
    # Producer-scoped compatibility-manifest gate. The manifest and the M2
    # reverse-reference authority it binds exist ONLY in the pure-Simple driver
    # (driver_aot_native_output.spl:398 / reverse_reference_receipt.spl:243);
    # `grep -rn PHASE2_COMPATIBILITY_MANIFEST src/compiler_rust/` is empty and
    # so is the seed's reverse-reference grep, so a seed-produced Phase-2 cache
    # can never carry one. The gate is NOT dropped: it is scoped on a POSITIVE
    # producer fact computed before Stage 2 ran, a skip leaves evidence on
    # disk, and Stage 3 still gets MANIFEST_READ and therefore admits ZERO
    # Phase-2 reuse without a manifest. Selftest is fatal inside the checker.
    # doc/08_tracking/bug/stage2_compatibility_manifest_unwritable_by_rust_seed_2026-09-13.md
    stage2_compat_producer_kind=$(
      bootstrap_phase2_compat_producer_kind \
        "${bootstrap_stage2_parent_override}"
    ) || {
      echo "error: could not determine the Stage 2 producer kind" >&2
      exit 1
    }
    sh "${repo_root}/scripts/check/check-stage2-compat-manifest-gate.shs" \
      "--producer-kind=${stage2_compat_producer_kind}" \
      "--manifest=${stage2_compatibility_manifest_absolute}" \
      "--evidence=${stage2_compatibility_manifest_absolute}.not-published" \
      "--producer-path=${stage2_seed_absolute}" || exit 1
    # Claim the lane BEFORE sealing the cache. resume-stage3-from-admitted.sh
    # runs check-cache-scope-ownership.shs over this exact dir with lane
    # `stage2` (:549); with no marker present the guard takes its "unowned or
    # brand-new cache: claim it" branch and WRITES `.cache_scope` -- into a dir
    # this line has already made read-only. The write failed `Permission
    # denied`, the guard returned 2 => `ERROR — nothing was checked`, and
    # Stage 3 aborted before doing any work, on a Stage 2 that was properly
    # admitted. Stage 2 sealed a cache it never claimed, and Stage 3 could not
    # claim it because it was sealed. Writing the marker here closes that
    # ordering gap: the lane that owns the cache stamps it while the dir is
    # still writable, and the resume then finds a matching marker and writes
    # nothing. Fail closed, exactly like the resume side -- a cache already
    # stamped by a FOREIGN lane is still refused, which is the property the
    # guard exists for.
    bootstrap_cache_scope_guard="${repo_root}/scripts/check/check-cache-scope-ownership.shs"
    if [ -f "${bootstrap_cache_scope_guard}" ]; then
      sh "${bootstrap_cache_scope_guard}" "${stage2_cache_absolute}" stage2 || {
        echo "error: Stage 2 native cache belongs to a foreign lane scope" >&2
        exit 1
      }
    fi
    chmod -R a-w "${stage2_cache_absolute}"
    if [ -f "${stage2_compatibility_manifest_absolute}" ]; then
      chmod 400 "${stage2_compatibility_manifest_absolute}"
    fi
  fi

  # Stage 2 compiler tests (--full-bootstrap).
  #
  # Until this step, Stage 2 ended at admission: it built the compiler, probed
  # it on a hello world (sanity), probed one struct-receiver/runtime capability,
  # admitted it, published the parent receipts and the frozen runtime capsule,
  # and sealed the native cache. Nothing ever RAN a compiler test with it. A
  # Stage 2 that compiles three lines but cannot build its own test runner, or
  # whose test runner fails the compiler suites, stayed invisible until Stage 3
  # or later — which is the whole point of having a Phase 2 at all.
  #
  # This does not invent a mechanism. `bootstrap-phase-verification.shs
  # --phase=stage2` is the repo's existing executable Phase 2 gate (the same one
  # run-linux-phase2-tests.shs and run-freebsd-phase2-tests.shs drive after the
  # fact, and the one named as authoritative in
  # doc/09_report/phase2_binary_verification_blocked_2026-09-21.md). It resolves
  # the bound runtime capsule itself via phase2-runtime-binding.shs resolve — so
  # no --runtime-path is passed and no path-equality assumption is made — then
  # builds a phase-bound full CLI and `simple_test_runner` FROM this Stage 2
  # compiler (compiler_cli_build / test_runner_build) and runs
  # compiler_bootstrap_tests, interpreter_* and loader_* through them under
  # --verification-require-test-json and a frozen command-owner receipt.
  #
  # The "compiler test binary" therefore does not pre-exist: Stage 2 produces
  # it. Absence of it is a FAILED test_runner_build, which the summary check
  # below treats as an error, never as a skip.
  #
  # It necessarily runs AFTER admission, because the verifier reads
  # admission.env and the capsule published immediately above. Ordering note in
  # the report below: on failure the admitted binary, its receipts and the
  # capsule are already on disk, so this step writes rejection evidence and
  # refuses the run rather than retracting them — there is no post-admission
  # retraction idiom in this script (stage2-rejected/ is pre-admission only).
  # No existing gate, receipt or admission step is relaxed to make room here.
  if [ "${stage2_status}" -eq 0 ]; then
    stage2_tests_root="${output_dir}/stage2-compiler-tests/${PLATFORM}"
    stage2_tests_work="${stage2_tests_root}/verification"
    stage2_tests_summary="${stage2_tests_work}/summary.env"
    stage2_tests_evidence="${stage2_tests_root}/stage2-compiler-tests.env"
    stage2_tests_rejection="${stage2_tests_root}/rejection.env"
    stage2_tests_log="${log_dir}/stage2-compiler-tests.log"
    mkdir -p "${stage2_tests_root}" || {
      echo "error: cannot create the Stage 2 compiler-test evidence root" >&2
      exit 1
    }
    # A previous run may have left these 400; clear them so this run records
    # truthfully instead of inheriting a stale verdict (same failure mode the
    # stage2-rejected receipts already guard against above).
    # A deferral (--defer-stage2-compiler-tests) clears them itself only AFTER
    # its new marker is in place, so the output is never left without both a
    # marker and a verdict. A prior deferred.env is kept here: it names an
    # older candidate, so every gate refuses this output until the PASS below
    # removes it.
    [ "${defer_stage2_compiler_tests}" -eq 1 ] ||
      rm -f "${stage2_tests_evidence}" "${stage2_tests_rejection}"
    # Absence of the artifact under test is an ERROR, never a silent pass.
    [ -f "${stage2_admitted_bin}" ] && [ -x "${stage2_admitted_bin}" ] || {
      echo "error: Stage 2 compiler tests have nothing to run: no executable admitted compiler at ${stage2_admitted_bin}" >&2
      exit 1
    }
    [ -f "${stage2_admission_receipt}" ] || {
      echo "error: Stage 2 compiler tests have no admission receipt at ${stage2_admission_receipt}" >&2
      exit 1
    }
    # Under `set -eu` (line 114), a bare `sha=$(cmd)` with `cmd` failing would
    # exit the script on that line -- before a later `status=$?` line ever
    # runs -- so the diagnostic below would never print. Initialize the
    # status and let `|| stage2_tests_hash_status=$?` capture a nonzero exit
    # without tripping -e.
    stage2_tests_hash_status=0
    stage2_tests_sha=$(bootstrap_stage3_hash_file "${stage2_admitted_bin}") || stage2_tests_hash_status=$?
    # bootstrap_stage3_hash_file's own body is a pipeline (`sha256sum "$1" |
    # awk '{print $1}'`, or the shasum/sha256/openssl equivalents): if the
    # hashing command fails but awk still runs (on no input, awk exits 0 and
    # prints nothing), the FUNCTION's exit status is awk's, so `|| { ... }`
    # on the call above would never fire even though the hash is empty.
    # Check the captured status directly (never through a further pipe) AND
    # require non-empty output before trusting this value for anything --
    # especially before the prune below, which would otherwise delete the
    # CURRENT hash's own cache/output dirs (never anything outside this
    # tree, but it silently discards a warm cache on every such failure).
    [ "${stage2_tests_hash_status}" -eq 0 ] && [ -n "${stage2_tests_sha}" ] || {
      echo "error: cannot hash the admitted Stage 2 compiler for verification (status=${stage2_tests_hash_status}, sha='${stage2_tests_sha}')" >&2
      exit 1
    }
    # --defer-stage2-compiler-tests (only with --stop-after-stage2, enforced at
    # startup): Stage 2 is built, sanity-admitted and receipted above, but the
    # matrix is NOT run here and is NOT passed. The candidate-bound marker
    # makes every Stage 3/4 resume refuse this output until
    # admit-built-stage2-compiler-tests.shs runs the full matrix and publishes
    # its PASS receipt (verify-stage2-compiler-tests.shs check / --if-deferred).
    # -- defer-stage2-matrix begin (executed by managed-stage2-tests-resume-test.shs)
    if [ "${defer_stage2_compiler_tests}" -eq 1 ]; then
      [ "${stop_after_stage2}" -eq 1 ] || {
        echo "error: --defer-stage2-compiler-tests requires --stop-after-stage2" >&2
        exit 64
      }
      stage2_tests_deferred=$(sh "${repo_root}/scripts/bootstrap/lib/verify-stage2-compiler-tests.shs" --defer \
        "$(absolute_path "${output_dir}")" "${PLATFORM}" "${stage2_admitted_absolute}" \
        "${stage2_tests_sha}") || {
        echo "error: could not record the deferred Stage 2 compiler-test matrix" >&2
        exit 1
      }
      echo "Stage 2 admitted; compiler-test matrix DEFERRED (not run, not passed); stopping before Stage 3."
      echo "bootstrap-policy: stage2-compiler-tests=DEFERRED marker=${stage2_tests_deferred}"
      echo "bootstrap-policy: every Stage 3/4 resume (including any resume command printed above) is refused until: sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs --source-root=${repo_root} --output=$(absolute_path "${output_dir}") --platform=${PLATFORM} --backend=${backend}"
      bootstrap_verdict "DEFERRED: stage=stage2 exit=0 signal=none reason=stage2-compiler-tests-deferred matrix=not-run marker=${stage2_tests_deferred}"
      exit 0
    fi
    # -- defer-stage2-matrix end
    # Prune stale per-hash cache/output dirs from earlier bootstraps before
    # running. The verifier keys its object cache and built-tool output dirs
    # by this Stage 2 compiler's own hash (perf/mem audit of PR #1458,
    # 2026-09-24), which changes on essentially every bootstrap, so nothing
    # ever deleted the PREVIOUS hash's cache/output dir; left alone, disk use
    # under stage2-compiler-tests/<PLATFORM>/ grows without bound across
    # repeated bootstraps. Keep only the directory matching the CURRENT
    # admitted-compiler hash; everything else here is dead weight from a
    # compiler that is no longer the admitted Stage 2 binary.
    for stage2_tests_stale_root in \
      "${stage2_tests_root}/cache/compiler-tools/stage2" \
      "${stage2_tests_root}/cache/tool_builds/stage2" \
      "${stage2_tests_work}/outputs/compiler-tools/stage2" \
      "${stage2_tests_work}/outputs/tool-builds/stage2"; do
      [ -d "${stage2_tests_stale_root}" ] || continue
      for stage2_tests_stale_dir in "${stage2_tests_stale_root}"/*; do
        [ -d "${stage2_tests_stale_dir}" ] || continue
        [ "$(basename "${stage2_tests_stale_dir}")" = "${stage2_tests_sha}" ] && continue
        rm -rf "${stage2_tests_stale_dir}" ||
          echo "warning: could not prune stale Stage 2 compiler-test dir: ${stage2_tests_stale_dir}" >&2
      done
    done
    # The verifier accepts normal or full only; every other bootstrap strategy
    # (adhoc, unset) maps onto its normal matrix, which already includes the
    # compiler-bootstrap, interpreter and loader suites at Stage 2.
    case "${SIMPLE_BOOTSTRAP_STRATEGY:-normal}" in
      full) stage2_tests_strategy=full; stage2_tests_profile=full ;;
      *) stage2_tests_strategy=normal; stage2_tests_profile=slim ;;
    esac
    # Timeout/worker realism (perf/mem audit of PR #1458): the outer per-task
    # timeout (BOOTSTRAP_VERIFY_TIMEOUT_SECONDS, verifier default 1800s) binds
    # a cold full-CLI/test-runner native-build, and documented full-CLI builds
    # of this same closure took 18-40+ minutes elsewhere -- 1800s is not
    # realistic on a cold cache, especially on Windows (slower spawns,
    # Defender, cold cache, and native-build's own worker default is already
    # sized in hours for exactly this reason). Raise it, and raise it further
    # still on Windows (MSYS/MINGW/CYGWIN via `uname -s`) until real Windows
    # numbers exist. Also default the test-runner's own internal worker count
    # above the verifier's built-in default of 1 (fully sequential); nothing
    # in this codebase's `--parallel --max-workers=N` test-runner path
    # (already used elsewhere in bootstrap-phase-verification.shs) documents
    # it as unsafe for this suite. Capped at 4, matching the audit's own
    # min(nproc/2, 4) recommendation rather than the verifier's wider
    # accepted range (1-12): per-worker RSS in interpreter mode is unmeasured
    # here and this repo has SIGKILL-for-memory history on large parses
    # (bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20.md), so this
    # stays conservative pending a real measurement. Scoped to this stage-2
    # step only via the subshell below -- other bootstrap-phase-verification
    # .shs callers (stage1/stage3/stage4, run-*-phase2-tests.shs) keep their
    # own defaults.
    case "$(uname -s 2>/dev/null || :)" in
      MINGW*|MSYS*|CYGWIN*) stage2_tests_timeout_default=21600 ;;
      Darwin) stage2_tests_timeout_default=4500 ;;
      *) stage2_tests_timeout_default=3600 ;;
    esac
    # Unscaled here; the whole-build plan below scales it by the worker fit.
    stage2_tests_timeout_seconds=${BOOTSTRAP_VERIFY_TIMEOUT_SECONDS:-${stage2_tests_timeout_default}}
    # `jobs` (this bootstrap's own --jobs selection) is expected to already be
    # a resolved integer by the time this step runs (bootstrap_select_jobs,
    # sourced from bootstrap-jobs.shs above, replaces a symbolic
    # full/half/min/auto with a real host CPU count). Do not trust that
    # blindly: a symbolic or empty value here would otherwise silently
    # collapse to 1 test worker / 1 build thread even on a wide host
    # (observed: `--jobs=full --stop-after-stage2` on a 24-thread host).
    # Re-resolve a real host CPU count whenever `jobs` is not a plain
    # positive integer, reusing bootstrap_detect_host_cpus (same
    # nproc -> getconf _NPROCESSORS_ONLN -> sysctl -> NUMBER_OF_PROCESSORS
    # probe chain bootstrap-jobs.shs itself uses, so Windows Git Bash where
    # `nproc` is absent still resolves via NUMBER_OF_PROCESSORS).
    case "${jobs:-}" in
      ''|*[!0-9]*|0)
        # `0` is included here (not just empty/non-numeric): a literal
        # --jobs=0 is not a valid worker count either, and letting it
        # through would divide-derive a 0 build-thread count that
        # bootstrap-phase-verification.shs's own `case "$build_threads" in
        # ''|*[!0-9]*|0) die ...` (:164) rejects outright, killing the
        # verifier instead of just re-detecting a sane count here.
        stage2_tests_cpu_basis=$(bootstrap_detect_host_cpus 2>/dev/null || :)
        case "${stage2_tests_cpu_basis}" in
          ''|*[!0-9]*|0) stage2_tests_cpu_basis=1 ;;
        esac
        ;;
      *) stage2_tests_cpu_basis=${jobs} ;;
    esac
    stage2_tests_workers=${BOOTSTRAP_VERIFY_TEST_WORKERS:-}
    if [ -z "${stage2_tests_workers}" ]; then
      # Capped at 4, matching the audit's own min(nproc/2, 4) recommendation
      # rather than the verifier's wider accepted range (1-12): per-worker
      # RSS in interpreter mode is unmeasured here and this repo has
      # SIGKILL-for-memory history on large parses
      # (bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20.md), so
      # this stays conservative pending a real measurement. Confirmed still
      # appropriate after the build-thread memory review below: each test
      # worker here runs `simple_test_runner` against ALREADY-BUILT CLI/
      # test-runner binaries (spec-by-spec interpreter execution), not a
      # fresh whole-entry-closure native-build per worker, so it is not the
      # same 2.4-2.7 GB-per-worker cost native-build threads carry. 4 stays
      # the cap pending a real per-worker RSS measurement of this path.
      stage2_tests_workers=$((stage2_tests_cpu_basis / 2))
      [ "${stage2_tests_workers}" -ge 1 ] || stage2_tests_workers=1
      [ "${stage2_tests_workers}" -le 4 ] || stage2_tests_workers=4
    fi
    # Portable free-memory probe (perf/mem re-review, 2026-09-24): deriving
    # build threads from CPU count alone (the prior version of this step)
    # is wrong by the repo's own numbers -- shard_mem_clamp.spl and the
    # 2026-08-18 bug record measure each native-build worker at 2.4-2.7 GB
    # with nothing shared between workers, and a 16-worker run was already
    # OOM-killed at ~40 GB. On a 24-thread/64 GB host, 24 threads would ask
    # for ~58-65 GB against ~36-52 GB free. The existing memory clamp
    # (bootstrap_build_jobs_memory_clamp, bootstrap-build-jobs-policy.shs)
    # reads only /proc/meminfo, which does not exist on Windows -- this
    # step's own primary target -- so it is reimplemented here per-platform:
    # Linux via /proc/meminfo MemAvailable, macOS via hw.pagesize + vm_stat
    # "Pages free", FreeBSD via hw.pagesize + vm.stats.vm.v_free_count, and
    # Windows via `Get-CimInstance Win32_OperatingSystem` (FreePhysicalMemory
    # is already reported in KiB). Any detection failure leaves
    # stage2_tests_free_kib empty, which the build-threads block below
    # treats as "assume the worst" (falls back to the 8-thread hard ceiling
    # below, never to the full CPU count).
    stage2_tests_free_kib=""
    case "$(uname -s 2>/dev/null || :)" in
      Linux)
        if [ -r /proc/meminfo ]; then
          stage2_tests_free_kib=$(awk '/^MemAvailable:/ { print $2; exit }' /proc/meminfo 2>/dev/null)
        fi
        ;;
      Darwin)
        # `|| :` on every `$(sysctl ...)`/`$(vm_stat ...)` substitution below:
        # under `set -eu` (line 114), a failing command substitution on its
        # own line exits the WHOLE SCRIPT immediately (verified:
        # `sh -c 'set -eu; x=$(false); echo survived'` -> exit 1, no output)
        # rather than merely leaving the variable empty for the numeric
        # guard below to catch -- so a missing/failing sysctl or vm_stat
        # must never be allowed to propagate a nonzero status here.
        # "Pages free" alone undercounts real headroom: macOS also reports
        # inactive/purgeable/speculative pages as reclaimable without
        # swapping, so sum all four the way `vm_stat`'s own summary line
        # implies (matches the intent of MemAvailable on Linux, not just
        # MemFree).
        stage2_tests_page_size=$(sysctl -n hw.pagesize 2>/dev/null || :)
        stage2_tests_vm_stat_out=$(vm_stat 2>/dev/null || :)
        stage2_tests_free_pages=$(printf '%s\n' "${stage2_tests_vm_stat_out}" |
          awk '
            /^Pages free:/ { gsub(/\./, "", $3); sum += $3 }
            /^Pages inactive:/ { gsub(/\./, "", $3); sum += $3 }
            /^Pages purgeable:/ { gsub(/\./, "", $3); sum += $3 }
            /^Pages speculative:/ { gsub(/\./, "", $3); sum += $3 }
            END { print sum + 0 }
          ')
        case "${stage2_tests_page_size}" in ''|*[!0-9]*) stage2_tests_page_size="" ;; esac
        case "${stage2_tests_free_pages}" in ''|*[!0-9]*) stage2_tests_free_pages="" ;; esac
        if [ -n "${stage2_tests_page_size}" ] && [ -n "${stage2_tests_free_pages}" ]; then
          stage2_tests_free_kib=$(( stage2_tests_page_size * stage2_tests_free_pages / 1024 ))
        fi
        ;;
      FreeBSD)
        # Same `|| :` reasoning as the Darwin branch above. Also add
        # v_inactive_count: FreeBSD's v_free_count alone is the same
        # undercount as macOS's "Pages free" -- inactive pages are
        # reclaimable without swapping.
        stage2_tests_page_size=$(sysctl -n hw.pagesize 2>/dev/null || :)
        stage2_tests_free_count=$(sysctl -n vm.stats.vm.v_free_count 2>/dev/null || :)
        stage2_tests_inactive_count=$(sysctl -n vm.stats.vm.v_inactive_count 2>/dev/null || :)
        case "${stage2_tests_page_size}" in ''|*[!0-9]*) stage2_tests_page_size="" ;; esac
        case "${stage2_tests_free_count}" in ''|*[!0-9]*) stage2_tests_free_count="" ;; esac
        case "${stage2_tests_inactive_count}" in ''|*[!0-9]*) stage2_tests_inactive_count="" ;; esac
        if [ -n "${stage2_tests_page_size}" ] && [ -n "${stage2_tests_free_count}" ]; then
          stage2_tests_free_pages=$(( stage2_tests_free_count + ${stage2_tests_inactive_count:-0} ))
          stage2_tests_free_kib=$(( stage2_tests_page_size * stage2_tests_free_pages / 1024 ))
        fi
        ;;
      MINGW*|MSYS*|CYGWIN*)
        if command -v powershell.exe >/dev/null 2>&1; then
          # WMI can stall; bound it with `timeout` when available (this repo
          # already requires POSIX sh + clang-only tooling, not extra
          # dependencies, and `timeout` is coreutils, already assumed
          # elsewhere in this script). -NonInteractive plus redirecting
          # stdin from /dev/null stops a stalled/broken WMI provider from
          # ever presenting a prompt this non-interactive step cannot answer.
          if command -v timeout >/dev/null 2>&1; then
            stage2_tests_free_kib=$(timeout 30 powershell.exe -NoProfile -NonInteractive -Command \
              "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory" </dev/null 2>/dev/null |
              tr -d '\r\n ') || :
          else
            stage2_tests_free_kib=$(powershell.exe -NoProfile -NonInteractive -Command \
              "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory" </dev/null 2>/dev/null |
              tr -d '\r\n ') || :
          fi
        fi
        ;;
    esac
    case "${stage2_tests_free_kib}" in ''|*[!0-9]*) stage2_tests_free_kib="" ;; esac
    # An explicit BOOTSTRAP_VERIFY_BUILD_THREADS is a deliberate override: it
    # bypasses the free-memory derivation and the 8-thread hard ceiling below
    # -- the caller who sets this env var is asserting they already know the
    # safe count for their host. Either way the count is an UPPER bound for
    # the whole-build phase pricing in the subshell below, which reduces it to
    # the workers the host budget holds at the per-worker floor (it never
    # raises it, and never caps below the floor instead of reducing).
    stage2_tests_build_threads=${BOOTSTRAP_VERIFY_BUILD_THREADS:-}
    # phase2.shs already fitted the low-cap lane to one worker. Recover the
    # ordinary host request for deadline accounting only. Keep the fit for
    # admission, pricing and execution, including the explicit-cap path.
    stage2_serial_request=
    if [ -z "${stage2_tests_build_threads}" ] ||
       [ "${SIMPLE_PHASE2_SERIAL_VERIFY_DEFAULT:-0}:${stage2_tests_build_threads}" = 1:1 ]; then
      if [ -n "${stage2_tests_free_kib}" ]; then
        # free_GB / 3, per the measured ~2.4-2.7 GB/worker above (3 GB divisor
        # leaves headroom rather than assuming the tightest measured figure).
        stage2_tests_build_threads=$(( stage2_tests_free_kib / 1024 / 1024 / 3 ))
      else
        # Detection failed outright: fall back to the conservative 8-thread
        # ceiling below, never to the (potentially much larger) CPU count.
        stage2_tests_build_threads=8
      fi
      case "${stage2_tests_build_threads}" in ''|*[!0-9]*) stage2_tests_build_threads=8 ;; esac
      [ "${stage2_tests_build_threads}" -ge 1 ] || stage2_tests_build_threads=1
      [ "${stage2_tests_build_threads}" -le "${stage2_tests_cpu_basis}" ] ||
        stage2_tests_build_threads=${stage2_tests_cpu_basis}
      # Hard ceiling regardless of how much memory is free -- this is a
      # native-build worker count, not a job-scheduling optimization target.
      [ "${stage2_tests_build_threads}" -le 8 ] || stage2_tests_build_threads=8
      if [ "${SIMPLE_PHASE2_SERIAL_VERIFY_DEFAULT:-0}:${BOOTSTRAP_VERIFY_BUILD_THREADS:-}" = 1:1 ]; then
        stage2_serial_request=${stage2_tests_build_threads}
        stage2_tests_build_threads=1
      fi
    fi
    echo "Stage 2: compiler tests (phase verification matrix, strategy=${stage2_tests_strategy}, profile=${stage2_tests_profile}, timeout=${stage2_tests_timeout_seconds}s before worker-fit scaling, build-threads=${stage2_tests_build_threads}, test-workers=${stage2_tests_workers})"
    # Without a milestone the progress watcher reads this multi-minute step as a
    # hang between Stage 2 and Stage 3.
    stage2_tests_attempt_id=$(bootstrap_stage2_attempt_id "$stage2_tests_root")
    bootstrap_progress_mark stage2-compiler-tests \
      "$(absolute_path "${stage2_tests_log}")"
    stage2_tests_status=0
    # Status is captured directly from the subshell, never through a pipe: a
    # pipeline's $? is the last stage's status and has produced false greens in
    # this repo before.
    (
      cd "${repo_root}" || exit 125
      BOOTSTRAP_VERIFY_TEST_WORKERS="${stage2_tests_workers}"
      BOOTSTRAP_VERIFY_BUILD_THREADS="${stage2_tests_build_threads}"
      # Serialize the two full-closure tool builds (verifier default is 2
      # concurrent, half threads each). Measured 2026-10-16 (cycles 44-48):
      # each build's group-scoped tree peaks at 10.5-12.6 GiB (watchdog
      # receipts, cold cache), so two concurrent builds sum past any campaign
      # cap the policy admits -- the hard ceiling is 24 GiB, priced for "one
      # build at a time" -- and the campaign watchdog kills the whole matrix
      # tree at the cap (~10 min into the first heavy task, at ANY cap).
      # Serial rows keep a single build tree under the cap; each build then
      # also gets the full build-thread count instead of half.
      BOOTSTRAP_VERIFY_TOOL_BUILD_CONCURRENCY="${BOOTSTRAP_VERIFY_TOOL_BUILD_CONCURRENCY:-1}"
      # A valid Linux /proc observation can exceed the watchdog's global
      # one-second default while the full-CLI verifier is CPU- and
      # memory-bound.  The 2026-10-15 release_phase3 run completed 29,459
      # samples, stayed below its RSS cap (5,704,716 < 5,859,375 KiB), then
      # failed closed when two otherwise-complete observations took up to
      # 7.7 seconds.  Give this bounded, long-running verification lane the
      # same explicit headroom as other production builders without changing
      # its 100 ms cadence or RSS ceiling.  Preserve a caller-selected value.
      SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS="${SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS:-10000}"
      # The AST "expr env mirror" (nodes.spl expr_env_mirror_enabled) activates
      # under SIMPLE_BOOTSTRAP=1 unless SIMPLE_NATIVE_ARENA_DECLS=1: every
      # expression-node field write then setenv()s a mirror key, and the
      # per-setenv environ scan makes parsing large sources (e.g. the 430 KB
      # office/sheets/formula.spl, tens of thousands of nodes) take minutes
      # per file. The HIR shard worker re-parses the whole closure and never
      # reaches its first claim inside the row's 600 s internal timeout
      # (BLOCKED exit=-2 claimed=0). The stage2 producer build already runs
      # with SIMPLE_NATIVE_ARENA_DECLS=1 (stage2-command transcript); export
      # the same flag here so the verification lane matches its producer.
      SIMPLE_NATIVE_ARENA_DECLS="${SIMPLE_NATIVE_ARENA_DECLS:-1}"
      export SIMPLE_NATIVE_ARENA_DECLS
      # Row time budget: a cold full-CLI tool build on this host needs roughly
      # 10-15 minutes through parse, transient-heap promote, claim, and lower
      # (measured 2026-10-18: the streaming-surface promote alone --
      # rt_transient_heap_promote's per-surface full-heap retain scan -- runs
      # minutes past the 600 s default). The default kills the HIR shard worker
      # mid-promote with the same BLOCKED exit=-2 claimed=0 signature as the
      # mirror stall. Size the per-row internal native-build timeout for the
      # host; callers may override. Published after the whole-build plan below,
      # scaled by its worker reduction (bootstrap_tree_rss_scaled_timeout).
      # Darwin 24 GB hosts fit 1 HIR/MIR worker (scale=4) at ~0.71 modules/s over
      # ~4469 modules (~870s setup + ~6300s HIR = ~7170s single uninterrupted pass),
      # so 1800s->7200s fails on any retry
      # (stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16);
      # 3600s/4500s scale to 14400s/18000s at scale=4.
      case "$(uname -s 2>/dev/null || :)" in
        MINGW*|MSYS*|CYGWIN*) stage2_native_internal_default=14400 ;;
        Darwin) stage2_native_internal_default=3600 ;;
        *) stage2_native_internal_default=1800 ;;
      esac
      # Canonical source-derived tests consume their admitted producer, as in
      # run-release-stage2-qualified.shs. Explicit delegation remains opt-in and
      # subject to the phase verifier's existing real MC/DC waiver requirements.
      BOOTSTRAP_STAGE2_TEST_DELEGATE="${BOOTSTRAP_STAGE2_TEST_DELEGATE:-0}"
      export BOOTSTRAP_VERIFY_TEST_WORKERS BOOTSTRAP_VERIFY_BUILD_THREADS \
        BOOTSTRAP_VERIFY_TOOL_BUILD_CONCURRENCY BOOTSTRAP_STAGE2_TEST_DELEGATE
      export SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS
      # This phase wraps whole full-CLI closure builds. The compile-worker
      # budget floored it at 5.59 GiB, and the host-fraction phase cap clamped
      # to the 48 GiB compile-worker ceiling (3 workers x 15.6 GiB, killed
      # before HIR; exit 88 both ways, doc/08_tracking/bug/tree_rss_floor_
      # kills_stage2_compiler_tests_on_large_hosts_2026-10-15.md, data points
      # 5-6). Price it per worker at the measured floor instead, and run only
      # as many workers as the host budget holds at that price: the derived
      # build-thread count above is an upper bound here, the policy publishes
      # the fitted count as BOOTSTRAP_VERIFY_BUILD_THREADS (plus the cap, and
      # the elevated ceiling when the cap is above the default ceiling, which
      # the campaign and row owners admit under real host headroom). An
      # explicit cap is kept untouched. See bootstrap_tree_rss_whole_build_export.
      # Host-config matrix knobs (W27/W32/W36) first: an env var left unset is
      # filled from mir_sharding / mir_shard_count / mir_shard_worker_kib (the
      # whole-build plan below keeps a set SIMPLE_MIR_SHARD_WORKER_KB), and the
      # caller/host frontend cache value replaces the SIMPLE_FRONTEND_CACHE=1
      # the Stage 2 cache setup exported. All four cross into each tool row via
      # phase-c-backend-commands.shs bootstrap_phase_c_tool_row_environment_keys.
      bootstrap_host_apply_matrix_settings "${bootstrap_early_repo_root}" || exit 125
      case "${bootstrap_caller_frontend_cache:-}" in
        '') ;;
        0|1) SIMPLE_FRONTEND_CACHE=${bootstrap_caller_frontend_cache}; export SIMPLE_FRONTEND_CACHE ;;
        *) echo "error: SIMPLE_FRONTEND_CACHE must be unset, 0 or 1" >&2; exit 125 ;;
      esac
      bootstrap_tree_rss_whole_build_export "${stage2_tests_build_threads}" "${repo_root}" || {
        echo "error: ${bootstrap_tree_rss_refusal}" >&2
        exit 125
      }
      if [ -n "${stage2_serial_request}" ]; then
        bootstrap_tree_rss_plan_timeout_scale=$(bootstrap_tree_rss_timeout_scale "${stage2_serial_request}" "${BOOTSTRAP_VERIFY_BUILD_THREADS}")
        bootstrap_tree_rss_plan_summary="${bootstrap_tree_rss_plan_summary}; Phase 2 serial default fitted ${stage2_serial_request} to ${BOOTSTRAP_VERIFY_BUILD_THREADS} workers"
      fi
      # The time budgets above were calibrated for the requested worker count;
      # when the plan fits fewer workers, scale the native internal, row and
      # campaign (verifier default 7200 s) budgets by ceil(requested/fitted),
      # bounded by BOOTSTRAP_TREE_RSS_TIMEOUT_SCALE_MAX. Explicit env values
      # are honoured as-is. Run 4 (2026-11-05): 8 -> 2 workers, MIR workers
      # killed at the unscaled 1800 s with 596/3010 modules claimed.
      { bootstrap_tree_rss_scaled_timeout BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT "${stage2_native_internal_default}" &&
        bootstrap_tree_rss_scaled_timeout BOOTSTRAP_VERIFY_TIMEOUT_SECONDS "${stage2_tests_timeout_default}" &&
        bootstrap_tree_rss_scaled_timeout BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS 7200; } || {
        echo "error: ${bootstrap_tree_rss_refusal}" >&2
        exit 125
      }
      stage2_tests_timeout_seconds=${BOOTSTRAP_VERIFY_TIMEOUT_SECONDS}
      echo "stage2-compiler-tests tree RSS cap: ${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB} KiB, build-threads=${BOOTSTRAP_VERIFY_BUILD_THREADS} (${bootstrap_tree_rss_plan_summary})"
      echo "stage2-compiler-tests timeouts: native-internal=${BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT}s row=${BOOTSTRAP_VERIFY_TIMEOUT_SECONDS}s campaign=${BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS}s scale=x${BOOTSTRAP_VERIFY_TIMEOUT_SCALE} (${BOOTSTRAP_VERIFY_TIMEOUT_SOURCE})"
      sh "${repo_root}/scripts/bootstrap/bootstrap-phase-verification.shs" \
        --phase=stage2 \
        --backend="${backend}" \
        --compiler="${stage2_admitted_absolute}" \
        --compiler-sha256="${stage2_tests_sha}" \
        --strategy="${stage2_tests_strategy}" \
        --profile="${stage2_tests_profile}" \
        --hash-policy=canonical \
        --stage2-attempt-id="${stage2_tests_attempt_id}" \
        --work-root="${stage2_tests_work}" \
        --cache-root="${stage2_tests_root}/cache" \
        --source-root="${repo_root}" \
        --timeout-seconds="${stage2_tests_timeout_seconds}"
    ) >"${stage2_tests_log}" 2>&1 || stage2_tests_status=$?
    if [ "${stage2_tests_status}" -eq 0 ] && [ ! -f "${stage2_tests_summary}" ]; then
      echo "error: Stage 2 compiler tests exited 0 but wrote no verification summary" >&2
      stage2_tests_status=95
    fi
    stage2_tests_raw_status=${stage2_tests_status}
    stage2_tests_diagnostic_hold=0
    if [ -n "${BOOTSTRAP_PHASE_C_SINGLE_UNIT_REQUEST:-}" ] && [ "${stage2_tests_status}" -eq 0 ]; then
      . "${repo_root}/scripts/bootstrap/phase-c-backend-commands.shs"
      if bootstrap_phase_c_is_publication_hold "${stage2_tests_status}" "${stage2_tests_summary}"; then
        stage2_tests_diagnostic_hold=1
        stage2_tests_status=95
      fi
    fi
    # The canonical publisher replays source/tool ownership and real test evidence.
    if [ "${stage2_tests_status}" -eq 0 ]; then
      sh "${repo_root}/scripts/bootstrap/lib/verify-stage2-compiler-tests.shs" --publish \
        "$(absolute_path "${output_dir}")" "${PLATFORM}" "${stage2_admitted_absolute}" \
        "${stage2_tests_sha}" "${repo_root}" "$(absolute_path "${stage2_tests_summary}")" \
        "$(absolute_path "${stage2_tests_log}")" || stage2_tests_status=95
    fi
    if [ "${stage2_tests_status}" -ne 0 ]; then
      {
        echo "schema=simple-bootstrap-stage2-compiler-tests-v1"
        if [ "${stage2_tests_diagnostic_hold}" -eq 1 ]; then
          echo "status=held"
          echo "reason=monitored-single-unit-diagnostic-not-admitted"
          echo "admission_hold_status=95"
        else
          echo "status=rejected"
          echo "reason=stage2-compiler-tests-failed"
        fi
        echo "candidate=${stage2_admitted_absolute}"
        echo "candidate_sha256=${stage2_tests_sha}"
        echo "strategy=${stage2_tests_strategy}"
        if [ "${stage2_tests_diagnostic_hold}" -eq 1 ]; then
          echo "verification_status=${stage2_tests_raw_status}"
        else
          echo "verification_status=${stage2_tests_status}"
        fi
        echo "verification_summary=${stage2_tests_summary}"
        echo "verification_log=${stage2_tests_log}"
      } >"${stage2_tests_rejection}"
      chmod 400 "${stage2_tests_rejection}"
      if [ "${stage2_tests_diagnostic_hold}" -eq 1 ]; then
        echo "diagnostic hold: Stage 2 matrix completed, but monitored single-unit execution is not formal admission (status=95, matrix_status=${stage2_tests_raw_status})" >&2
      else
        echo "error: Stage 2 compiler tests failed (status=${stage2_tests_status})" >&2
      fi
      echo "       summary:   ${stage2_tests_summary}" >&2
      echo "       log:       ${stage2_tests_log}" >&2
      echo "       rejection: ${stage2_tests_rejection}" >&2
      echo "       The Stage 2 admission receipt, parent receipts and runtime" >&2
      echo "       capsule were published before these tests ran and remain on" >&2
      echo "       disk; do NOT resume Stage 3 from this output until the" >&2
      if [ "${stage2_tests_diagnostic_hold}" -eq 1 ]; then
        echo "       diagnostic hold has been reviewed and normal admission restored." >&2
      else
        echo "       failure above is understood." >&2
      fi
      exit 1
    fi
    # This candidate's matrix passed: a deferral marker left by an earlier
    # deferred run (it names an older candidate) is superseded.
    rm -f "${stage2_tests_root}/deferred.env"
    echo "bootstrap-policy: stage2-compiler-tests=${stage2_tests_evidence}"
  fi

  if [ "${stop_after_stage2}" -eq 1 ]; then
    [ "${stage2_status}" -eq 0 ] && [ -x "${stage2_admitted_bin}" ] || {
      echo "error: --stop-after-stage2 requires a successful admitted Stage 2 compiler" >&2
      exit 1
    }
    echo "Stage 2 admitted; stopping before Stage 3 as requested."
    bootstrap_verdict "ADMITTED: stage=stage2 exit=0 signal=none reason=stop-after-stage2"
    exit 0
  fi

  [ -n "${managed_stage4_planner_receipt:-}" ] || {
    echo "error: managed completion requires --produce-managed-receipt from this exact Stage 2" >&2; exit 1;
  }
  sh "$repo_root/scripts/bootstrap/run-managed-from-admitted.shs" \
    "--output=$(absolute_path "$output_dir")" \
    "--producer-receipt=$stage2_admission_receipt_absolute" \
    "--planner-receipt=$managed_stage4_planner_receipt" "--threads=$build_threads" || exit 1
  exit 0

  # Stage 3: stage2 recompiles main.spl (self-host verification)
  # Note: Stage3 is optional — the stage2 binary may lack features needed for
  # pure in-process self-hosting. When Stage 3 fails, the wrapper stops before
  # Stage 4.
  mkdir -p "${output_dir}/stage3/${PLATFORM}"
  echo "Stage 3: stage2 → main.spl (self-host)"
  bootstrap_progress_mark stage3 "$(absolute_path "${log_dir}/stage3-native-build.log")"
  bootstrap_prepare_phase_cache "${stage3_provenance_dir}" stage3 "${stage3_provenance_cache}" "${stage2_admitted_absolute}" bootstrap-main

  stage3_ok=0
  rm -f "${stage3_bin}"
  phase2_cache_before_stage3="${stage3_provenance_dir}/phase2-cache-before-stage3.txt"
  phase2_cache_after_stage3="${stage3_provenance_dir}/phase2-cache-after-stage3.txt"
  phase2_manifest_sha_before_stage3=absent
  stage2_admitted_sha_before_stage3=absent
  if [ "${stage2_status}" -eq 0 ]; then
    stage2_admitted_sha_before_stage3=$(
      bootstrap_stage3_hash_file "${stage2_admitted_absolute}"
    ) || exit 1
    bootstrap_stage3_directory_snapshot \
      "${stage3_provenance_dir}/runtime-before-stage3.txt" \
      "${stage_runtime_absolute}" || exit 1
    bootstrap_stage3_require_equal "Rust runtime authority before Stage 3" \
      "${runtime_admitted_snapshot}" \
      "${stage3_provenance_dir}/runtime-before-stage3.txt" || exit 1
    bootstrap_stage3_directory_snapshot \
      "${phase2_cache_before_stage3}" "${stage2_cache_absolute}" || exit 1
    # Absent-by-design on a rust-seed producer (see the producer-scoped gate
    # above). The sentinel is compared verbatim after Stage 3, so a manifest
    # that APPEARS mid-Stage-3 is still caught as a mutation.
    if [ -f "${stage2_compatibility_manifest_absolute}" ]; then
      phase2_manifest_sha_before_stage3=$(bootstrap_stage3_hash_file \
        "${stage2_compatibility_manifest_absolute}") || exit 1
    else
      phase2_manifest_sha_before_stage3=absent
    fi
  fi
  # Stage 3 uses the exact SIMPLE_BOOTSTRAP_STAGE3 focused capsule. That route
  # accepts only main.spl, dynload mode, and the transcribed source roots,
  # and calls the pure-Simple CompilerDriver directly. Any unmarked explicit
  # entry still falls through to rt_native_build and is rejected below by the
  # seed-delegation evidence gate.
  bootstrap_stage3_archive_prior_evidence \
    "${stage3_memory_snapshot}" "${stage3_evidence_run_id}" || exit 1
  bootstrap_stage3_archive_prior_evidence \
    "${stage3_phase_profile}" "${stage3_evidence_run_id}" || exit 1
  set +e
  [ ! -e "${stage3_memory_snapshot}" ] && [ ! -L "${stage3_memory_snapshot}" ] || exit 1
  [ ! -e "${stage3_phase_profile}" ] && [ ! -L "${stage3_phase_profile}" ] || exit 1
  [ "${stage2_status}" -eq 0 ] && [ -x "${stage2_bin}" ] && \
  # Stage 3 (exact capsule) accepts up to ten --source roots (k1, cuda,
  # core_host_slim, compiler, app, lib). Keep in sync with stage3_build_args_sha256.
  bootstrap_stage3_run_transcribed \
    "$(absolute_path "${stage3_command_transcript}")" "${repo_root}" \
    "$(absolute_path "${log_dir}/stage3-native-build.log")" \
    "${stage3_home_absolute}" "${stage3_tmp_absolute}" "${stage_build_path}" \
    RUST_LOG="${stage_build_rust_log}" \
    LIBRARY_PATH="${bootstrap_link_library_path}" \
    SIMPLE_BOOTSTRAP_LINK_COMPAT_SHA256="${bootstrap_link_compat_sha256}" \
    SIMPLE_BOOTSTRAP="${stage3_bootstrap_flag}" ${stage3_whole_program_env} ${stage3_lib_units_env} ${stage3_per_file_env} \
    SIMPLE_BOOTSTRAP_STAGE3=1 \
    SIMPLE_ABI_POLICY="${simple_abi_policy}" \
    SIMPLE_ABI_ADMISSION_RECEIPT="${stage2_admission_receipt_absolute}" \
    SIMPLE_PLUGIN_MANIFEST_POLICY="${SIMPLE_PLUGIN_MANIFEST_POLICY}" \
    SIMPLE_KERNEL_K1_POLICY="${SIMPLE_KERNEL_K1_POLICY}" \
    SIMPLE_COVERAGE_CUTOVER_STATE="${SIMPLE_COVERAGE_CUTOVER_STATE}" \
    SIMPLE_K1_COMPOSITION_SHA256_BEFORE="${k1_composition_sha256_before}" \
    SIMPLE_NO_DEPRECATED_WARNINGS=1 \
    SIMPLE_STAGE3_STREAMING_SURFACES=0 \
    SIMPLE_NATIVE_STAGED_CODEGEN_BATCH="${bootstrap_stream_batch}" \
    SIMPLE_NATIVE_GO_TO_END="${bootstrap_go_to_end}" \
    SIMPLE_CACHE_SCOPE=stage3 \
    SIMPLE_KEEP_SOURCE_CONTENTS="${SIMPLE_KEEP_SOURCE_CONTENTS:-}" \
    SIMPLE_MIR_TAG_PROBE="${SIMPLE_MIR_TAG_PROBE:-}" ${stage3_mir_sharding_env} \
    SIMPLE_FRONTEND_CACHE="${stage3_frontend_cache}" \
    SIMPLE_FRONTEND_CACHE_DIR="${stage3_cache_absolute}/frontend" \
    SIMPLE_HIR_CACHE=1 \
    SIMPLE_HIR_CACHE_DIR="${stage3_cache_absolute}/hir" \
    SIMPLE_PHASE2_COMPATIBILITY_MANIFEST_READ="${stage2_compatibility_manifest_absolute}" \
    SIMPLE_PHASE3_COMPATIBILITY_CACHE_ROOT="${stage3_cache_absolute}" \
    MALLOC_ARENA_MAX=2 \
    MALLOC_TRIM_THRESHOLD_=0 \
    SIMPLE_NATIVE_ARENA_DECLS=1 \
    SIMPLE_NO_STUB_FALLBACK=1 \
    SIMPLE_PACKAGE_INDEX_COLD_INIT=1 \
    ${stage3_mc_env} \
    SIMPLE_BUILD_PROGRESS_EVENTS="${build_progress_events}" \
    SIMPLE_COMPILER_PHASE_PROFILE=1 \
    SIMPLE_COMPILER_PHASE_PROFILE_FILE="${stage3_phase_profile}" \
    SIMPLE_MEM_SNAPSHOT_FILE="${stage3_memory_snapshot}" \
    SIMPLE_EVIDENCE_RUN_ID="${stage3_evidence_run_id}" \
    LLVM_DISABLE_ABI_BREAKING_CHECKS_ENFORCING=1 \
    SIMPLE_NATIVE_BUILD_TARGET="${PLATFORM}" \
    SIMPLE_NATIVE_BUILD_THREADS="${selfhost_jobs}" \
    SIMPLE_NATIVE_BUILD_CACHE_DIR="${stage3_cache_absolute}" \
    SIMPLE_RUNTIME_PATH="${stage_runtime_absolute}" \
    SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap \
    ${bootstrap_windows_abi_env} \
    ${bootstrap_windows_cc_env:+"${bootstrap_windows_cc_env}"} \
    ${bootstrap_windows_include_env:+"${bootstrap_windows_include_env}"} \
    ${bootstrap_windows_lib_env:+"${bootstrap_windows_lib_env}"} \
    ${bootstrap_windows_libpath_env:+"${bootstrap_windows_libpath_env}"} \
    ${bootstrap_windows_os_env:+"${bootstrap_windows_os_env}"} \
    SIMPLE_BINARY="${stage2_admitted_absolute}" \
    ${stage3_diagnostic_env} ${compiler_ceiling_env:+"${compiler_ceiling_env}"} -- \
    sh "${script_dir}/stage-exe-launch.shs" "${stage2_admitted_absolute}" native-build \
    --target "${PLATFORM}" \
    --backend "${backend}" \
    --runtime-bundle core-c-bootstrap \
    ${k1_composition_source_args} --source "${cuda_source_root}" \
    ${bootstrap_slim_source_args---source src/compositions/core_host_slim} \
    --source src/compiler --source src/app --source src/lib \
    --entry-closure \
    --threads "${selfhost_jobs}" \
    ${stage2_timeout_args} \
    --cache-dir "${stage3_cache_absolute}" \
    --mode "${bootstrap_mode}" \
    $([ "${NATIVE_LOW_MEMORY}" = 0 ] || printf -- --low-memory) \
    --runtime-path "${stage_runtime_absolute}" \
    --entry src/app/cli/main.spl \
    -o "${stage3_bin}"
  stage3_status=$?
  # The command owner resolves the effective share immediately before it
  # transcribes and launches this worker. Keep that decision across later probes.
  BSTAGE3_FOCUSED_SHARD_BUDGET=${bootstrap_stage3_run_shard_budget:-}
  set -e
  if [ "${stage2_status}" -eq 0 ]; then
    bootstrap_stage3_directory_snapshot \
      "${phase2_cache_after_stage3}" "${stage2_cache_absolute}" || exit 1
    bootstrap_stage3_require_equal "Phase 2 cache immutability" \
      "${phase2_cache_before_stage3}" \
      "${phase2_cache_after_stage3}" || {
      echo "error: Stage 3 mutated the read-only Phase 2 cache" >&2
      exit 1
    }
    # Two-comparator fail-closed confirmation for the Phase 2 mutation snapshot
    # gate: the pinned comparator above classifies infrastructure failure, and
    # this canonical cmp -s independently anchors the byte-equality verdict so
    # the snapshot comparison cannot be re-bound to a weaker equality helper.
    if ! cmp -s "${phase2_cache_before_stage3}" "${phase2_cache_after_stage3}"; then
      echo "error: Stage 3 mutated the read-only Phase 2 cache" >&2
      exit 1
    fi
    if [ -f "${stage2_compatibility_manifest_absolute}" ]; then
      phase2_manifest_sha_after_stage3=$(bootstrap_stage3_hash_file \
        "${stage2_compatibility_manifest_absolute}") || exit 1
    else
      phase2_manifest_sha_after_stage3=absent
    fi
    [ "${phase2_manifest_sha_before_stage3}" = \
      "${phase2_manifest_sha_after_stage3}" ] || {
      echo "error: Stage 3 mutated the Phase 2 compatibility manifest" >&2
      exit 1
    }
  fi
  # Stage 3 self-host provenance gate (fail-closed).
  # `Build complete: N compiled, M cached, K failed` and `Linked: ... via
  # clang` are emitted ONLY by src/compiler_rust/native_all/src/lib.rs. The
  # pure-Simple in-process CompilerDriver path prints neither -- it is silent on
  # success and prints `error: in-process native-build: ...` on failure. So
  # either marker in the Stage 3 log proves the Rust seed, not the Stage 2
  # self-hosted compiler, produced the Stage 3 binary. Without this gate the
  # delegation is completely silent and Stage 3 reads as a successful
  # self-host while actually being a second seed build.
  stage3_provenance_log="${log_dir}/stage3-native-build.log"
  if [ -f "${stage3_provenance_log}" ] && \
    grep -qE '^(Build complete: [0-9]+ compiled|Linked: .* via clang)' \
      "${stage3_provenance_log}"; then
    echo "error: Stage 3 was built by the Rust seed (rt_native_build), not the" >&2
    echo "       Stage 2 self-hosted compiler -- the self-host verification is" >&2
    echo "       vacuous. The Stage 3 command must route through the exact" >&2
    echo "       SIMPLE_BOOTSTRAP_STAGE3 pure-Simple focused capsule." >&2
    echo "       See doc/08_tracking/bug/stage3_entry_flag_delegates_to_rust_seed_2026-08-04.md" >&2
    echo "       Evidence: ${stage3_provenance_log}" >&2
    exit 1
  fi
  if [ "${stage2_admitted_sha_before_stage3}" != absent ]; then
    [ "${stage2_admitted_sha_before_stage3}" = \
      "$(bootstrap_stage3_hash_file "${stage2_admitted_absolute}")" ] || {
      echo "error: admitted Stage 2 compiler changed during Stage 3" >&2
      exit 1
    }
    bootstrap_stage3_directory_snapshot \
      "${stage3_provenance_dir}/runtime-after-stage3.txt" \
      "${stage_runtime_absolute}" || exit 1
    bootstrap_stage3_require_equal "Rust runtime authority after Stage 3" \
      "${runtime_admitted_snapshot}" \
      "${stage3_provenance_dir}/runtime-after-stage3.txt" || {
      echo "error: frozen runtime authority changed during Stage 3" >&2
      exit 1
    }
  fi

  echo "  stage3-native-build log: ${log_dir}/stage3-native-build.log"
  bootstrap_cache_report_log "${log_dir}/stage3-native-build.log"
  # Every manifest-pinned K1 policy (canonical and alternate) produces the
  # composition receipt; check-kernel-phase7-deployment-prerequisite.shs
  # consumes it, so skipping it for the alternate would leave a provenance gap.
  case "${SIMPLE_KERNEL_K1_POLICY:-}" in
  "${canonical_k1_policy}"|"${alternate_k1_policy}")
    k1_composition_receipt="${log_dir}/stage2-stage3-k1-composition.env"
    sh scripts/bootstrap/write-k1-composition-receipt.shs \
      "${SIMPLE_KERNEL_K1_POLICY}" \
      "${bootstrap_mode}" \
      "${backend}" \
      "${log_dir}/stage2-native-build.log" \
      "${log_dir}/stage3-native-build.log" \
      "${stage2_command_transcript}" \
      "${stage3_command_transcript}" \
      "${k1_composition_receipt}" || exit 1
    echo "  K1 composition receipt: ${k1_composition_receipt}"
    ;;
  esac
  if [ "${stage3_status}" -eq 0 ] && [ -x "${output_dir}/stage3/${PLATFORM}/simple${exe_suffix}" ]; then
    if SIMPLE_RT_OBJ_CACHE_DIR="${stage3_cache_absolute}/rt-obj" \
      bootstrap_stage_sanity "${stage3_bin}" \
      "$(absolute_path "${stage3_sanity_evidence}")" \
      "${stage3_home_absolute}" "${stage3_tmp_absolute}" \
      "${stage_build_path}"; then
      stage3_ok=1
      echo "  Stage 3 succeeded and passed bootstrap compiler sanity"
      # Preserve the verified phase-3 compiler as an immutable lineage snapshot.
      if [ -x "${repo_root}/scripts/bootstrap/preserve-phase-binary.shs" ]; then
        sh "${repo_root}/scripts/bootstrap/preserve-phase-binary.shs" "${stage3_bin}" phase3 || \
          echo "  warning: phase3 snapshot preservation failed (non-fatal)" >&2
      fi
    else
      stage3_status=2
      rm -f "${stage3_bin}"
      echo "error: Stage 3 bootstrap compiler sanity failed" >&2
    fi
  fi
  if [ "${stage3_ok}" -ne 1 ]; then
    if [ "${strict_bootstrap}" -eq 1 ]; then
      echo "error: strict bootstrap stage3 failed; refusing seed fallback" >&2
      if [ "${stage3_status}" -ne 0 ]; then
        exit "${stage3_status}"
      fi
      exit 2
    fi
    if [ "${stage3_status}" -eq 0 ]; then
      echo "  warning: stage3 self-host produced no executable; Stage 4 unavailable"
    elif [ "${stage3_status}" -eq 255 ]; then
      # 255 is NOT a signal death. It is the conventional shell rendering of an
      # exit(-1), and the old `-gt 128` arm below claimed "KILLED by signal 127"
      # -- a signal that does not exist (POSIX tops out near 64). That phantom
      # sent one investigation chasing an OOM kill for four runs before the real
      # cause (a SIGSEGV, and separately a worker exit(-1)) was found. See
      # doc/08_tracking/bug/bootstrap_exit_255_misreported_as_signal_127_2026-09-02.md
      # CORRECTED 2026-09-03. An earlier revision of this arm asserted 255 was
      # "NOT a signal death". That is backwards. 255 here is the shell rendering
      # of the -1 returned by runtime_process.c's waitpid loop, and that -1 is
      # returned ONLY on the !WIFEXITED path -- i.e. the child WAS killed by a
      # signal, and WTERMSIG was being discarded. The runtime now reports
      # -(128+signo) so the number survives; a bare 255 means an older runtime
      # or a genuine wait failure.
      # RESOLVED 2026-09-05: on this host the 255 was the native-build wrapper's
      # own -1 and the worker had CRASHED -- `timeout: the monitored command
      # dumped core` in the stage3 log, and /var/log/apport.log recording
      # signal 11 against stage2-admitted/simple. So 255 here means only "the
      # wrapper could not report a real status"; it does NOT establish a kill,
      # and asserting one cost three investigations. Send the reader to the log
      # that actually carries the classification instead of guessing.
      # doc/08_tracking/bug/stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05.md
      echo "  warning: stage3 self-host ended with 255 = the native-build wrapper's own -1: the worker's real status was lost, NOT necessarily a kill; Stage 4 unavailable"
      echo "  next: grep -n 'dumped core\|Segmentation fault\|CRASHED\|\[TIMEOUT:' '${log_dir}/stage3-native-build.log' and check /var/log/apport.log for a signal against the stage2 binary"
    elif [ "${stage3_status}" -gt 128 ] && [ "${stage3_status}" -le 192 ]; then
      # A signal death is not a compile failure. earlyoom(1) is userspace, so an
      # out-of-memory kill leaves nothing in dmesg and used to surface here as a
      # bare "failed (exit 143)" -- which reads as a compiler defect. Name it.
      stage3_signal=$((stage3_status - 128))
      echo "  warning: stage3 self-host was KILLED by signal ${stage3_signal} ($(kill -l "${stage3_signal}" 2>/dev/null || echo unknown)), not a compile failure; Stage 4 unavailable"
      if [ "${stage3_signal}" -eq 15 ] || [ "${stage3_signal}" -eq 9 ]; then
        echo "  hint: check for an out-of-memory reaper (earlyoom/systemd-oomd: 'journalctl -t earlyoom'); host memory pressure, not the source, is the usual cause"
      fi
    else
      echo "  warning: stage3 self-host failed (exit ${stage3_status}); Stage 4 unavailable"
    fi
  else
    bootstrap_stage3_tool_authority_snapshot \
      "$(absolute_path "${tool_authority_after}")" "${PATH}" \
      "${repo_root}" || exit 1
    bootstrap_stage3_require_equal "Bootstrap tool authority Stage 2/3" \
      "${tool_authority_before}" "${tool_authority_after}" || {
      echo "error: bootstrap tool authority changed during Stage 2/3" >&2
      exit 1
    }
    bootstrap_stage3_git_state "${repo_root}" "${stage3_git_after}" || {
      echo "error: could not re-bind Stage 3 git HEAD/dirty state" >&2
      exit 1
    }
    bootstrap_stage3_source_snapshot "${stage3_source_after}" "${repo_root}" || {
      echo "error: could not snapshot Stage 3 source authority after build" >&2
      exit 1
    }
    BSTAGE3_ROOT="${repo_root}"
    BSTAGE3_MANIFEST="$(absolute_path "${stage3_provenance_manifest}")"
    BSTAGE3_MANIFEST_DISPLAY=$BSTAGE3_MANIFEST
    BSTAGE3_PLATFORM="${PLATFORM}"
    BSTAGE3_BACKEND="${backend}"
    BSTAGE3_MODE="${bootstrap_mode}"
    BSTAGE3_SEED="${stage2_seed_absolute}"
    BSTAGE3_SEED_STAMP="${stage2_seed_absolute}.inputs.sha256"
    BSTAGE3_NATIVE_ALL="${stage_runtime_absolute}/${archive_prefix}simple_native_all${archive_suffix}"
    BSTAGE3_BACKFILL="${stage_runtime_absolute}/${archive_prefix}simple_compiler_backfill${archive_suffix}"
    BSTAGE3_RUNTIME_ORIGIN_BEFORE="$(absolute_path "${runtime_origin_before}")"
    BSTAGE3_RUNTIME_ORIGIN_AFTER="$(absolute_path "${runtime_origin_after}")"
    BSTAGE3_RUNTIME_ADMITTED_SNAPSHOT="$(absolute_path "${runtime_admitted_snapshot}")"
    BSTAGE3_TOOL_AUTHORITY="$(absolute_path "${tool_authority_after}")"
    BSTAGE3_TOOL_AUTHORITY_BEFORE="$(absolute_path "${tool_authority_before}")"
    BSTAGE3_STAGE2="$(absolute_path "${stage2_bin}")"
    BSTAGE3_STAGE2_ADMITTED="${stage2_admitted_absolute}"
    BSTAGE3_STAGE2_ADMISSION="${stage2_admission_receipt_absolute}"
    BSTAGE3_STAGE3="$(absolute_path "${stage3_bin}")"
    BSTAGE3_SOURCE_BEFORE="$(absolute_path "${stage3_source_before}")"
    BSTAGE3_SOURCE_AFTER="$(absolute_path "${stage3_source_after}")"
    BSTAGE3_STAGE2_LOG="$(absolute_path "${log_dir}/stage2-native-build.log")"
    BSTAGE3_STAGE3_LOG="$(absolute_path "${log_dir}/stage3-native-build.log")"
    BSTAGE3_STAGE2_ARGS_SHA256="${stage2_build_args_sha256}"
    BSTAGE3_STAGE3_ARGS_SHA256="${stage3_build_args_sha256}"
    BSTAGE3_INVOCATION_CONTRACT=full-bootstrap-focused-v2
    BSTAGE3_FOCUSED_K1_POLICY=${SIMPLE_KERNEL_K1_POLICY}
    BSTAGE3_FOCUSED_K1_ROOT=${k1_composition_root}
    BSTAGE3_FOCUSED_K1_SHA256=${k1_composition_sha256_before}
    BSTAGE3_FOCUSED_CUDA_ROOT=${cuda_composition_root}
    BSTAGE3_FOCUSED_CUDA_MANIFEST_SHA256=${cuda_manifest_sha256}
    BSTAGE3_FOCUSED_CUDA_TEMPLATE_SHA256=${cuda_template_sha256}
    BSTAGE3_FOCUSED_K1_RECEIPT_SHA256=$(bootstrap_stage3_hash_file "${k1_composition_receipt}") || exit 1
    BSTAGE3_FOCUSED_LOW_MEMORY=${NATIVE_LOW_MEMORY}
    BSTAGE3_FOCUSED_STAGE2_VERBOSE=0
    [ -z "${native_verbose_arg}" ] || BSTAGE3_FOCUSED_STAGE2_VERBOSE=1
    BSTAGE3_FOCUSED_STAGE2_TIMEOUT=${SIMPLE_NATIVE_FILE_TIMEOUT:-}
    BSTAGE3_FOCUSED_MISSION_CRITICAL=${SIMPLE_STAGE3_MISSION_CRITICAL:-0}
    # Validated at the Stage 3 launch above (unset | 0 | 1); recorded only when set.
    BSTAGE3_FOCUSED_FRONTEND_CACHE=${bootstrap_caller_frontend_cache:-}
    BSTAGE3_FOCUSED_MIR_SHARDING=${SIMPLE_MIR_SHARDING:-}
    export BSTAGE3_FOCUSED_FRONTEND_CACHE BSTAGE3_FOCUSED_MIR_SHARDING
    export BSTAGE3_INVOCATION_CONTRACT BSTAGE3_FOCUSED_K1_POLICY \
      BSTAGE3_FOCUSED_K1_ROOT BSTAGE3_FOCUSED_K1_SHA256 BSTAGE3_FOCUSED_CUDA_ROOT \
      BSTAGE3_FOCUSED_CUDA_MANIFEST_SHA256 BSTAGE3_FOCUSED_CUDA_TEMPLATE_SHA256 \
      BSTAGE3_FOCUSED_K1_RECEIPT_SHA256 BSTAGE3_FOCUSED_LOW_MEMORY \
      BSTAGE3_FOCUSED_STAGE2_VERBOSE BSTAGE3_FOCUSED_STAGE2_TIMEOUT \
      BSTAGE3_FOCUSED_MISSION_CRITICAL
    BSTAGE3_STAGE2_THREADS="${jobs}"
    BSTAGE3_STAGE3_THREADS="${selfhost_jobs}"
    BSTAGE3_STAGE2_CACHE_DIR="${stage2_cache_absolute}"
    BSTAGE3_STAGE3_CACHE_DIR="${stage3_cache_absolute}"
    BSTAGE3_RUNTIME_PATH="${stage_runtime_absolute}"
    BSTAGE3_STAGE2_COMMAND_OUTPUT="${stage2_bin}"
    BSTAGE3_STAGE3_COMMAND_OUTPUT="${stage3_bin}"
    BSTAGE3_BOOTSTRAP_SCRIPT="${bootstrap_script_path}"
    BSTAGE3_HELPER="${bootstrap_provenance_helper}"
    BSTAGE3_HELPER_SHA256_BEFORE="${bootstrap_provenance_helper_sha256_before}"
    BSTAGE3_HELPER_BUNDLE_FINGERPRINT_BEFORE=\
"${bootstrap_provenance_bundle_fingerprint_before}"
    BSTAGE3_BOOTSTRAP_SCRIPT_SHA256_BEFORE="${bootstrap_script_sha256_before}"
    BSTAGE3_SEED_INPUTS_FINGERPRINT="${seed_inputs_fingerprint}"
    BSTAGE3_SEED_FEATURES="${llvm_features}"
    BSTAGE3_GIT_BEFORE="$(absolute_path "${stage3_git_before}")"
    BSTAGE3_GIT_AFTER="$(absolute_path "${stage3_git_after}")"
    BSTAGE3_STAGE2_TRANSCRIPT="$(absolute_path "${stage2_command_transcript}")"
    BSTAGE3_STAGE3_TRANSCRIPT="$(absolute_path "${stage3_command_transcript}")"
    BSTAGE3_STAGE2_SANITY="$(absolute_path "${stage2_sanity_evidence}")"
    BSTAGE3_STAGE2_SANITY_DISPLAY=$BSTAGE3_STAGE2_SANITY
    BSTAGE3_STAGE2_SANITY_COMPANION_PARENT=$(dirname -- "$BSTAGE3_STAGE2_SANITY")
    BSTAGE3_STAGE2_RECEIVER="$(absolute_path "${stage2_receiver_evidence}")"
    BSTAGE3_STAGE3_SANITY="$(absolute_path "${stage3_sanity_evidence}")"
    BSTAGE3_STAGE2_RECEIVER_LOG="$(dirname -- "$BSTAGE3_STAGE2_RECEIVER")/stage2-receiver.log"
    BSTAGE3_STAGE3_SANITY_COMPANION_PARENT="$(dirname -- "$BSTAGE3_STAGE3_SANITY")"
    BSTAGE3_JOBS_RECEIPT="$(dirname -- "$BSTAGE3_MANIFEST")/effective-build-jobs.env"
    [ -f "$BSTAGE3_JOBS_RECEIPT" ] || {
      {
        printf 'schema=simple-bootstrap-effective-build-jobs-v1\nstatus=ready\njobs=%s\n' "$selfhost_jobs"
        bootstrap_startup_jobs_receipt_fields
      } >"$BSTAGE3_JOBS_RECEIPT" || exit 1
      chmod 0400 "$BSTAGE3_JOBS_RECEIPT" || exit 1
    }
    BSTAGE3_SEED_DISPLAY=$BSTAGE3_SEED BSTAGE3_NATIVE_ALL_DISPLAY=$BSTAGE3_NATIVE_ALL
    BSTAGE3_BACKFILL_DISPLAY=$BSTAGE3_BACKFILL BSTAGE3_STAGE2_DISPLAY=$BSTAGE3_STAGE2
    BSTAGE3_STAGE2_ADMITTED_DISPLAY=$BSTAGE3_STAGE2_ADMITTED BSTAGE3_STAGE2_ADMISSION_DISPLAY=$BSTAGE3_STAGE2_ADMISSION
    BSTAGE3_STAGE2_LOG_DISPLAY=$BSTAGE3_STAGE2_LOG BSTAGE3_STAGE3_LOG_DISPLAY=$BSTAGE3_STAGE3_LOG
    BSTAGE3_STAGE2_TRANSCRIPT_DISPLAY=$BSTAGE3_STAGE2_TRANSCRIPT BSTAGE3_STAGE3_TRANSCRIPT_DISPLAY=$BSTAGE3_STAGE3_TRANSCRIPT
    BSTAGE3_STAGE2_SANITY_COMPANION_PARENT_DISPLAY=$BSTAGE3_STAGE2_SANITY_COMPANION_PARENT
    BSTAGE3_STAGE2_RECEIVER_DISPLAY=$BSTAGE3_STAGE2_RECEIVER BSTAGE3_STAGE2_RECEIVER_LOG_DISPLAY=$BSTAGE3_STAGE2_RECEIVER_LOG
    BSTAGE3_STAGE3_SANITY_DISPLAY=$BSTAGE3_STAGE3_SANITY BSTAGE3_STAGE3_SANITY_COMPANION_PARENT_DISPLAY=$BSTAGE3_STAGE3_SANITY_COMPANION_PARENT
    BSTAGE3_GIT_AFTER_DISPLAY=$BSTAGE3_GIT_AFTER BSTAGE3_RUNTIME_ORIGIN_AFTER_DISPLAY=$BSTAGE3_RUNTIME_ORIGIN_AFTER
    BSTAGE3_RUNTIME_ADMITTED_DISPLAY=$BSTAGE3_RUNTIME_ADMITTED_SNAPSHOT BSTAGE3_TOOL_AUTHORITY_DISPLAY=$BSTAGE3_TOOL_AUTHORITY
    BSTAGE3_SEED_STAMP_DISPLAY=$BSTAGE3_SEED_STAMP BSTAGE3_SOURCE_AFTER_DISPLAY=$BSTAGE3_SOURCE_AFTER
    BSTAGE3_STAGE3_DISPLAY=$BSTAGE3_STAGE3 BSTAGE3_BOOTSTRAP_SCRIPT_DISPLAY=$BSTAGE3_BOOTSTRAP_SCRIPT
    BSTAGE3_HELPER_DISPLAY=$BSTAGE3_HELPER BSTAGE3_STAGE2_CACHE_DIR_DISPLAY=$BSTAGE3_STAGE2_CACHE_DIR
    BSTAGE3_STAGE3_CACHE_DIR_DISPLAY=$BSTAGE3_STAGE3_CACHE_DIR BSTAGE3_RUNTIME_PATH_DISPLAY=$BSTAGE3_RUNTIME_PATH
    BSTAGE3_SOURCE_BEFORE_DISPLAY=$BSTAGE3_SOURCE_BEFORE BSTAGE3_TOOL_AUTHORITY_BEFORE_DISPLAY=$BSTAGE3_TOOL_AUTHORITY_BEFORE
    BSTAGE3_JOBS_RECEIPT_DISPLAY=$BSTAGE3_JOBS_RECEIPT
    BSTAGE3_LOCK="$(absolute_path "${bootstrap_lock}")"
    BSTAGE3_LOCK_DISPLAY=$BSTAGE3_LOCK
    BSTAGE3_RUST_LOG="${stage_build_rust_log}"
    export BSTAGE3_ROOT BSTAGE3_MANIFEST BSTAGE3_PLATFORM BSTAGE3_BACKEND \
      BSTAGE3_MODE BSTAGE3_SEED BSTAGE3_NATIVE_ALL BSTAGE3_BACKFILL BSTAGE3_LOCK_DISPLAY \
      BSTAGE3_RUNTIME_ORIGIN_BEFORE BSTAGE3_RUNTIME_ORIGIN_AFTER \
      BSTAGE3_RUNTIME_ADMITTED_SNAPSHOT \
      BSTAGE3_TOOL_AUTHORITY BSTAGE3_TOOL_AUTHORITY_BEFORE \
      BSTAGE3_SEED_STAMP BSTAGE3_HELPER BSTAGE3_HELPER_SHA256_BEFORE \
      BSTAGE3_HELPER_BUNDLE_FINGERPRINT_BEFORE \
      BSTAGE3_STAGE2 BSTAGE3_STAGE2_ADMITTED BSTAGE3_STAGE2_ADMISSION \
      BSTAGE3_STAGE3 \
      BSTAGE3_SOURCE_BEFORE \
      BSTAGE3_SOURCE_AFTER BSTAGE3_STAGE2_LOG BSTAGE3_STAGE3_LOG \
      BSTAGE3_STAGE2_ARGS_SHA256 BSTAGE3_STAGE3_ARGS_SHA256 \
      BSTAGE3_STAGE2_THREADS BSTAGE3_STAGE3_THREADS \
      BSTAGE3_STAGE2_CACHE_DIR BSTAGE3_STAGE3_CACHE_DIR \
      BSTAGE3_RUNTIME_PATH BSTAGE3_STAGE2_COMMAND_OUTPUT \
      BSTAGE3_STAGE3_COMMAND_OUTPUT \
      BSTAGE3_BOOTSTRAP_SCRIPT BSTAGE3_BOOTSTRAP_SCRIPT_SHA256_BEFORE \
      BSTAGE3_SEED_INPUTS_FINGERPRINT BSTAGE3_SEED_FEATURES \
      BSTAGE3_GIT_BEFORE BSTAGE3_GIT_AFTER \
      BSTAGE3_STAGE2_TRANSCRIPT BSTAGE3_STAGE3_TRANSCRIPT \
      BSTAGE3_STAGE2_SANITY BSTAGE3_STAGE2_SANITY_DISPLAY \
      BSTAGE3_STAGE2_SANITY_COMPANION_PARENT BSTAGE3_STAGE2_RECEIVER \
      BSTAGE3_STAGE3_SANITY BSTAGE3_LOCK \
      BSTAGE3_RUST_LOG
    # Verify the archive copy before publishing its map and discovery path.
    BSTAGE3_MANIFEST="$attempt_archive/provenance.baseline.env"
    bootstrap_stage3_write_manifest || {
      echo "error: refusing Stage 3 without canonical provenance" >&2
      exit 1
    }
    bootstrap_stage3_verify_manifest "$BSTAGE3_MANIFEST" "$BSTAGE3_MANIFEST_DISPLAY" "$repo_root" "$stage3_bin" "$stage3_bin" "${BSTAGE3_MANIFEST}.authority-map.env" || exit 1
    ln "${BSTAGE3_MANIFEST}.authority-map.env" "${BSTAGE3_MANIFEST_DISPLAY}.authority-map.env" || exit 1
    if ! ln "$BSTAGE3_MANIFEST" "$BSTAGE3_MANIFEST_DISPLAY"; then
      rm -f -- "${BSTAGE3_MANIFEST_DISPLAY}.authority-map.env"
      exit 1
    fi
    stage3_published_verified=1
    echo "  Stage 3 provenance: ${stage3_provenance_manifest}"
  fi

  if [ "${stop_after_stage3}" -eq 1 ]; then
    [ "${stage3_ok:-0}" -eq 1 ] && [ -x "${stage3_bin}" ] || {
      echo "error: --stop-after-stage3 requires a successful Stage 3 compiler" >&2
      exit 2
    }
    stage3_candidate="$(bootstrap_stage3_canonical_file "$(absolute_path "${stage3_bin}")")" || {
      echo "error: Stage 3 stop candidate path is not canonical" >&2
      exit 1
    }
    [ "${stage3_published_verified:-0}" = 1 ] || bootstrap_stage3_verify_manifest \
      "$(absolute_path "${stage3_provenance_manifest}")" \
      "$(absolute_path "${stage3_provenance_manifest}")" "${repo_root}" \
      "${stage3_candidate}" "${stage3_candidate}" \
      "$(absolute_path "${stage3_provenance_manifest}").authority-map.env" || {
      echo "error: --stop-after-stage3 refused unverified Stage 3 provenance" >&2
      exit 1
    }
    echo "Stage 3 stop complete: provenance-verified compiler ${stage3_candidate}"
    exit 0
  fi

  stage2_capability_ok=0
  stage2_capability_bin="${output_dir}/stage2-capability-${PLATFORM}${exe_suffix}"
  stage2_capability_cache="${output_dir}/stage2-capability-cache"
  rm -f "${stage2_capability_bin}"
  # bootstrap_stage2_capability_log_phantom_2026-08-17: a stale log from a
  # prior run must never be mistaken for current evidence when this probe is
  # skipped below (stage2 itself failed / stage2_bin not executable).
  rm -f "${log_dir}/stage2-capability.log"
  if [ "${stage2_status}" -eq 0 ] && [ -x "${stage2_bin}" ]; then
    set +e
    env SIMPLE_BOOTSTRAP=1 \
      SIMPLE_NO_DEPRECATED_WARNINGS=1 \
      "${stage2_bin}" native-build \
      --target "${PLATFORM}" \
      --backend "${backend}" \
      --source src/compiler --source src/app --source src/lib \
      --entry-closure \
      --threads 1 \
      --cache-dir "${stage2_capability_cache}" \
      --mode "${bootstrap_mode}" \
      --entry test/04_smoke/windows_native_hello.spl \
      --runtime-path "${stage_runtime_absolute}" \
      -o "${stage2_capability_bin}" \
      >"${log_dir}/stage2-capability.log" 2>&1
    stage2_capability_status=$?
    set -e
    if [ "${stage2_capability_status}" -eq 0 ] && [ -x "${stage2_capability_bin}" ]; then
      if stage2_capability_output="$(run_timeout 30 "${stage2_capability_bin}" 2>/dev/null)"; then
        if [ "${stage2_capability_output}" = "windows native hello" ]; then
          stage2_capability_ok=1
          echo "  Stage 2 native-build capability passed"
        fi
      fi
    fi
  fi
  if [ "${stage2_capability_ok}" -ne 1 ]; then
    if [ ! -e "${log_dir}/stage2-capability.log" ]; then
      echo "capability build not attempted: stage2 unusable (stage2_status=${stage2_status})" \
        >"${log_dir}/stage2-capability.log"
    fi
    echo "  warning: Stage 2 native-build capability failed; using seed for stage 4" >&2
    echo "  warning: see ${log_dir}/stage2-capability.log" >&2
  fi
# Locate stage outputs — check new layout first, fall back to flat
if [ -x "${output_dir}/stage2/${PLATFORM}/simple${exe_suffix}" ]; then
  stage2="${output_dir}/stage2/${PLATFORM}/simple${exe_suffix}"
  stage3="${output_dir}/stage3/${PLATFORM}/simple${exe_suffix}"
elif [ -x "${output_dir}/simple_stage2" ]; then
  stage2="${output_dir}/simple_stage2"
  stage3="${output_dir}/simple_stage3"
else
  stage2=""
  stage3=""
fi

if [ ! -x "${stage2}" ]; then
  echo "warning: stage2 binary was not produced; Stage 3/full CLI unavailable" >&2
  stage3_ok=0
fi

# Decide which compiler to use for stage 4
stage4_is_seed=0
if [ "${stage3_ok:-0}" -eq 1 ] && [ -x "${stage3}" ]; then
  hash2=$(hash_file "${stage2}")
  hash3=$(hash_file "${stage3}")
  echo "stage2 sha256: ${hash2}"
  echo "stage3 sha256: ${hash3}"
  if [ "${hash2}" != "${hash3}" ]; then
    echo "warning: stage2 and stage3 hashes differ (expected when runtime is embedded)"
    echo "  Using verified Stage 3 for stage 4"
  else
    echo "Bootstrap verification passed."
  fi
  stage_for_build="${stage3}"
else
  echo "Stage 3 unavailable — no provenance-verified compiler for Stage 4"
  stage_for_build=""
  stage4_is_seed=1
fi

# Fast iteration stops after the pure-Simple dynload stages. Relinking the
# complete CLI is explicit because it is the dominant cost and is unnecessary
# for ordinary compiler/app/lib edits that are consumed through dynload caches.
if [ "${full_cli}" -eq 0 ]; then
  echo "Pure-Simple dynload build complete; full CLI relink skipped."
  echo "  cache: ${native_cache_dir}"
  echo "  use --full-cli, --deploy, or --mode=one-binary to relink"
  if [ "${stage3_ok:-0}" -eq 0 ]; then
    exit 2
  fi
  exit 0
fi

if [ "${stage4_is_seed}" -eq 1 ]; then
  echo "error: full CLI build requires a verified pure-Simple stage2/stage3 compiler; refusing seed fallback" >&2
  exit 2
fi
# ===========================================================================
# Stage 4: Compile full CLI (main.spl) with verified bootstrap compiler
# ===========================================================================

echo "Stage 4: compiling full CLI (main.spl) with bootstrap compiler..."
# Windows shard-worker warm-cache workaround (W24/W27), Stage 4 half of the
# Stage 3 pass-through: honour the caller's SIMPLE_FRONTEND_CACHE (captured at
# entry, before Stage 2 cache setup exported =1). Validated unset | 0 | 1;
# unset keeps the pinned 1 byte-for-byte (cache context, argv, build log and
# provenance unchanged). Derived here, not from stage3_frontend_cache, because
# --resume-stage4 skips the Stage 3 block, and before prepare_native_cache so
# the Stage 4 cache context records the value actually launched.
stage4_frontend_cache=1 stage4_frontend_cache_caller=
case "${bootstrap_caller_frontend_cache:-}" in
  '') ;;
  0|1) stage4_frontend_cache=${bootstrap_caller_frontend_cache} stage4_frontend_cache_caller=${bootstrap_caller_frontend_cache} ;;
  *) echo "error: SIMPLE_FRONTEND_CACHE must be unset, 0 or 1" >&2; exit 1 ;;
esac
bootstrap_build_host_vector_provider || exit 1
bootstrap_progress_mark stage4-fingerprint ""
full_dir="${output_dir}/full/${PLATFORM}"
mkdir -p "${full_dir}"
stage4_source_revision_before="$(stage4_source_revision "${repo_root}")" || {
  echo "error: could not fingerprint Stage 4 source authority" >&2
  exit 1
}
bootstrap_cache_stage4_context || { echo 'error: could not bind current Stage 4 cache context' >&2; exit 1; }
prepare_native_cache stage4 "${stage_for_build}" full-cli
stage4_parent="$(bootstrap_stage3_canonical_file "$(absolute_path "${stage_for_build}")")" || {
  echo "error: Stage 4 parent compiler path is not canonical" >&2
  exit 1
}
full_bin="$(bootstrap_stage3_canonical_path "$(absolute_path "${full_dir}/simple${exe_suffix}")")" || {
  echo "error: Stage 4 output path is not canonical" >&2
  exit 1
}
rm -f "${full_bin}" "${full_bin}.provenance.env"
bootstrap_progress_mark stage4 "$(absolute_path "${log_dir}/stage4-native-build.log")"
run_logged stage4-native-build bootstrap_native_build_main \
  "${stage4_parent}" "${full_bin}"

if grep -Eq '\[stmt_get_tag\] OOB|\[flat-bridge\] missing (stmt|expr) tag' "${log_dir}/stage4-native-build.log"; then
  echo "error: Stage 4 emitted stale flat-AST index diagnostics" >&2
  exit 1
fi

if [ ! -x "${full_bin}" ]; then
  echo "error: failed to compile full CLI binary from main.spl" >&2
  exit 1
fi
bootstrap_stage_vector_provider_beside "${full_dir}" || exit 1

bootstrap_progress_mark stage4-smoke "$(absolute_path "${log_dir}/stage4-native-build.log")"
if [ -z "${resume_stage4_output}" ]; then
  install -m755 "${seed_bin}" "${full_dir}/simple_seed${exe_suffix}"
fi

stage4_smoke="$(run_timeout 30 "${full_bin}" -c 'print(1+1)' 2>/dev/null)"
if [ "${stage4_smoke}" != "2" ]; then
  echo "error: stage4 binary failed smoke test (-c 'print(1+1)' -> '${stage4_smoke}')" >&2
  exit 1
fi

# `-c` can succeed by delegating to the sibling Rust seed even when the newly
# linked full CLI cannot read or compile source files itself. MCP/LSP startup
# needs the latter, so reject such candidates before deployment.
if ! run_timeout 60 env SIMPLE_BINARY="$(absolute_path "${full_bin}")" \
    "${full_bin}" check src/app/cli/main.spl >/dev/null 2>&1; then
  echo "error: stage4 binary failed source-check smoke (MCP/LSP would not start)" >&2
  exit 1
fi

if ! simple_binary_is_valid "${full_bin}"; then
  echo "error: stage4 binary failed the current frontend candidate gate" >&2
  exit 1
fi

run_logged stage4-redeploy-gate run_timeout_kill 180 sh \
  scripts/check/cert/redeploy_gate/redeploy_gate.shs "${full_bin}"

run_logged stage4-essential-tools-smoke run_timeout_kill 180 env \
  SIMPLE_BINARY="$(absolute_path "${full_bin}")" \
  sh scripts/check/check-bootstrap-essential-tools-smoke.shs

full_debug_bin=""
if [ "${stage4_dual_mode}" -eq 1 ]; then
  echo "Stage 4a (dual-mode): compiling debug + XRay CLI binary..."
  full_debug_bin="$(bootstrap_stage3_canonical_path "$(absolute_path "${full_dir}/simple-debug${exe_suffix}")")" || {
    echo "error: Stage 4 debug output path is not canonical" >&2
    exit 1
  }
  rm -f "${full_debug_bin}"
  saved_stage4_native_cache_dir="${native_cache_dir}"
  prepare_native_cache stage4-debug "${stage_for_build}" full-cli-debug
  bootstrap_progress_mark stage4-debug "$(absolute_path "${log_dir}/stage4-debug-native-build.log")"
  run_logged stage4-debug-native-build bootstrap_native_build_main \
    "${stage4_parent}" "${full_debug_bin}" debug-xray
  native_cache_dir="${saved_stage4_native_cache_dir}"
  if grep -Eq '\[stmt_get_tag\] OOB|\[flat-bridge\] missing (stmt|expr) tag' "${log_dir}/stage4-debug-native-build.log"; then
    echo "error: Stage 4 debug+xray emitted stale flat-AST index diagnostics" >&2
    exit 1
  fi
  if [ ! -x "${full_debug_bin}" ]; then
    echo "error: failed to compile Stage 4 debug+xray CLI binary (simple-debug)" >&2
    exit 1
  fi
  stage4_debug_smoke="$(run_timeout 30 "${full_debug_bin}" -c 'print(1+1)' 2>/dev/null)"
  if [ "${stage4_debug_smoke}" != "2" ]; then
    echo "error: stage4 debug+xray binary failed smoke test (-c 'print(1+1)' -> '${stage4_debug_smoke}')" >&2
    exit 1
  fi
  if ! run_timeout 60 env SIMPLE_BINARY="$(absolute_path "${full_debug_bin}")" \
      "${full_debug_bin}" check src/app/cli/main.spl >/dev/null 2>&1; then
    echo "error: stage4 debug+xray binary failed source-check smoke" >&2
    exit 1
  fi
  case "${backend}:${PLATFORM}" in
    llvm:aarch64-*-linux-*|llvm:x86_64-*-linux-*|\
    llvm:aarch64-apple-darwin*|llvm:arm64-apple-darwin*|llvm:x86_64-apple-darwin*|\
    llvm:aarch64-apple-macosx*|llvm:arm64-apple-macosx*|llvm:x86_64-apple-macosx*|\
    native:aarch64-*-linux-*|native:x86_64-*-linux-*)
      stage4_xray_sym_ok=0
      if command -v nm >/dev/null 2>&1 && nm "${full_debug_bin}" 2>/dev/null | grep -Eq '(__xray_set_handler|simple_xray_llvm_patch_function|simple_xray_native_handler_v1|__simple_darwin_xray_edge_v1)'; then
        stage4_xray_sym_ok=1
      elif command -v llvm-nm >/dev/null 2>&1 && llvm-nm "${full_debug_bin}" 2>/dev/null | grep -Eq '(__xray_set_handler|simple_xray_llvm_patch_function|simple_xray_native_handler_v1|__simple_darwin_xray_edge_v1)'; then
        stage4_xray_sym_ok=1
      elif command -v strings >/dev/null 2>&1 && strings "${full_debug_bin}" 2>/dev/null | grep -Eq '(__xray_set_handler|simple_xray_llvm_patch_function|simple_xray_native_handler_v1|__simple_darwin_xray_edge_v1)'; then
        stage4_xray_sym_ok=1
      fi
      if [ "${stage4_xray_sym_ok}" -ne 1 ]; then
        echo "error: stage4 debug+xray binary is missing expected XRay runtime symbols: ${full_debug_bin}" >&2
        exit 1
      fi
      ;;
  esac
  echo "  Stage 4 debug+xray binary: ${full_debug_bin}"
else
  rm -f "${full_dir}/simple-debug${exe_suffix}"
  echo "Stage 4a (dual-mode): skipped (SIMPLE_STAGE4_DUAL_MODE=0)"
fi

stage4_provenance="${full_bin}.provenance.env"
STAGE4_DUAL_MODE="${stage4_dual_mode}" \
STAGE4_DEBUG_CANDIDATE_PATH="${full_debug_bin}" \
STAGE4_FRONTEND_CACHE="${stage4_frontend_cache_caller}" \
stage4_write_candidate_provenance \
  "${full_bin}" "${stage4_provenance}" "${repo_root}" \
  "${bootstrap_script_path}" "${stage4_parent}" \
  "$(absolute_path "${stage3_provenance_manifest}")" \
  "${stage4_source_revision_before}" "${bootstrap_script_sha256_before}" \
  "${stage4_provenance_helper_sha256_before}" \
  "$(absolute_path "${bootstrap_lock}")" \
  "$(absolute_path "${log_dir}/stage4-native-build.log")" \
  "$(absolute_path "${log_dir}/stage4-essential-tools-smoke.log")" \
  "${SIMPLE_STAGE4_PROVENANCE_MODE:-generic}" || {
    echo "error: refusing Stage 4 without canonical candidate provenance" >&2
    exit 1
  }
stage4_verify_candidate_provenance \
  "${stage4_provenance}" "${full_bin}" "${repo_root}" \
  "${SIMPLE_STAGE4_PROVENANCE_MODE:-generic}" || {
    echo "error: Stage 4 candidate provenance did not re-verify" >&2
    exit 1
  }
# Essential applications are required for every completed Stage 4 build.
# Produce their runtime authorities before invoking the stage4-bound suites;
# none of these rows may be skipped or deferred until after deployment.
mkdir -p "${repo_root}/build/bootstrap-essential-apps"
essential_apps_dir=$(mktemp -d "${repo_root}/build/bootstrap-essential-apps/run.XXXXXXXX") || exit 1
essential_apps_dir=$(absolute_path "${essential_apps_dir}")
run_logged stage4-essential-simple-core run_timeout_kill 1800 env \
  SIMPLE_BINARY="${full_bin}" BUILD_DIR="${essential_apps_dir}/simple-core-smoke" \
  SIMPLE_CORE_BUILD_DIR="${essential_apps_dir}/simple-core" \
  SIMPLE_CORE_BACKEND="${backend}" TARGET="${platform}" \
  SIMPLE_NATIVE_BUILD_THREADS="${jobs}" \
  sh scripts/check/check-simple-core-runtime-smoke.shs
run_logged stage4-essential-db-runtime run_timeout_kill 1800 \
  sh scripts/check/build-core-c-bootstrap-runtime-capsule.shs \
  --output "${essential_apps_dir}/db-runtime"
run_logged stage4-essential-web-runtime run_timeout_kill 3600 env \
  CARGO_BUILD_JOBS="${jobs}" \
  sh scripts/check/build-host-gpu-runtime-capsule.shs \
  --output "${essential_apps_dir}/web-runtime"
run_logged stage4-essential-apps run_timeout_kill 7200 env \
  SIMPLE_BINARY="${full_bin}" \
  SIMPLE_NATIVE_BUILD_THREADS="${jobs}" \
  SIMPLE_DB_RUNTIME_CAPSULE="${essential_apps_dir}/db-runtime" \
  SIMPLE_WEB_RUNTIME_PATH="${essential_apps_dir}/web-runtime/cargo-target/bootstrap" \
  SIMPLE_WEB_TLS_SUPPLEMENT_DIR="${essential_apps_dir}/web-runtime" \
  sh scripts/check/check-bootstrap-essential-apps.shs \
  "${full_bin}" "${stage4_provenance}" \
  "${essential_apps_dir}/simple-core/libsimple_runtime.a" \
  "${essential_apps_dir}/apps"

stage3_acceptance_sanity=$(bootstrap_stage3_manifest_value \
  stage3_sanity_evidence_path "${stage3_provenance_manifest}") || {
  echo "error: Stage 3 acceptance lacks its sanity receipt" >&2
  exit 1
}
bootstrap_stage3_verify_sanity_evidence_receipt \
  "${stage3_acceptance_sanity}" "${stage3_acceptance_sanity}" \
  "$(dirname -- "${stage3_acceptance_sanity}")" "${stage3}" "${repo_root}" || {
  echo "error: Stage 3 acceptance sanity receipt did not re-verify" >&2
  exit 1
}
stage3_current_acceptance_status=verified
stage3_acceptance_receipt="${full_bin}.stage3-acceptance.env"
[ ! -L "${stage3_acceptance_receipt}" ] || {
  echo "error: refusing symlinked Stage 3 acceptance receipt" >&2
  exit 1
}
stage3_acceptance_tmp="${stage3_acceptance_receipt}.tmp.$$"
{
  echo "schema=simple-bootstrap-stage3-current-acceptance-v1"
  echo "status=${stage3_current_acceptance_status}"
  echo "stage3_provenance_path=$(absolute_path "${stage3_provenance_manifest}")"
  echo "stage3_provenance_sha256=$(bootstrap_stage3_hash_file "${stage3_provenance_manifest}")"
  echo "stage3_sanity_path=${stage3_acceptance_sanity}"
  echo "stage3_sanity_sha256=$(bootstrap_stage3_hash_file "${stage3_acceptance_sanity}")"
  echo "stage4_candidate_path=${full_bin}"
  echo "stage4_candidate_sha256=$(bootstrap_stage3_hash_file "${full_bin}")"
  echo "stage4_provenance_path=${stage4_provenance}"
  echo "stage4_provenance_sha256=$(bootstrap_stage3_hash_file "${stage4_provenance}")"
  echo "completed_gate=stage4-essential-tools-smoke"
  echo "completed_gate=stage4-essential-apps"
  echo "essential_apps_log_path=$(absolute_path "${log_dir}/stage4-essential-apps.log")"
  echo "essential_apps_log_sha256=$(bootstrap_stage3_hash_file "${log_dir}/stage4-essential-apps.log")"
} >"${stage3_acceptance_tmp}" || exit 1
chmod 400 "${stage3_acceptance_tmp}" || exit 1
mv "${stage3_acceptance_tmp}" "${stage3_acceptance_receipt}" || exit 1
echo "  Stage 4 provenance: ${stage4_provenance}"
echo "  Stage 3 current acceptance: ${stage3_acceptance_receipt}"

echo "Stage 4b: compiling cached UI backend..."
bootstrap_progress_mark stage4b "$(absolute_path "${log_dir}/stage4b-ui-backend.log")"
ui_backend_bin="${full_dir}/simple_ui_backend${exe_suffix}"
prepare_native_cache stage4b-ui-backend "${full_bin}" ui-backend
run_logged stage4b-ui-backend env RUST_LOG="${RUST_LOG:-error}" \
  SIMPLE_NO_DEPRECATED_WARNINGS=1 \
  SIMPLE_BUILD_PROGRESS_EVENTS="${build_progress_events}" \
  LLVM_DISABLE_ABI_BREAKING_CHECKS_ENFORCING=1 \
  SIMPLE_STUB_MISSING_RT=1 \
  SIMPLE_BINARY="$(absolute_path "${full_bin}")" \
  "${full_bin}" native-build \
    --backend "${backend}" \
  --source "${cuda_source_root}" --source src/compiler --source src/app --source src/lib --source "${plugin_policy_source_root}" \
  --entry-closure --threads "${jobs}" --cache-dir "${native_cache_dir}" \
  --mode "${bootstrap_mode}" --entry src/app/ui/main.spl \
  --runtime-path "${stage_runtime_absolute}" \
  -o "${ui_backend_bin}"
[ -x "${ui_backend_bin}" ] || { echo "error: failed to compile cached UI backend" >&2; exit 1; }
echo "Full CLI binary: ${full_bin}"

# -- stage4c-dynsmf begin
# Stage 4c: crypto/compress default to dynload, so the full CLI emits their
# dynSMF bundles. SMF emit needs no linker; Windows inherits ${exe_suffix}
# through ${full_bin}. No trust-registry hash generator exists yet, so the
# artifact digests are printed as dynsmf_artifact_sha256=<id>:<sha> lines.
# OPT-IN (SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF=1): off by default so an ordinary
# full bootstrap is unchanged. An env var, not a flag, because the strategy
# supervisor rebuilds the Stage 4 continuation argv and drops unknown flags;
# the environment reaches that child unchanged. Opted in, it stays fail-closed.
if [ "${SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF:-0}" != 1 ]; then
  echo "Stage 4c: skipped (crypto/compress dynSMF bundles; set SIMPLE_BOOTSTRAP_STAGE4C_DYNSMF=1 to build them)"
else
  echo "Stage 4c: compiling crypto/compress dynSMF bundles..."
  bootstrap_progress_mark stage4c "$(absolute_path "${log_dir}/stage4c-dynsmf-crypto.log")"
  mkdir -p build/dynsmf
  for dynsmf_id in crypto compress; do
    dynsmf_entry="src/lib/common/${dynsmf_id}/dynsmf_entry.spl"
    dynsmf_out="build/dynsmf/${dynsmf_id}.smf"
    [ -f "${dynsmf_entry}" ] || { echo "error: Stage 4c dynSMF entry missing: ${dynsmf_entry}" >&2; exit 1; }
    rm -f "${dynsmf_out}"
    run_logged "stage4c-dynsmf-${dynsmf_id}" run_timeout 120 "${full_bin}" compile --format=smf \
      "${dynsmf_entry}" -o "${dynsmf_out}"
    [ -s "${dynsmf_out}" ] || { echo "error: Stage 4c failed to emit ${dynsmf_out}" >&2; exit 1; }
    dynsmf_sha=$(hash_file "${dynsmf_out}") || exit 1
    echo "dynsmf_artifact_sha256=${dynsmf_id}:${dynsmf_sha}"
  done
fi
# -- stage4c-dynsmf end

# ===========================================================================
# Stage 5: Compile MCP servers (optional, skip with --no-mcp)
# ===========================================================================

mcp_build_ok=1
if [ "${build_mcp}" -eq 1 ]; then
  echo "Stage 5: compiling MCP servers..."
  bootstrap_progress_mark stage5 "$(absolute_path "${log_dir}/stage51-mcp-native-build.log")"

  # Build both servers before failing so both logs are available. The shared
  # fresh-artifact smoke below is the single fail-closed Stage 5 gate.
  mcp_stage=0
  for mcp_entry in "simple_mcp_server:src/app/mcp/main.spl" \
                    "simple_lsp_mcp_server:src/app/simple_lsp_mcp/main.spl"; do
    mcp_stage=$((mcp_stage + 1))
    mcp_name="${mcp_entry%%:*}"
    mcp_spl="${mcp_entry#*:}"
    mcp_log="stage5${mcp_stage}-mcp-native-build"

    echo "  Stage 5${mcp_stage}: ${mcp_name}"
    prepare_native_cache "stage5${mcp_stage}" "${stage_for_build}" "${mcp_name}"
    rm -f "${full_dir}/${mcp_name}${exe_suffix}"
    set +e
    # SIMPLE_PACKAGE_INDEX_COLD_INIT=1 as in Stage 3: whole-closure lowering,
    # never a demand/package-index route, so trait-object calls (e.g.
    # virtual_source_consumer_v1.spl) devirtualize instead of failing closed.
    env RUST_LOG="${RUST_LOG:-error}" \
      SIMPLE_NO_DEPRECATED_WARNINGS=1 \
      LLVM_DISABLE_ABI_BREAKING_CHECKS_ENFORCING=1 \
      SIMPLE_NO_STUB_FALLBACK=1 \
      SIMPLE_PACKAGE_INDEX_COLD_INIT=1 \
      SIMPLE_BUILD_PROGRESS_EVENTS="${build_progress_events}" \
      SIMPLE_BINARY="$(absolute_path "${stage_for_build}")" \
      "${stage_for_build}" native-build \
      --backend "${backend}" \
      --source "${cuda_source_root}" --source src/compiler --source src/app --source src/lib --source "${plugin_policy_source_root}" \
      --entry-closure \
      --threads "${jobs}" \
      --cache-dir "${native_cache_dir}" \
      --mode "${bootstrap_mode}" \
      --entry "${mcp_spl}" \
      --runtime-path "${stage_runtime_absolute}" \
      -o "${full_dir}/${mcp_name}${exe_suffix}" \
      >"${log_dir}/${mcp_log}.log" 2>&1
    mcp_status=$?
    set -e
    echo "  ${mcp_log} log: ${log_dir}/${mcp_log}.log"
    bootstrap_cache_report_log "${log_dir}/${mcp_log}.log"
    if [ "${mcp_status}" -ne 0 ]; then
      mcp_build_ok=0
      echo "  WARNING: ${mcp_name} build failed (exit ${mcp_status})"
    elif [ ! -s "${full_dir}/${mcp_name}${exe_suffix}" ]; then
      mcp_build_ok=0
      echo "  WARNING: ${mcp_name} produced a zero-byte file"
    else
      printf '%s\n' "$(hash_file "${full_dir}/${mcp_name}${exe_suffix}")" \
        >"${full_dir}/${mcp_name}${exe_suffix}.sha256"
      echo "  ${mcp_name}: ${full_dir}/${mcp_name}${exe_suffix}"
    fi
  done

  if [ "${mcp_build_ok}" -ne 1 ]; then
    echo "error: Stage 5 MCP server build failed; refusing stale artifacts" >&2
    exit 1
  fi

  echo "Stage 5 smoke: fresh MCP initialize/list/call gate"
  if ! env \
    SIMPLE_BINARY="$(absolute_path "${full_bin}")" \
    MCP_SERVER="$(absolute_path "${full_dir}/simple_mcp_server${exe_suffix}")" \
    LSP_MCP_SERVER="$(absolute_path "${full_dir}/simple_lsp_mcp_server${exe_suffix}")" \
    MCP_NATIVE_BOOTSTRAP_FRESH=1 \
    sh scripts/check/check-mcp-native-smoke.shs; then
    echo "error: fresh Stage 5 MCP server smoke failed" >&2
    exit 1
  fi

  # Stage 5b: extend coverage to the spipe-mcp leg and, once the self-hosted
  # compiler above has proven itself (build + smoke passed), auto-deploy any
  # server that is missing or broken locally. Never deploys an unverified or
  # already-healthy server; see scripts/bootstrap/bootstrap-mcp-build-deploy.shs
  # for the decision matrix and --selftest.
  #
  # Deploy defaults ON here (auto-recover a missing/broken local server is
  # the whole point on a developer host, and the helper's own per-server
  # health decision already refuses to touch an already-healthy one) and is
  # turned OFF only for two reasons: an explicit --no-deploy-mcp, or a CI
  # environment (CI/GITHUB_ACTIONS - delegated to the helper's own built-in
  # detection below, so it is not duplicated here). This is deliberately NOT
  # tied to bootstrap_receipt_path: the sanctioned day-to-day bootstrap run
  # always carries a receipt (see :574), so gating on receipt presence would
  # have meant local auto-deploy could never fire at all. --force-deploy-mcp
  # overrides the CI auto-off when an operator explicitly wants it anyway.
  mcp_bd_want_deploy=1
  [ "${no_deploy_mcp}" -eq 0 ] || mcp_bd_want_deploy=0

  # bin/release/linux-x86_64 is a hardlink twin of the real per-triple
  # directory on Linux x86_64 (see .claude/rules/code-style.md); pass it so
  # the mcp/lsp legs stay in sync there too, exactly like the Deploy section
  # below does for the full CLI.
  mcp_bd_deploy_platform=$(simple_release_platform_dir "${PLATFORM}" 2>/dev/null) || mcp_bd_deploy_platform=""
  mcp_bd_mirror_root=""
  if [ "${mcp_bd_deploy_platform}" = "x86_64-unknown-linux-gnu" ]; then
    mcp_bd_mirror_root="${repo_root}/bin/release/linux-x86_64"
  fi

  # Build the argument list as POSITIONAL PARAMETERS, never a space-joined
  # string (a repo path containing a space would otherwise be split apart by
  # the unquoted expansion this used to do). `set --` inside a function only
  # rebinds that function's own $1.. - it does not disturb the outer script's
  # positional parameters.
  mcp_bd_invoke() {
    set -- \
      "--compiler=$(absolute_path "${full_bin}")" \
      "--test-runner=$(absolute_path "${full_dir}/simple_test_runner${exe_suffix}")" \
      "--skip-build" \
      "--mcp-candidate=$(absolute_path "${full_dir}/simple_mcp_server${exe_suffix}")" \
      "--lsp-candidate=$(absolute_path "${full_dir}/simple_lsp_mcp_server${exe_suffix}")" \
      "--backend=${backend}" \
      "--platform=${PLATFORM}" \
      "--cache-dir=$(absolute_path "${native_cache_dir}")"
    [ -z "${mcp_bd_mirror_root}" ] || set -- "$@" "--mirror-root=${mcp_bd_mirror_root}"
    [ "${mcp_bd_want_deploy}" -eq 1 ] || set -- "$@" "--no-deploy-mcp"
    [ "${force_deploy_mcp}" -eq 0 ] || set -- "$@" "--force-deploy-mcp"
    sh "${repo_root}/scripts/bootstrap/bootstrap-mcp-build-deploy.shs" "$@"
  }
  mcp_bd_status=0
  mcp_bd_invoke >"${log_dir}/stage5b-mcp-build-deploy.log" 2>&1 || mcp_bd_status=$?
  echo "  Stage 5b MCP build/deploy: $(tail -n1 "${log_dir}/stage5b-mcp-build-deploy.log")"
  if [ "${mcp_bd_status}" -ne 0 ]; then
    echo "  WARNING: Stage 5b MCP build/deploy reported failures - see ${log_dir}/stage5b-mcp-build-deploy.log" >&2
    if [ "${force_deploy_mcp}" -eq 1 ]; then
      echo "error: --force-deploy-mcp was given and Stage 5b MCP build/deploy failed - failing the bootstrap" >&2
      exit 1
    fi
  fi
else
  echo "Skipping MCP server builds (--no-mcp)"
fi

# ===========================================================================
# Deploy
# ===========================================================================

bootstrap_verify_phase7_deploy_authority() {
  phase7_receipt_input=$1
  phase7_candidate_sha=$2
  [ -f "${phase7_receipt_input}" ] && [ ! -L "${phase7_receipt_input}" ] || return 1
  phase7_receipt_canonical=$(bootstrap_stage3_canonical_file "${phase7_receipt_input}") || return 1
  [ "${phase7_receipt_canonical}" = "${phase7_receipt_input}" ] || return 1
  for phase7_pair in \
    schema:simple-kernel-phase7-qualification-v2 \
    status:PASS \
    platform:"${PLATFORM}" \
    policy:"${selected_k1_policy}" \
    coverage_cutover:"${selected_coverage_policy}" \
    simple_abi_policy:"${selected_abi_policy}" \
    plugin_manifest_policy:"${selected_manifest_policy}" \
    coverage_implementation:"${selected_coverage_implementation}" \
    policy_authority_path:doc/04_architecture/compiler/plugin_arch/kernel_closure.sdn \
    policy_authority_sha256:"$(hash_file "${kernel_policy_manifest}")" \
    mode:"${bootstrap_mode}" \
    spipe_results:pass child_apk_consumption:pass \
    legacy_policy_rejected:pass source_rewrite_gate:pass \
    policy_root_runtime:pass bootstrap_runtime:pass produced_binary_gate:pass \
    composition_receipt_gate:pass mode_gate:pass startup_budget:pass \
    performance_threshold_mode:"${selected_performance_mode}" \
    performance_baseline_scope:"${selected_performance_baseline_scope}" \
    performance_steady_rss_percent:"${selected_performance_steady_percent}" \
    performance_growth_percent:"${selected_performance_growth_percent}" \
    performance_warm_request_count:"${selected_performance_warm_requests}" \
    performance_status:pass; do
    phase7_key=${phase7_pair%%:*}
    phase7_expected=${phase7_pair#*:}
    [ "$(bootstrap_stage3_manifest_value "${phase7_key}" "${phase7_receipt_canonical}")" = "${phase7_expected}" ] || return 1
  done
  phase7_candidate_manifest=$(bootstrap_stage3_manifest_value candidate_manifest_path "${phase7_receipt_canonical}") || return 1
  phase7_baseline_receipt=$(bootstrap_stage3_manifest_value performance_baseline_receipt_path "${phase7_receipt_canonical}") || return 1
  phase7_measurement_receipt=$(bootstrap_stage3_manifest_value performance_measurement_receipt_path "${phase7_receipt_canonical}") || return 1
  for phase7_bound in \
    "${phase7_candidate_manifest}:candidate_manifest_sha256" \
    "${phase7_baseline_receipt}:performance_baseline_receipt_sha256" \
    "${phase7_measurement_receipt}:performance_measurement_receipt_sha256"; do
    phase7_bound_path=${phase7_bound%:*}
    phase7_bound_key=${phase7_bound##*:}
    [ -f "${phase7_bound_path}" ] && [ ! -L "${phase7_bound_path}" ] &&
      [ "$(bootstrap_stage3_canonical_file "${phase7_bound_path}")" = "${phase7_bound_path}" ] &&
      [ "$(hash_file "${phase7_bound_path}")" = \
        "$(bootstrap_stage3_manifest_value "${phase7_bound_key}" "${phase7_receipt_canonical}")" ] || return 1
  done
  awk -F= -v backend="${backend}" -v sha="${phase7_candidate_sha}" '
    $1 == "backend" { selected = substr($0, index($0, "=") + 1) == backend; next }
    selected && $1 == "candidate_sha256" &&
        substr($0, index($0, "=") + 1) == sha { matches++ }
    END { exit matches != 1 }
  ' "${phase7_candidate_manifest}" || return 1
  [ "$(bootstrap_stage3_manifest_value architecture "${phase7_baseline_receipt}")" = "${PLATFORM}" ] &&
    [ "$(bootstrap_stage3_manifest_value architecture "${phase7_measurement_receipt}")" = "${PLATFORM}" ] &&
    [ "$(bootstrap_stage3_manifest_value threshold_mode "${phase7_measurement_receipt}")" = "${selected_performance_mode}" ] &&
    [ "$(bootstrap_stage3_manifest_value steady_rss_limit_percent "${phase7_measurement_receipt}")" = "${selected_performance_steady_percent}" ] &&
    [ "$(bootstrap_stage3_manifest_value growth_limit_percent "${phase7_measurement_receipt}")" = "${selected_performance_growth_percent}" ] &&
    [ "$(bootstrap_stage3_manifest_value request_count "${phase7_measurement_receipt}")" = "${selected_performance_warm_requests}" ] || return 1
  phase7_receipt_sha256=$(hash_file "${phase7_receipt_canonical}") || return 1
  phase7_candidate_manifest_sha256=$(hash_file "${phase7_candidate_manifest}") || return 1
  phase7_baseline_receipt_sha256=$(hash_file "${phase7_baseline_receipt}") || return 1
  phase7_measurement_receipt_sha256=$(hash_file "${phase7_measurement_receipt}") || return 1
}

resume_stage4_verify_immutable || exit 1
if [ "${deploy}" -eq 1 ]; then
  bootstrap_progress_mark deploy ""
  deploy_platform=$(simple_release_platform_dir "${PLATFORM}") || {
    echo "ERROR: deploy refused - unsupported release platform: ${PLATFORM}" >&2
    exit 1
  }
  deploy_release_root="${repo_root}/bin/release"
  deploy_dir="${deploy_release_root}/${deploy_platform}"
  if [ -L "${repo_root}/bin" ] || [ -L "${repo_root}/bin/release" ]; then
    echo "ERROR: deploy refused - symlinked deployment parent" >&2
    exit 1
  fi
  mkdir -p "${deploy_release_root}"
  if [ "$(CDPATH= cd -- "${deploy_release_root}" && pwd -P)" != "${deploy_release_root}" ]; then
    echo "ERROR: deploy refused - non-canonical deployment root: ${deploy_release_root}" >&2
    exit 1
  fi
  deploy_lock_root="${deploy_release_root}/.bootstrap-deploy-locks"
  if ! portable_lock_acquire "${deploy_lock_root}" "${deploy_platform}" \
    "${SIMPLE_BOOTSTRAP_LOCK_WAIT_SECONDS:-30}"; then
    echo "ERROR: deploy refused - deployment is locked: ${deploy_dir}" >&2
    exit 1
  fi
  deploy_lock_handle=${PORTABLE_LOCK_HANDLE}

  # The lock is the deployment admission boundary. Reverify the exact Stage 4
  # provenance and its recorded digest here, immediately before any candidate
  # byte is used or staged; earlier verification cannot authorize this swap.
  stage4_verify_candidate_provenance \
    "${stage4_provenance}" "${full_bin}" "${repo_root}" || {
    echo "ERROR: deploy refused - Stage 4 provenance changed before locked use" >&2
    exit 1
  }
  locked_stage4_output_sha=$(bootstrap_stage3_manifest_value output_sha256 "${stage4_provenance}") || exit 1
  full_hash=$(hash_file "${full_bin}")
  locked_stage4_provenance_sha=$(hash_file "${stage4_provenance}")
  locked_stage3_acceptance_sha=$(hash_file "${stage3_acceptance_receipt}")
  locked_policy_authority_sha=$(hash_file "${kernel_policy_manifest}")
  [ "${locked_stage4_output_sha}" = "${full_hash}" ] || {
    echo "ERROR: deploy refused - locked Stage 4 digest differs from provenance" >&2
    exit 1
  }
  phase7_row="${selected_k1_policy}__${selected_coverage_policy}__${bootstrap_mode}__${selected_abi_policy}__${selected_manifest_policy}"
  phase7_receipt=${SIMPLE_BOOTSTRAP_PHASE7_RECEIPT:-"${repo_root}/build/check/kernel-phase7/${phase7_row}.env"}
  bootstrap_verify_phase7_deploy_authority "${phase7_receipt}" "${full_hash}" || {
    echo "ERROR: deploy refused - canonical native Phase 7 policy/performance authority is absent or stale" >&2
    exit 1
  }
  deploy_transaction_id="${full_hash}.$$"
  BOOTSTRAP_DEPLOY_TX_AUTHORITY_VERIFIER="${repo_root}/scripts/bootstrap/verify-bootstrap-deploy-generation-authority.shs"
  export BOOTSTRAP_DEPLOY_TX_AUTHORITY_VERIFIER
  bootstrap_deploy_tx_begin "${deploy_release_root}" "${deploy_platform}" \
    "${deploy_transaction_id}" || {
    echo "ERROR: deploy refused - generation transaction recovery/admission failed" >&2
    exit 1
  }

  # Deploy gate: never swap bin/simple to the self-hosted stage4 binary unless
  # a working seed driver exists at the delegate path. Without it the stage4
  # self-exec guard blocks `bin/simple test` host-wide (see
  # doc/08_tracking/bug/stage4_deploy_no_seed_test_runner_blocked_2026-06-11.md).
  seed_probe() {
    [ -x "$1" ] || return 1
    out="$(run_timeout 30 "$1" -c 'print(1+1)' 2>/dev/null)" || return 1
    [ "${out}" = "2" ]
  }
  if [ -z "${resume_stage4_output}" ]; then
    seed_delegate="${deploy_dir}/simple_seed${exe_suffix}"
    seed_src="${full_dir}/simple_seed${exe_suffix}"
    if ! seed_probe "${seed_src}"; then
      echo "ERROR: deploy refused — current seed driver failed smoke test: ${seed_src}." >&2
      exit 1
    fi
  fi

  # Identity gate: bin/simple MUST be the pure-Simple self-hosted compiler and
  # never the Rust seed/driver (default tooling rule, .claude/rules/bootstrap.md).
  # Behavioural probes cannot tell them apart: the seed passes -c 'print(1+1)',
  # passes `test` 2-pass/1-fail, emits a .smf, and produces a running LLVM ELF.
  # Size and banner have BOTH failed as identity signals — a 154,185,152-byte
  # binary was the Rust driver while a 22,300,688-byte one was self-hosted.
  # The discriminator is a diagnostic string that only the pure-Simple compiler
  # sources carry into the emitted binary; it is absent from every Rust-driver
  # build (see src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl
  # and doc/08_tracking/bug/
  # bin_simple_bootstrap_main_stage_deployed_no_subcommands_2026-08-01.md).
  selfhost_identity_marker='enum construction: unregistered enum'
  selfhost_identity_ok() {
    [ -f "$1" ] || return 1
    if command -v strings >/dev/null 2>&1; then
      strings -a "$1" 2>/dev/null | grep -q "${selfhost_identity_marker}"
    else
      grep -a -q "${selfhost_identity_marker}" "$1" 2>/dev/null
    fi
  }
  if ! selfhost_identity_ok "${full_bin}"; then
    echo "ERROR: deploy refused — Stage 4 output is not the pure-Simple self-hosted compiler." >&2
    echo "  candidate: ${full_bin}" >&2
    echo "  identity probe found no self-hosted compiler marker (absent = Rust driver)." >&2
    echo "  Refusing to install a Rust seed/driver as ${deploy_dir}/simple${exe_suffix}." >&2
    exit 1
  fi
  echo "Identity gate: Stage 4 output verified pure-Simple self-hosted"

  deployed_bin="${deploy_dir}/simple${exe_suffix}"
  deploy_receipt="${deploy_dir}/bootstrap-deploy-receipt.env"
  if [ "${os}" = windows ]; then
    bootstrap_deploy_tx_stable_prepare "${full_hash}" || {
      echo "ERROR: deploy refused - durable Windows launcher backup failed" >&2
      exit 1
    }
  fi
  [ ! -L "${deploy_receipt}" ] || {
    echo "ERROR: deploy refused - symlinked deployment receipt" >&2
    exit 1
  }
  if [ -e "${deployed_bin}" ]; then
    if [ ! -f "${deployed_bin}" ] || [ -L "${deployed_bin}" ] || \
       ! selfhost_identity_ok "${deployed_bin}" || \
       [ "$(run_timeout 30 "${deployed_bin}" -c 'print(1+1)' 2>/dev/null)" != "2" ]; then
      echo "ERROR: deploy refused - current compiler is not a safe known-good backup." >&2
      exit 1
    fi
  fi

  bootstrap_deploy_tx_add simple "${full_bin}" "${deployed_bin}" 755 "${full_hash}" || {
    echo "ERROR: deploy refused - compiler transaction admission failed" >&2
    exit 1
  }
  full_debug_candidate="${full_dir}/simple-debug${exe_suffix}"
  if [ "${stage4_dual_mode}" -eq 1 ]; then
    [ -x "${full_debug_candidate}" ] && selfhost_identity_ok "${full_debug_candidate}" || {
      echo "ERROR: deploy refused - Stage 4 debug+xray candidate missing or failed pure-Simple identity gate: ${full_debug_candidate}" >&2
      bootstrap_deploy_tx_abort || true
      exit 1
    }
  fi
  if [ -x "${full_debug_candidate}" ]; then
    bootstrap_deploy_tx_add "simple-debug${exe_suffix}" "${full_debug_candidate}" \
      "${deploy_dir}/simple-debug${exe_suffix}" 755 "$(hash_file "${full_debug_candidate}")" || {
      echo "ERROR: deploy refused - debug+xray compiler transaction admission failed" >&2
      bootstrap_deploy_tx_abort || true
      exit 1
    }
  fi
  if [ -z "${resume_stage4_output}" ]; then
    bootstrap_deploy_tx_add simple_seed "${seed_src}" "${seed_delegate}" 755 \
      "$(hash_file "${seed_src}")" || {
      echo "ERROR: deploy refused - seed transaction admission failed" >&2
      exit 1
    }
  fi
  bootstrap_deploy_tx_add simple_ui_backend "${ui_backend_bin}" \
    "${deploy_dir}/simple_ui_backend${exe_suffix}" 755 \
    "$(hash_file "${ui_backend_bin}")" || {
    echo "ERROR: deploy refused - UI backend transaction admission failed" >&2
    exit 1
  }

  # Levelled vector provider beside the compiler: its runtime baked this pin
  # (bootstrap_stage_vector_provider_beside verified the embedding).
  if [ -n "${bootstrap_vector_provider_pin}" ]; then
    bootstrap_deploy_tx_add "${bootstrap_vector_provider_name}" \
      "${full_dir}/${bootstrap_vector_provider_name}" \
      "${deploy_dir}/${bootstrap_vector_provider_name}" 755 \
      "${bootstrap_vector_provider_pin}" || {
      echo "ERROR: deploy refused - vector provider transaction admission failed" >&2
      exit 1
    }
  elif [ "${SIMPLE_BOOTSTRAP_ALLOW_SCALAR_TEXT:-0}" != 1 ]; then
    echo "ERROR: deploy refused - no levelled vector provider: the deployed compiler would run scalar text kernels (set SIMPLE_BOOTSTRAP_ALLOW_SCALAR_TEXT=1 to accept)" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  fi

  # Canonical deployment is always a complete tooling generation. Resume and
  # --no-mcp lanes may build partial artifacts, but cannot publish them.
  [ -z "${resume_stage4_output}" ] || {
    echo "ERROR: deploy refused - resumed Stage 4 is a partial generation" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  }
  [ "${build_mcp}" -eq 1 ] && [ "${mcp_build_ok}" -eq 1 ] || {
    echo "ERROR: deploy refused - MCP/LSP companions are required for canonical publication" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  }

  if [ "${build_mcp}" -eq 1 ] && [ "${mcp_build_ok}" -eq 1 ]; then
    for mcp_bin_name in simple_mcp_server simple_lsp_mcp_server; do
      mcp_candidate="${full_dir}/${mcp_bin_name}${exe_suffix}"
      mcp_digest_candidate="${mcp_candidate}.sha256"
      [ -x "${mcp_candidate}" ] && [ -s "${mcp_candidate}" ] &&
        [ -f "${mcp_digest_candidate}" ] && [ ! -L "${mcp_digest_candidate}" ] || {
        echo "ERROR: deploy refused - incomplete ${mcp_bin_name} candidate" >&2
        exit 1
      }
      [ "$(wc -l <"${mcp_digest_candidate}" | tr -d ' ')" = 1 ] || {
        echo "ERROR: deploy refused - malformed ${mcp_bin_name} digest" >&2
        exit 1
      }
      mcp_expected=$(awk 'NF == 1 && $1 ~ /^[0-9a-f]{64}$/ { print $1 }' "${mcp_digest_candidate}")
      [ -n "${mcp_expected}" ] && [ "$(hash_file "${mcp_candidate}")" = "${mcp_expected}" ] || {
        echo "ERROR: deploy refused - ${mcp_bin_name} digest mismatch" >&2
        exit 1
      }
      bootstrap_deploy_tx_add "${mcp_bin_name}" "${mcp_candidate}" \
        "${deploy_dir}/${mcp_bin_name}${exe_suffix}" 755 "${mcp_expected}" || {
        echo "ERROR: deploy refused - ${mcp_bin_name} transaction admission failed" >&2
        exit 1
      }
      bootstrap_deploy_tx_add "${mcp_bin_name}.sha256" "${mcp_digest_candidate}" \
        "${deploy_dir}/${mcp_bin_name}${exe_suffix}.sha256" 644 \
        "$(hash_file "${mcp_digest_candidate}")" || {
        echo "ERROR: deploy refused - ${mcp_bin_name} digest transaction admission failed" >&2
        exit 1
      }
    done
  fi

  bootstrap_add_deploy_authority() {
    authority_name=$1
    authority_source=$2
    authority_sha=$3
    bootstrap_deploy_tx_add "${authority_name}" "${authority_source}" \
      "${deploy_dir}/${authority_name}" 644 "${authority_sha}" || {
      echo "ERROR: deploy refused - ${authority_name} authority admission failed" >&2
      return 1
    }
  }
  bootstrap_add_deploy_authority authority.stage4-provenance.env \
    "${stage4_provenance}" "${locked_stage4_provenance_sha}" || exit 1
  bootstrap_add_deploy_authority authority.stage3-acceptance.env \
    "${stage3_acceptance_receipt}" "${locked_stage3_acceptance_sha}" || exit 1
  bootstrap_add_deploy_authority authority.kernel-policy.sdn \
    "${kernel_policy_manifest}" "${locked_policy_authority_sha}" || exit 1
  bootstrap_add_deploy_authority authority.phase7.env \
    "${phase7_receipt_canonical}" "${phase7_receipt_sha256}" || exit 1
  bootstrap_add_deploy_authority authority.phase7-candidates.env \
    "${phase7_candidate_manifest}" "${phase7_candidate_manifest_sha256}" || exit 1
  bootstrap_add_deploy_authority authority.performance-baseline.env \
    "${phase7_baseline_receipt}" "${phase7_baseline_receipt_sha256}" || exit 1
  bootstrap_add_deploy_authority authority.performance-measurement.env \
    "${phase7_measurement_receipt}" "${phase7_measurement_receipt_sha256}" || exit 1

  launcher_programs="simple simple_seed simple_ui_backend simple_mcp_server simple_lsp_mcp_server"
  if [ -x "${full_dir}/simple-debug${exe_suffix}" ]; then
    launcher_programs="simple simple-debug simple_seed simple_ui_backend simple_mcp_server simple_lsp_mcp_server"
  fi
  for launcher_program in ${launcher_programs}; do
    launcher_candidate="${full_dir}/launcher.${launcher_program}${exe_suffix}"
    simple_release_write_generation_launcher "${launcher_candidate}" "${launcher_program}${exe_suffix}" v1 || exit 1
    bootstrap_deploy_tx_add "launcher.${launcher_program}${exe_suffix}" \
      "${launcher_candidate}" "${deploy_dir}/launcher.${launcher_program}${exe_suffix}" 755 \
      "$(hash_file "${launcher_candidate}")" || exit 1
  done

  staged_bin="${bootstrap_deploy_tx_dir}/simple${exe_suffix}"
  [ "$(hash_file "${staged_bin}")" = "${full_hash}" ] || {
    echo "ERROR: deploy refused - staged generation compiler digest drifted" >&2
    exit 1
  }

  # Post-swap smoke must prove the deployed inode owns source checking and the
  # real test runner.  A `-c`-only probe is vacuous because a seed/delegate can
  # satisfy it while `test` and `check` are absent.
  if smoke_out="$(run_timeout 30 "${staged_bin}" -c 'print(1+1)' 2>/dev/null)"; then
    :
  else
    smoke_out=""
  fi
  deploy_check_ok=0
  if run_timeout 60 env SIMPLE_BINARY="$(absolute_path "${staged_bin}")" \
      "${staged_bin}" check src/app/cli/main.spl >/dev/null 2>&1; then
    deploy_check_ok=1
  fi
  deploy_test_log="${bootstrap_deploy_tx_dir}/deploy-test.log"
  deploy_test_ok=0
  if run_timeout 90 env SIMPLE_BINARY="$(absolute_path "${staged_bin}")" \
      "${staged_bin}" test test/fixtures/pure_simple_tooling/sibling_describe_green_spec.spl \
      --mode=interpreter --no-session-daemon --sequential --no-db --no-cache \
      --assert-ran --fail-fast >"${deploy_test_log}" 2>&1 &&
     grep -Fq 'Results: 2 total, 2 passed, 0 failed' "${deploy_test_log}"; then
    deploy_test_ok=1
  fi
  rm -f "${deploy_test_log}"
  if [ "${smoke_out}" != "2" ] || [ "${deploy_check_ok}" -ne 1 ] || \
     [ "${deploy_test_ok}" -ne 1 ]; then
    echo "ERROR: staged generation failed non-vacuous -c/check/test smoke." >&2
    bootstrap_deploy_tx_abort || echo "ERROR: deploy transaction rollback failed" >&2
    exit 1
  fi

  current_hash="$(hash_file "${staged_bin}")"
  if [ "${current_hash}" != "${full_hash}" ]; then
    echo "ERROR: deployed compiler hash differs from admitted Stage 4 candidate" >&2
    echo "  candidate: ${full_hash}" >&2
    echo "  deployed:  ${current_hash}" >&2
    bootstrap_deploy_tx_abort || echo "ERROR: deploy transaction rollback failed" >&2
    exit 1
  fi

  receipt_entries="${bootstrap_deploy_tx_dir}/receipt-entries.env"
  bootstrap_deploy_tx_write_receipt_entries "${receipt_entries}" || {
    echo "ERROR: deploy transaction entries could not be recorded" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  }
  receipt_entries_sha="$(hash_file "${receipt_entries}")"
  full_debug_manifest_hash="none"
  if [ -x "${full_dir}/simple-debug${exe_suffix}" ]; then
    full_debug_manifest_hash="$(hash_file "${full_dir}/simple-debug${exe_suffix}")"
  fi
  generation_manifest="${bootstrap_deploy_tx_dir}/bootstrap-generation.env"
  {
    echo "schema=bootstrap-deploy-generation-v1"
    echo "generation_id=${deploy_transaction_id}"
    echo "generation_kind=provenance-qualified"
    echo "platform=${PLATFORM}"
    echo "deploy_platform=${deploy_platform}"
    echo "transaction_entries_path=${bootstrap_deploy_tx_final_dir}/receipt-entries.env"
    echo "transaction_entries_sha256=${receipt_entries_sha}"
    echo "stage4_candidate_sha256=${full_hash}"
    echo "stage4_dual_mode=${stage4_dual_mode}"
    echo "stage4_debug_candidate_sha256=${full_debug_manifest_hash}"
    echo "stage4_provenance_sha256=${locked_stage4_provenance_sha}"
    echo "stage3_acceptance_sha256=${locked_stage3_acceptance_sha}"
    echo "policy_authority_sha256=${locked_policy_authority_sha}"
    echo "phase7_receipt_sha256=${phase7_receipt_sha256}"
    echo "performance_baseline_receipt_sha256=${phase7_baseline_receipt_sha256}"
    echo "performance_measurement_receipt_sha256=${phase7_measurement_receipt_sha256}"
  } >"${generation_manifest}" || exit 1
  chmod 444 "${receipt_entries}" "${generation_manifest}"
  generation_manifest_sha=$(hash_file "${generation_manifest}")
  receipt_tmp="${bootstrap_deploy_tx_dir}/bootstrap-deploy-receipt.env"
  {
    echo "schema=bootstrap-deploy-receipt-v3"
    echo "platform=${PLATFORM}"
    echo "deploy_platform=${deploy_platform}"
    echo "transaction_id=${deploy_transaction_id}"
    echo "transaction_status=committed"
    echo "generation_id=${deploy_transaction_id}"
    echo "generation_path=${bootstrap_deploy_tx_final_dir}"
    echo "generation_manifest_path=${bootstrap_deploy_tx_final_dir}/bootstrap-generation.env"
    echo "generation_manifest_sha256=${generation_manifest_sha}"
    echo "current_pointer_path=${deploy_dir}"
    echo "current_pointer_target=${bootstrap_deploy_tx_pointer_target}"
    echo "previous_pointer_target=${bootstrap_deploy_tx_previous_target}"
    echo "previous_generation_id=${bootstrap_deploy_tx_previous_generation}"
    echo "previous_generation_path=${bootstrap_deploy_tx_previous_path}"
    echo "previous_generation_manifest_path=${bootstrap_deploy_tx_previous_manifest}"
    echo "previous_generation_manifest_sha256=${bootstrap_deploy_tx_previous_manifest_sha256}"
    echo "transaction_entries_path=${bootstrap_deploy_tx_final_dir}/receipt-entries.env"
    echo "transaction_entries_sha256=${receipt_entries_sha}"
    echo "current_path=${deployed_bin}"
    echo "current_sha256=${current_hash}"
    echo "stage4_candidate_path=${bootstrap_deploy_tx_final_dir}/simple${exe_suffix}"
    echo "stage4_candidate_source_path=${full_bin}"
    echo "stage4_candidate_sha256=${full_hash}"
    bootstrap_deploy_tx_stable_fields
    echo "stage4_provenance_path=${bootstrap_deploy_tx_final_dir}/authority.stage4-provenance.env"
    echo "stage4_provenance_source_path=${stage4_provenance}"
    echo "stage4_provenance_sha256=${locked_stage4_provenance_sha}"
    echo "policy_authority_path=${bootstrap_deploy_tx_final_dir}/authority.kernel-policy.sdn"
    echo "policy_authority_source_path=${kernel_policy_manifest}"
    echo "policy_authority_sha256=${locked_policy_authority_sha}"
    echo "kernel_k1_policy=${selected_k1_policy}"
    echo "simple_abi_policy=${selected_abi_policy}"
    echo "plugin_manifest_policy=${selected_manifest_policy}"
    echo "coverage_cutover_policy=${selected_coverage_policy}"
    echo "coverage_implementation=${selected_coverage_implementation}"
    echo "performance_threshold_mode=${selected_performance_mode}"
    echo "performance_baseline_scope=${selected_performance_baseline_scope}"
    echo "performance_steady_rss_percent=${selected_performance_steady_percent}"
    echo "performance_growth_percent=${selected_performance_growth_percent}"
    echo "performance_warm_request_count=${selected_performance_warm_requests}"
    echo "phase7_receipt_path=${bootstrap_deploy_tx_final_dir}/authority.phase7.env"
    echo "phase7_receipt_source_path=${phase7_receipt_canonical}"
    echo "phase7_receipt_sha256=${phase7_receipt_sha256}"
    echo "phase7_candidate_manifest_path=${bootstrap_deploy_tx_final_dir}/authority.phase7-candidates.env"
    echo "phase7_candidate_manifest_source_path=${phase7_candidate_manifest}"
    echo "phase7_candidate_manifest_sha256=${phase7_candidate_manifest_sha256}"
    echo "performance_baseline_receipt_path=${bootstrap_deploy_tx_final_dir}/authority.performance-baseline.env"
    echo "performance_baseline_receipt_source_path=${phase7_baseline_receipt}"
    echo "performance_baseline_receipt_sha256=${phase7_baseline_receipt_sha256}"
    echo "performance_measurement_receipt_path=${bootstrap_deploy_tx_final_dir}/authority.performance-measurement.env"
    echo "performance_measurement_receipt_source_path=${phase7_measurement_receipt}"
    echo "performance_measurement_receipt_sha256=${phase7_measurement_receipt_sha256}"
    if [ -n "${STAGE4_CONTINUATION_RECEIPT:-}" ]; then
      echo "stage4_continuation_path=${STAGE4_CONTINUATION_RECEIPT}"
      echo "stage4_continuation_sha256=$(hash_file "${STAGE4_CONTINUATION_RECEIPT}")"
      echo "planner_stage4_binding_sha256=$(bootstrap_stage3_manifest_value planner_stage4_binding_sha256 "${STAGE4_CONTINUATION_RECEIPT}")"
    fi
    echo "timestamp_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "deployment_status=pass"
    echo "stage3_current_acceptance_status=${stage3_current_acceptance_status}"
    echo "stage3_current_acceptance_receipt=${bootstrap_deploy_tx_final_dir}/authority.stage3-acceptance.env"
    echo "stage3_current_acceptance_source_path=${stage3_acceptance_receipt}"
    echo "stage3_current_acceptance_sha256=${locked_stage3_acceptance_sha}"
    echo "platform_acceptance_claimed=false"
    cat "${receipt_entries}"
  } >"${receipt_tmp}"
  chmod 444 "${receipt_tmp}"
  bootstrap_deploy_tx_seal || {
    echo "ERROR: deploy generation could not be sealed" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  }
  if [ "${os}" != windows ]; then
    simple_release_bind_generation_launchers "${repo_root}" "${deploy_platform}" "${exe_suffix}" || {
      echo "ERROR: immutable generation launchers could not be bound" >&2
      bootstrap_deploy_tx_abort || true
      exit 1
    }
  fi
  bootstrap_deploy_tx_apply || {
    echo "ERROR: deploy generation pointer CAS failed" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  }
  # Publish the immutable admitted candidate; the transaction journal owns
  # rollback of the stable executable and its prior receipt on every exit.
  if [ "${os}" = windows ]; then
    stable_windows_bin="${bootstrap_deploy_tx_stable_path}"
    stable_windows_receipt="${repo_root}/bin/.simple-windows-stable-entrypoint.env"
    # bin/simple.exe's own <exe_dir>/providers/ needs the provider too. The
    # name is content-addressed by the pin, so it is published BEFORE the
    # executable, never overwrites another generation's provider, and a
    # rollback of bin/simple.exe needs no provider restore.
    if [ -n "${bootstrap_vector_provider_pin}" ]; then
      stable_windows_provider="$(dirname -- "${stable_windows_bin}")/${bootstrap_vector_provider_name}"
      if [ "$(hash_file "${stable_windows_provider}" 2>/dev/null)" != "${bootstrap_vector_provider_pin}" ]; then
        mkdir -p "$(dirname -- "${stable_windows_provider}")" &&
          cp "${bootstrap_deploy_tx_final_dir}/${bootstrap_vector_provider_name}" "${stable_windows_provider}.tmp.$$" &&
          [ "$(hash_file "${stable_windows_provider}.tmp.$$")" = "${bootstrap_vector_provider_pin}" ] &&
          mv -f "${stable_windows_provider}.tmp.$$" "${stable_windows_provider}" || {
            rm -f "${stable_windows_provider}.tmp.$$"
            echo "ERROR: deploy refused - could not publish the vector provider beside bin/simple.exe" >&2
            bootstrap_deploy_tx_abort || echo "ERROR: rollback incomplete; recovery journal retained" >&2
            exit 1
          }
      fi
    fi
    powershell.exe -NoProfile -NonInteractive -ExecutionPolicy Bypass \
      -File "${repo_root}/scripts/bootstrap/publish-windows-stable-entrypoint.ps1" \
      -Candidate "${bootstrap_deploy_tx_final_dir}/simple.exe" -Destination "${stable_windows_bin}" \
      -ExpectedSha256 "${full_hash}" -Receipt "${stable_windows_receipt}" || {
        echo "ERROR: deploy refused - could not atomically publish bin/simple.exe" >&2
        bootstrap_deploy_tx_abort || echo "ERROR: rollback incomplete; recovery journal retained" >&2
        exit 1
      }
    run_timeout 30 "${stable_windows_bin}" build --help >/dev/null 2>&1 || {
      echo "ERROR: deploy refused - published bin/simple.exe cannot execute build --help" >&2
      bootstrap_deploy_tx_abort || echo "ERROR: rollback incomplete; recovery journal retained" >&2
      exit 1
    }
  fi
  [ "$(hash_file "${deployed_bin}")" = "${full_hash}" ] || {
    echo "ERROR: published generation does not resolve to the admitted Stage 4 digest" >&2
    bootstrap_deploy_tx_abort || true
    exit 1
  }
  bootstrap_deploy_tx_commit || {
    bootstrap_deploy_tx_abort || true
    exit 1
  }
  echo "Deployed compiler and companions as immutable generation ${deploy_transaction_id}"
  echo "Deployment receipt: ${deploy_receipt}"

  if [ "${release_tests}" -eq 1 ]; then
    echo "Stage 6: running release whole-test gate..."
    bootstrap_progress_mark stage6 ""
    run_logged stage6-whole-tests "${deployed_bin}" test test --whole --mode=interpreter
  fi
fi

resume_stage4_finalize || exit 1

echo "Final binary: ${full_bin}"

# ===========================================================================
# Exit status — reflect self-host verification result
# ===========================================================================

# Invariant net. A stage-3 failure sets stage4_is_seed=1, which refuses the seed
# fallback and exits 2 BEFORE Stage 4 and before any deploy, so reaching this
# point with stage3_ok=0 is a control-flow regression, not a known limitation.
# The message this block used to print ("Stage 4 used the Rust seed instead of
# the self-hosted compiler") described behaviour the script no longer has, and
# reading it as live was what led a lane to believe a failed self-host could
# still deploy. Keep the exit-2 contract, but report it as the invariant break
# it would be.
if [ "${stage3_ok:-0}" -eq 0 ]; then
  echo ""
  echo "ERROR: internal invariant broken — reached completion with stage3_ok=0." >&2
  echo "  A failed self-host must have exited at the seed-fallback refusal." >&2
  echo "  Treat any binary deployed by this run as unverified." >&2
  bootstrap_verdict "FAILED: stage=${bootstrap_last_milestone} exit=2 signal=none reason=stage3-invariant-broken"
  exit 2
fi
[ "${stage3_current_acceptance_status}" = verified ] || {
  echo "ERROR: current Stage 3 acceptance was not bound to verified Stage 4 evidence." >&2
  bootstrap_verdict "FAILED: stage=${bootstrap_last_milestone} exit=2 signal=none reason=stage3-acceptance-unverified"
  exit 2
}

# Refresh the textual evidence consumed by the lightweight push hook only
# after every requested bootstrap phase and the Stage-3/4 acceptance binding
# have succeeded. An ad-hoc successful bootstrap therefore admits the next
# push without moving expensive compilation into the hook.
if ! sh "${repo_root}/scripts/check/check-bootstrap-must-pass.shs" \
  --record-bootstrap-success \
  --output-dir "${output_dir}" \
  --stage4-binary "${full_bin}" \
  --stage4-provenance "${full_bin}.provenance.env"; then
  echo "ERROR: bootstrap completed but mandatory-check evidence was not recorded." >&2
  bootstrap_verdict "FAILED: stage=${bootstrap_last_milestone} exit=1 signal=none reason=mandatory-check-evidence-not-recorded"
  exit 1
fi
bootstrap_verdict "ADMITTED: stage=complete exit=0 signal=none reason=bootstrap-must-pass-recorded"
bootstrap_progress_mark complete ""
