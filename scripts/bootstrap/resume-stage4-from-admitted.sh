#!/bin/sh
# Sourced by bootstrap-from-scratch.sh after canonical receipt validation and
# portable output-lock acquisition. It must never start a compiler itself.

resume_stage4_continuation_lock=
resume_stage4_before=
resume_stage4_receipt=
resume_stage4_admission=
resume_stage4_work=

resume_stage4_release_continuation_lock() {
  [ -z "${resume_stage4_work:-}" ] || rm -f "${resume_stage4_work}" "${resume_stage4_work}.part" "${resume_stage4_work}.tmp.$$"
  resume_stage4_continuation_lock=
}

resume_stage4_snapshot() {
  destination=$1 output=$2 platform=$3
  work="${destination}.work.$$"; resume_stage4_work=$work
  rm -f "$work"
  for protected in "$output/stage2/$platform" "$output/stage3/$platform"; do
    [ -d "$protected" ] && [ ! -L "$protected" ] || return 1
    bootstrap_stage3_directory_snapshot "$work.part" "$protected" || return 1
    printf 'directory=%s\n' "$protected" >>"$work"
    cat "$work.part" >>"$work"
    rm -f "$work.part"
  done
  mv "$work" "$destination"
  resume_stage4_work=
}

resume_stage4_prepare() {
  output=$(bootstrap_stage3_canonical_path "$1") || return 1
  root=$2 platform=$3 planner_receipt=$(bootstrap_stage3_canonical_file "$4") || return 1
  # A Stage 2 compiler-test matrix that ran and was REJECTED blocks Stage 4
  # (fail closed, a symlink included).
  if [ -e "$output/stage2-compiler-tests/$platform/rejection.env" ] ||
     [ -L "$output/stage2-compiler-tests/$platform/rejection.env" ]; then
    echo "error: Stage 2 compiler-test matrix was REJECTED ($output/stage2-compiler-tests/$platform/rejection.env); do NOT resume Stage 4 from this output until the failure is understood and a Stage 2 passes its matrix" >&2
    return 1
  fi
  # A deferred Stage 2 compiler-test matrix (--defer-stage2-compiler-tests)
  # blocks Stage 4 too until admit-built-stage2-compiler-tests.shs passes it.
  if [ -e "$output/stage2-compiler-tests/$platform/deferred.env" ] ||
     [ -L "$output/stage2-compiler-tests/$platform/deferred.env" ]; then
    resume_stage4_stage2="$output/stage3/$platform/stage2-admitted/simple"
    case "$platform" in *windows*) resume_stage4_stage2="${resume_stage4_stage2}.exe" ;; esac
    resume_stage4_stage2_sha=$(bootstrap_stage3_hash_file "$resume_stage4_stage2") && [ -n "$resume_stage4_stage2_sha" ] || {
      echo "error: cannot hash the admitted Stage 2 $resume_stage4_stage2 for the deferred compiler-test gate" >&2
      return 1
    }
    sh "$root/scripts/bootstrap/lib/verify-stage2-compiler-tests.shs" --if-deferred \
      "$output" "$platform" "$resume_stage4_stage2" "$resume_stage4_stage2_sha" >/dev/null || {
      echo "error: Stage 2 compiler-test matrix was DEFERRED and is not admitted; run scripts/bootstrap/admit-built-stage2-compiler-tests.shs first" >&2
      return 1
    }
  fi
  preflight_receipt=${SIMPLE_BOOTSTRAP_PREFLIGHT_RECEIPT:-"$output/bootstrap-preflight.env"}
  preflight_seed="$root/src/compiler_rust/target/bootstrap/simple"
  case "$platform" in *windows*) preflight_seed="${preflight_seed}.exe" ;; esac
  preflight_expected_config="platform=${platform};backend=${backend};mode=${bootstrap_mode};lane=full-bootstrap"
  sh "$root/scripts/check/check-bootstrap-preflight.shs" \
    --seed="$preflight_seed" --expect-config="$preflight_expected_config" \
    --verify-receipt="$preflight_receipt" || {
    echo "error: Stage 4 continuation lacks current authoritative preflight evidence" >&2
    return 1
  }
  preflight_receipt=$(bootstrap_stage3_canonical_file "$preflight_receipt") || return 1
  bootstrap_planner_v2_verify "$planner_receipt" "$root" || {
    echo "error: Stage 4 planner admission v2 did not verify" >&2; return 1;
  }
  [ "$(bootstrap_planner_v2_field target "$planner_receipt")" = "//bootstrap:stage4" ] || return 1
  [ "$(bootstrap_planner_v2_field platform "$planner_receipt")" = "$platform" ] || return 1
  [ "$output" = "$1" ] && [ -d "$output" ] && [ ! -L "$output" ] || return 1
  manifest="$output/stage3/$platform/provenance.env"
  candidate="$output/stage3/$platform/simple"
  case "$platform" in *windows*) candidate="${candidate}.exe" ;; esac
  manifest=$(bootstrap_stage3_canonical_file "$manifest") || return 1
  candidate=$(bootstrap_stage3_canonical_file "$candidate") || return 1
  stage2_sanity="${manifest%/*}/stage2-sanity.env"
  bootstrap_stage3_verify_manifest "$manifest" "$manifest" "$root" "$candidate" \
    "$candidate" "${manifest}.authority-map.env" || {
    echo "error: admitted Stage 3 provenance did not verify" >&2; return 1;
  }
  [ "$(bootstrap_stage3_manifest_value backend "$manifest")" = "$backend" ] || return 1
  [ "$(bootstrap_stage3_manifest_value mode "$manifest")" = "$bootstrap_mode" ] || return 1
  bootstrap_runtime_authority_path=$(bootstrap_stage3_canonical_path \
    "$(bootstrap_stage3_manifest_value runtime_path "$manifest")") || return 1
  SIMPLE_RUNTIME_PATH=$bootstrap_runtime_authority_path
  export SIMPLE_RUNTIME_PATH
  source_sha=$(bootstrap_stage3_manifest_value source_fingerprint "$manifest") || return 1
  expected_binding=$(bootstrap_stage3_stage4_binding_sha256 \
    "$planner_receipt" "$candidate" "$manifest" "$backend") || return 1
  [ "${SIMPLE_BOOTSTRAP_STAGE4_BINDING_SHA256:-}" = "$expected_binding" ] || {
    echo "error: Stage 4 planner/candidate/source/backend binding mismatch" >&2; return 1;
  }
  full="$output/full/$platform/simple"
  full_debug="$output/full/$platform/simple-debug"
  case "$platform" in *windows*) full="${full}.exe"; full_debug="${full_debug}.exe" ;; esac
  [ ! -e "$full" ] && [ ! -L "$full" ] &&
    [ ! -e "$full_debug" ] && [ ! -L "$full_debug" ] &&
    [ ! -e "${full}.provenance.env" ] && [ ! -L "${full}.provenance.env" ] || {
    echo "error: Stage 4 resume output collision" >&2; return 1;
  }
  lock=${bootstrap_lock_handle:?canonical bootstrap output lock is required}
  [ -f "$lock" ] && [ ! -L "$lock" ] && portable_lock_handle_is_owned "$lock" || {
    echo "error: admitted Stage 4 continuation lock is not parent-owned" >&2; return 1;
  }
  resume_stage4_continuation_lock=$lock; bootstrap_lock=$lock
  resume_stage4_before="$output/stage4-continuation-before.sha256"
  [ ! -e "$resume_stage4_before" ] && [ ! -L "$resume_stage4_before" ] || return 1
  resume_stage4_snapshot "$resume_stage4_before" "$output" "$platform" || return 1
  receipt="$output/stage4-continuation.env"; resume_stage4_receipt=$receipt
  [ ! -e "$receipt" ] && [ ! -L "$receipt" ] || return 1
  admission="$output/stage4-continuation-admission.env"
  [ ! -e "$admission" ] && [ ! -L "$admission" ] || return 1
  resume_stage4_admission=$admission
  umask 077
  {
    echo schema=simple-bootstrap-stage4-continuation-admission-v1
    echo status=prepared
    echo planner_receipt_path="$planner_receipt"
    echo planner_receipt_sha256="$(bootstrap_stage3_hash_file "$planner_receipt")"
    echo planner_stage4_binding_sha256="$expected_binding"
    echo preflight_receipt_path="$preflight_receipt"
    echo preflight_receipt_sha256="$(bootstrap_stage3_hash_file "$preflight_receipt")"
    echo source_fingerprint="$source_sha"
    echo backend="$backend"
    echo stage3_provenance_path="$manifest"
    echo stage3_provenance_sha256="$(bootstrap_stage3_hash_file "$manifest")"
    echo parent_compiler_path="$candidate"
    echo parent_compiler_sha256="$(bootstrap_stage3_hash_file "$candidate")"
    echo lineage_path="${scheduler_lineage_admission:?scheduler lineage is required}"
    echo lineage_sha256="${scheduler_lineage_sha256:?scheduler lineage hash is required}"
    echo bootstrap_lock_path="$lock"
    echo bootstrap_lock_owner_pid="$$"
    echo immutable_snapshot_path="$resume_stage4_before"
    echo immutable_snapshot_sha256="$(bootstrap_stage3_hash_file "$resume_stage4_before")"
  } >"${admission}.tmp.$$"
  mv "${admission}.tmp.$$" "$admission"
  STAGE4_CONTINUATION_RECEIPT=$admission
  export STAGE4_CONTINUATION_RECEIPT
}

resume_stage4_verify_immutable() {
  [ -n "${resume_stage4_before:-}" ] || return 0
  after="${resume_stage4_before%.sha256}-after.sha256"
  resume_stage4_snapshot "$after" "$output_dir" "$PLATFORM" || return 1
  cmp -s "$resume_stage4_before" "$after" || {
    echo "error: Stage 2/3 changed during Stage 4 continuation" >&2; return 1;
  }
}

resume_stage4_finalize() {
  [ -n "${resume_stage4_before:-}" ] || return 0
  resume_stage4_verify_immutable || return 1
  after="${resume_stage4_before%.sha256}-after.sha256"
  [ -f "$full_bin" ] && [ ! -L "$full_bin" ] &&
    [ -f "${full_bin}.provenance.env" ] && [ ! -L "${full_bin}.provenance.env" ] || return 1
  tmp="${resume_stage4_receipt}.tmp.$$"; resume_stage4_work=$tmp
  # Provenance already pins the admission bytes. Never rewrite them when
  # publishing completion: completion -> provenance -> admission is acyclic.
  [ ! -e "$resume_stage4_receipt" ] && [ ! -L "$resume_stage4_receipt" ] || return 1
  stage4_verify_continuation_binding "${full_bin}.provenance.env" || return 1
  [ "$(bootstrap_stage3_manifest_value stage4_continuation_path "${full_bin}.provenance.env")" = "$resume_stage4_admission" ] || return 1
  sed -e 's/^schema=simple-bootstrap-stage4-continuation-admission-v1$/schema=simple-bootstrap-stage4-continuation-v2/' \
      -e 's/^status=prepared$/status=pass/' "$resume_stage4_admission" >"$tmp" || return 1
  {
    echo admission_path="$resume_stage4_admission"
    echo admission_sha256="$(bootstrap_stage3_hash_file "$resume_stage4_admission")"
    echo immutable_status=pass
    echo immutable_after_path="$after"
    echo immutable_after_sha256="$(bootstrap_stage3_hash_file "$after")"
    echo stage4_output_sha256="$(bootstrap_stage3_hash_file "$full_bin")"
    echo stage4_provenance_sha256="$(bootstrap_stage3_hash_file "${full_bin}.provenance.env")"
    echo stage4_output_path="$full_bin"
    echo stage4_provenance_path="${full_bin}.provenance.env"
    if [ "${stage4_dual_mode:-1}" -eq 1 ] && [ -n "${full_debug_bin:-}" ] && [ -e "${full_debug_bin}" ]; then
      [ -f "$full_debug_bin" ] && [ ! -L "$full_debug_bin" ] && [ -x "$full_debug_bin" ] || exit 1
      echo stage4_debug_output_path="$full_debug_bin"
      echo stage4_debug_output_sha256="$(bootstrap_stage3_hash_file "$full_debug_bin")"
    fi
  } >>"$tmp" || return 1
  if [ "${SIMPLE_BOOTSTRAP_STAGE4_QUARANTINE:-0}" = 1 ]; then
    [ "${deploy:-0}" -eq 0 ] || return 1
    echo publication_status=quarantined >>"$tmp" || return 1
    echo deploy_receipt_path=not-published >>"$tmp" || return 1
    echo deploy_receipt_sha256=not-published >>"$tmp" || return 1
  else
    resume_stage4_deploy_platform=$(simple_release_platform_dir "$PLATFORM") || return 1
    deploy_receipt="$repo_root/bin/release/$resume_stage4_deploy_platform/bootstrap-deploy-receipt.env"
    [ -f "$deploy_receipt" ] && [ ! -L "$deploy_receipt" ] || return 1
    echo publication_status=deployed >>"$tmp" || return 1
    echo deploy_receipt_path="$deploy_receipt" >>"$tmp" || return 1
    echo deploy_receipt_sha256="$(bootstrap_stage3_hash_file "$deploy_receipt")" >>"$tmp" || return 1
  fi
  mv "$tmp" "$resume_stage4_receipt"; resume_stage4_work=
}
