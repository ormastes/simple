#!/bin/sh
# Canonical thin POSIX Phase 1 bootstrap launcher.
# Builds or plans Phase 1 (Rust seed compiler + runtime archives) by delegating
# to scripts/bootstrap/bootstrap.shs, or routes through verified seed/shs
# onto scripts/bootstrap/phase1-shs-entry.shs when --seed-bundle and
# --trust-anchor (or --shs-entry) are provided.
# Design: doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md
#
# Exit codes:
#   0  success (--help, --dry-run, or delegated Phase 1 pass)
#   2  unknown flag or invalid argument (fail-closed)
#   3  required delegate script missing
#  64  seed bundle / trust anchor verification failed (fail-closed)
set -u

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd -P)
DELEGATE="$SCRIPT_DIR/bootstrap.shs"
SHS_ENTRY="$SCRIPT_DIR/phase1-shs-entry.shs"

usage() {
  cat <<'EOF'
Usage: sh scripts/bootstrap/phase1.sh [options] [-- passthrough...]

Canonical thin Phase 1 launcher (delegates to scripts/bootstrap/bootstrap.shs,
or routes through verified seed/shs onto scripts/bootstrap/phase1-shs-entry.shs).

Options:
  --help, -h                 Show this help message and exit 0
  --dry-run                  Print the Phase 1 launcher plan and delegated plan without building
  --profile=<debug|release>  Phase 1 seed build profile (default: release)
  --output=<dir>             Output root forwarded to delegate
  --product=<prod>           Bootstrap product (slim-compiler|all-libs|all-tools|all)
  --seed-bundle=<dir>        Local seed bundle dir containing simple (or bin/simple)
  --trust-anchor=<sha256>    Expected lowercase/uppercase 64-hex SHA-256 of seed binary
  --shs-entry                Route Phase 1 through scripts/bootstrap/phase1-shs-entry.shs
EOF
}

arg_error() {
  printf 'error: phase1.sh: %s\n' "$*" >&2
  exit 2
}

trust_error() {
  printf 'bootstrap-trust-error: phase1.sh: %s\n' "$*" >&2
  exit 64
}

dry_run=0
profile=release
output=''
product='all'
seed_bundle=''
trust_anchor=''
shs_entry=0
passthrough=''

append_pt() {
  passthrough="$passthrough
$1"
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --dry-run)
      dry_run=1
      shift
      ;;
    --shs-entry)
      shs_entry=1
      shift
      ;;
    --profile=*)
      profile=${1#*=}
      case "$profile" in
        debug|release) ;;
        *) arg_error "--profile must be debug or release (got '$profile')" ;;
      esac
      shift
      ;;
    --profile)
      [ "$#" -ge 2 ] || arg_error "--profile requires a value (debug or release)"
      profile=$2
      case "$profile" in
        debug|release) ;;
        *) arg_error "--profile must be debug or release (got '$profile')" ;;
      esac
      shift 2
      ;;
    --output=*)
      output=${1#*=}
      [ -n "$output" ] || arg_error "--output requires a non-empty directory path"
      shift
      ;;
    --output)
      [ "$#" -ge 2 ] || arg_error "--output requires a directory path"
      case "$2" in
        ''|-*) arg_error "--output requires a directory path" ;;
      esac
      output=$2
      shift 2
      ;;
    --product=*)
      product=${1#*=}
      case "$product" in
        slim-compiler|all-libs|all-tools|all) ;;
        *) arg_error "--product must be slim-compiler, all-libs, all-tools, or all (got '$product')" ;;
      esac
      shift
      ;;
    --product)
      [ "$#" -ge 2 ] || arg_error "--product requires a value"
      product=$2
      case "$product" in
        slim-compiler|all-libs|all-tools|all) ;;
        *) arg_error "--product must be slim-compiler, all-libs, all-tools, or all (got '$product')" ;;
      esac
      shift 2
      ;;
    --seed-bundle=*)
      seed_bundle=${1#*=}
      [ -n "$seed_bundle" ] || arg_error "--seed-bundle requires a non-empty directory path"
      shift
      ;;
    --seed-bundle)
      [ "$#" -ge 2 ] || arg_error "--seed-bundle requires a directory path"
      case "$2" in
        ''|-*) arg_error "--seed-bundle requires a directory path" ;;
      esac
      seed_bundle=$2
      shift 2
      ;;
    --trust-anchor=*)
      trust_anchor=${1#*=}
      [ -n "$trust_anchor" ] || arg_error "--trust-anchor requires a SHA-256 hex digest"
      shift
      ;;
    --trust-anchor)
      [ "$#" -ge 2 ] || arg_error "--trust-anchor requires a SHA-256 hex digest"
      case "$2" in
        ''|-*) arg_error "--trust-anchor requires a SHA-256 hex digest" ;;
      esac
      trust_anchor=$2
      shift 2
      ;;
    --)
      shift
      while [ "$#" -gt 0 ]; do
        append_pt "$1"
        shift
      done
      break
      ;;
    *)
      arg_error "unknown option '$1'"
      ;;
  esac
done

if [ -n "$seed_bundle" ] && [ -z "$trust_anchor" ]; then
  trust_error "--seed-bundle requires --trust-anchor=<sha256>"
fi
if [ -n "$trust_anchor" ] && [ -z "$seed_bundle" ]; then
  trust_error "--trust-anchor requires --seed-bundle=<dir>"
fi

verify_seed_bundle() {
  _anchor=$(printf '%s' "$trust_anchor" | tr '[:upper:]' '[:lower:]')
  case "$_anchor" in
    *[!0-9a-f]*) trust_error "--trust-anchor must be a 64-character hex SHA-256 digest" ;;
  esac
  [ "${#_anchor}" -eq 64 ] || trust_error "--trust-anchor must be a 64-character hex SHA-256 digest"

  [ -d "$seed_bundle" ] || trust_error "seed bundle directory missing: $seed_bundle"
  seed_bin=''
  for _cand in "$seed_bundle/simple" "$seed_bundle/bin/simple"; do
    if [ -f "$_cand" ] && [ -r "$_cand" ]; then
      seed_bin=$_cand
      break
    fi
  done
  [ -n "$seed_bin" ] || trust_error "seed binary missing or unreadable under $seed_bundle (expected simple or bin/simple)"

  actual_sha=''
  if command -v sha256sum >/dev/null 2>&1; then
    actual_sha=$(sha256sum "$seed_bin" 2>/dev/null | awk '{print $1}')
  elif command -v shasum >/dev/null 2>&1; then
    actual_sha=$(shasum -a 256 "$seed_bin" 2>/dev/null | awk '{print $1}')
  else
    trust_error "host sha256sum/shasum unavailable to verify seed bundle"
  fi
  actual_sha=$(printf '%s' "$actual_sha" | tr '[:upper:]' '[:lower:]')
  [ -n "$actual_sha" ] || trust_error "failed to compute SHA-256 for $seed_bin"
  [ "$actual_sha" = "$_anchor" ] || trust_error "seed SHA-256 mismatch for $seed_bin (expected $_anchor, got $actual_sha)"
  trust_anchor_norm=$_anchor

  shs_bin=''
  for _scand in "$seed_bundle/shs" "$seed_bundle/bin/shs"; do
    if [ -x "$_scand" ]; then
      shs_bin=$_scand
      break
    fi
  done
}

find_host_shs_bin() {
  for _hc in \
    "$REPO_ROOT/bin/release/aarch64-unknown-linux-gnu/shs" \
    "$REPO_ROOT/bin/release/x86_64-unknown-linux-gnu/shs" \
    "$REPO_ROOT/bin/release/x86_64-apple-darwin/shs" \
    "$REPO_ROOT/bin/release/aarch64-apple-darwin/shs" \
    "$REPO_ROOT/bin/shs"; do
    if [ -x "$_hc" ]; then
      printf '%s\n' "$_hc"
      return 0
    fi
  done
  return 1
}

if [ -n "$seed_bundle" ]; then
  verify_seed_bundle
  shs_entry=1
fi

if [ "$shs_entry" -eq 1 ]; then
  if [ ! -f "$SHS_ENTRY" ]; then
    printf 'error: phase1.sh: missing SHS entry %s\n' "$SHS_ENTRY" >&2
    exit 3
  fi
  out_display=${output:-build/bootstrap}
  set -- "--profile=$profile" "--product=$product"
  [ -n "$output" ] && set -- "$@" "--output=$output"
  if [ -n "$seed_bundle" ]; then
    set -- "$@" "--seed-bundle=$seed_bundle" "--trust-anchor=$trust_anchor_norm"
  fi
  if [ -n "$passthrough" ]; then
    _old_ifs=$IFS
    IFS='
'
    for _pt in $passthrough; do
      [ -n "$_pt" ] && set -- "$@" "$_pt"
    done
    IFS=$_old_ifs
  fi

  if [ "$dry_run" -eq 1 ]; then
    if [ -n "$seed_bundle" ]; then
      printf 'PHASE1_PLAN|launcher=phase1.sh|stage=phase1|profile=%s|output=%s|delegate=scripts/bootstrap/phase1-shs-entry.shs|seed_bundle=%s|trust_anchor=%s|seed_bin=%s|trust=verified|args=--from=1 --to=1 --product=%s\n' \
        "$profile" "$out_display" "$seed_bundle" "$trust_anchor_norm" "$seed_bin" "$product"
    else
      printf 'PHASE1_PLAN|launcher=phase1.sh|stage=phase1|profile=%s|output=%s|delegate=scripts/bootstrap/phase1-shs-entry.shs|args=--from=1 --to=1 --product=%s\n' \
        "$profile" "$out_display" "$product"
    fi
    printf 'PHASE_PLAN|phase=1|product=%s|mode=file|--backend=llvm\n' "$product"
    exit 0
  fi

  if [ -n "$seed_bundle" ]; then
    if [ -n "$shs_bin" ]; then
      exec "$shs_bin" "$SHS_ENTRY" "$@"
    fi
    [ -x "$seed_bin" ] || trust_error "verified seed binary is not executable: $seed_bin"
    exec "$seed_bin" run "$REPO_ROOT/src/app/shs/main.spl" "$SHS_ENTRY" "$@"
  fi

  host_shs=$(find_host_shs_bin || true)
  [ -n "$host_shs" ] || trust_error "--shs-entry without --seed-bundle requires an installed shs binary"
  exec "$host_shs" "$SHS_ENTRY" "$@"
fi

if [ ! -f "$DELEGATE" ]; then
  printf 'error: phase1.sh: missing delegate %s\n' "$DELEGATE" >&2
  exit 3
fi

if [ "$dry_run" -eq 1 ]; then
  out_display=${output:-build/bootstrap}
  if [ -n "$output" ]; then
    printf 'PHASE1_PLAN|launcher=phase1.sh|stage=phase1|profile=%s|output=%s|delegate=scripts/bootstrap/bootstrap.shs|args=--from=1 --to=1 --output=%s\n' \
      "$profile" "$out_display" "$output"
    exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 "--product=$product" "--output=$output" --dry-run
  else
    printf 'PHASE1_PLAN|launcher=phase1.sh|stage=phase1|profile=%s|output=%s|delegate=scripts/bootstrap/bootstrap.shs|args=--from=1 --to=1\n' \
      "$profile" "$out_display"
    exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 "--product=$product" --dry-run
  fi
fi

if [ -n "$output" ]; then
  exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 "--product=$product" "--output=$output"
else
  exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 "--product=$product"
fi
