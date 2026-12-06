#!/bin/sh
# Canonical thin POSIX Phase 1 bootstrap launcher.
# Builds or plans Phase 1 (Rust seed compiler + runtime archives) by delegating
# to scripts/bootstrap/bootstrap.shs without duplicating phase logic.
# Design: doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md
#
# Exit codes:
#   0  success (--help, --dry-run, or delegated Phase 1 pass)
#   2  unknown flag or invalid argument (fail-closed)
#   3  required delegate scripts/bootstrap/bootstrap.shs missing
set -u

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
DELEGATE="$SCRIPT_DIR/bootstrap.shs"

usage() {
  cat <<'EOF'
Usage: sh scripts/bootstrap/phase1.sh [options]

Canonical thin Phase 1 launcher (delegates to scripts/bootstrap/bootstrap.shs).

Options:
  --help, -h                 Show this help message and exit 0
  --dry-run                  Print the Phase 1 launcher plan and delegated plan without building
  --profile=<debug|release>  Phase 1 seed build profile (default: release)
  --output=<dir>             Output root forwarded to bootstrap.shs
EOF
}

arg_error() {
  printf 'error: phase1.sh: %s\n' "$*" >&2
  exit 2
}

dry_run=0
profile=release
output=''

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
    *)
      arg_error "unknown option '$1'"
      ;;
  esac
done

if [ ! -f "$DELEGATE" ]; then
  printf 'error: phase1.sh: missing delegate %s\n' "$DELEGATE" >&2
  exit 3
fi

if [ "$dry_run" -eq 1 ]; then
  out_display=${output:-build/bootstrap}
  if [ -n "$output" ]; then
    printf 'PHASE1_PLAN|launcher=phase1.sh|stage=phase1|profile=%s|output=%s|delegate=scripts/bootstrap/bootstrap.shs|args=--from=1 --to=1 --output=%s\n' \
      "$profile" "$out_display" "$output"
    exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 "--output=$output" --dry-run
  else
    printf 'PHASE1_PLAN|launcher=phase1.sh|stage=phase1|profile=%s|output=%s|delegate=scripts/bootstrap/bootstrap.shs|args=--from=1 --to=1\n' \
      "$profile" "$out_display"
    exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 --dry-run
  fi
fi

if [ -n "$output" ]; then
  exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1 "--output=$output"
else
  exec env "SIMPLE_PHASE1_PROFILE=$profile" sh "$DELEGATE" --from=1 --to=1
fi
