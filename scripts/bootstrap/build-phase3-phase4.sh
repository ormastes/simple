#!/bin/sh
# ==============================================================================
# PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER
# Guarded by: scripts/check/fast-verify-bootstrap-scripts.shs
# ==============================================================================
# Thin POSIX forwarding wrapper to scripts/bootstrap/build-phase3-phase4.shs.
set -eu
SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
BUILD_PHASE34_INVOKED_AS="build-phase3-phase4.sh"
export BUILD_PHASE34_INVOKED_AS
exec sh "$SCRIPT_DIR/build-phase3-phase4.shs" "$@"
