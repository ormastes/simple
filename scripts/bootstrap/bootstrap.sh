#!/bin/sh
# Thin POSIX forwarding wrapper to scripts/bootstrap/bootstrap.shs.
set -eu
SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
exec sh "$SCRIPT_DIR/bootstrap.shs" "$@"
