#!/bin/sh
set -eu

if ! command -v setsid >/dev/null && ! command -v perl >/dev/null; then
    echo "Skipping CSDP interrupt test (needs setsid or perl)"
    exit 0
fi

CSDP_PIDFILE=$(mktemp /tmp/hol-sos-XXXXXX)
trap 'rm -f "$CSDP_PIDFILE"' EXIT
export CSDP_PIDFILE
export HOL4_CSDP_EXECUTABLE=$(cat <<'COMMAND'
sh -c 'echo "$$" > "$CSDP_PIDFILE"; exec sleep 120' csdp
COMMAND
)
./selftest_sos_interrupt.exe
