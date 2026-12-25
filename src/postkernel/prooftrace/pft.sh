#!/bin/sh
set -eu
pft_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
pft_holdir=$(CDPATH= cd -- "$pft_dir/../../.." && pwd)
if [ "${1:-}" = merge ] && [ "${PFT_NO_NATIVE:-0}" != 1 ] &&
   [ -x "$pft_dir/pft-merge" ]; then
  shift
  exec "$pft_dir/pft-merge" "$@"
fi
pft_args=$(mktemp)
trap 'rm -f "$pft_args"' EXIT HUP INT TERM
: > "$pft_args"
for pft_arg do
  printf '%s\000' "$pft_arg" >> "$pft_args"
done
HOL_PFT_ARGS_FILE=$pft_args HOL_PFT_LIB_DIR=$pft_dir \
  "${PFT_HOL:-$pft_holdir/bin/hol}" run --bare "$pft_dir/pft-main.sml"
