#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
for f in check independent grouping; do
  case "$f" in
    check) expected=summary.json ;;
    *) expected="$f.json" ;;
  esac
  python3 -B "$f.py" > "$work/$expected"
  cmp "$work/$expected" "$expected"
  echo "$f.py matches $expected"
done
