#!/usr/bin/env bash
set -eu
exe=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
printf '3 0 1\n-3 0 -1\n1 1 1\n-1 -1 -1\n' | "$exe" solve 2 > model
grep -Fx 'FEASIBLE 1/3 2/3' model
printf '1 1 2\n0 -1 0\n' | "$exe" project 2 1 > proof
"$exe" replay < proof > result
grep -Fx 'PROJECTED 1 1' result
grep -Fx '1 2' result
printf '1 1 1\n-1 -1 -3\n' | "$exe" solve 2 > contradiction
grep -E '^INFEASIBLE ' contradiction
printf ' ' >> proof
if "$exe" replay < proof > invalid 2>/dev/null; then
    echo 'Noncanonical certificate accepted' >&2
    exit 1
fi
test ! -s invalid
printf 'installed offline mathematical CLI accepted\n'
