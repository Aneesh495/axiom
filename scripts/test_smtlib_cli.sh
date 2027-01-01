#!/usr/bin/env bash
set -euo pipefail
binary="$1"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

check() {
  local name="$1" expected="$2"
  cat > "$work/$name.smt2"
  printf '%s\n' "$expected" > "$work/$name.expected"
  "$binary" "$work/$name.smt2" > "$work/$name.file"
  "$binary" - < "$work/$name.smt2" > "$work/$name.stdin"
  diff -u "$work/$name.expected" "$work/$name.file"
  diff -u "$work/$name.expected" "$work/$name.stdin"
}

check boolean_declaration 'sat' <<'SMT'
(declare-const b Bool)
(assert (not b))
(check-sat)
SMT

check scoped_boolean $'sat\nunsat\nsat' <<'SMT'
(declare-const b Bool)
(assert (not b))
(check-sat)
(push 1)
(assert b)
(check-sat)
(pop 1)
(check-sat)
SMT

check integer_declaration 'sat' <<'SMT'
(declare-const x Int)
(assert (= x 0))
(check-sat)
SMT

check explicit_contradiction 'unsat' <<'SMT'
(declare-const b Bool)
(assert b)
(assert (not b))
(check-sat)
SMT

echo "SMT-LIB CLI: 4 scripts, file and stdin passed"
