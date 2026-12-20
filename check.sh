#!/bin/sh
# Check from source and reject any nonstandard dependency in the axiom reports.
set -eu
cd "$(dirname "$0")"
if [ -z "${LEAN_PATH:-}" ]; then
  exec lake env sh ./check.sh
fi
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean "$out"/report; rmdir "$out"' EXIT
lean --version
export LEAN_PATH="$out:$LEAN_PATH"
for module in Ingleton Uniform Realize Loss Reduce Ninth; do
  echo "Checking $module"
  lean -o "$out/$module.olean" "$module.lean" >> "$out/report" || { cat "$out/report"; exit 1; }
done
cat "$out/report"
test "$(grep -c 'depends on axioms:' "$out/report")" = 3
grep -Fq "'IX.ninth' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/report"
if grep 'depends on axioms:' "$out/report" | grep -Fv '[propext, Classical.choice, Quot.sound]'; then
  echo "Unexpected axiom report" >&2
  exit 1
fi
