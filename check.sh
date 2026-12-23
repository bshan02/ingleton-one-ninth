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
for module in Ingleton Uniform Realize Loss Reduce Ninth ShannonAudit; do
  echo "Checking $module"
  lean -t0 -o "$out/$module.olean" "$module.lean" >> "$out/report" || { cat "$out/report"; exit 1; }
done
cat "$out/report"
for theorem in IX.chooseMaps IX.finiteSource IX.ninth ShannonAudit.bridge ShannonAudit.strict; do
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/report"
done
lean --run Recheck.lean "$out"
