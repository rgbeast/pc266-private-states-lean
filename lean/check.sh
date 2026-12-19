#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  "") exec lake env bash check.sh --env ;;
  --env) ;;
  *) exit 2 ;;
esac
sha256sum --quiet -c base/SHA256SUMS
lean --version
mkdir -p build
out=$(mktemp -d "$PWD/build/run.XXXXXXXX")
export LEAN_PATH="$out:${LEAN_PATH:-}"
mkdir -p "$out"/{stages,audit} build
echo "$out" >build/latest
base=(Lockability Instrument Limits Preparation Optimality)
modules=(Privacy OutputClosure Distance Readout Transcript Discard Residual Flagged Loss
 Roots Align LiftBlocks PureDistance Coherent Reverse LocalLift Source Equivalence
 Marginal Instruments TreeMass TreeChannel ChannelClosure RoundOutputs Links LinkedRates FiniteStage
 audit/Compression audit/Scope
 stages/{Physical,Coordinates,Node,Graft,Assemble,Compile,Refine,Adaptive,Tests,Connection,Operational,Transfer,Records,Example} Main)
for f in "${base[@]}" "${modules[@]}"; do
  src=$f.lean
  if [[ -f base/$src ]]; then src=base/$src; fi
  echo "Compiling $src"
  if ! lean -j2 -o "$out/$f.olean" "$src" >"$out/$f.log" 2>&1; then cat "$out/$f.log"; exit 1; fi
  if grep -E 'sorryAx|warning:|error:' "$out/$f.log"; then exit 1; fi
done
{
  for f in "${modules[@]}"; do echo "import ${f//\//.}"; done
  for f in "${modules[@]}"; do
    ns=Lockability.Instrument.Privacy
    if [[ $f == audit/Compression ]]; then ns=StageAudit; fi
    awk -v ns="$ns" '/^theorem /{print "#print axioms " ns "." $2}' "$f.lean"
  done
} >"$out/Audit.lean"
# Keep the same imports in each batch of theorem queries.
grep '^#print' "$out/Audit.lean" | split -l 30 -d - "$out/Batch"
for f in "$out"/Batch??; do
  { grep '^import' "$out/Audit.lean"; cat "$f"; } >"$f.lean"
  lean -j2 "$f.lean" >"$f.txt"
done
cat "$out"/Batch??.txt >build/verification.txt
diff -u <(awk '/^#print axioms /{print $3}' "$out/Audit.lean") <(cut -d"'" -f2 build/verification.txt)
test "$(cut -d"'" -f2 build/verification.txt | sort -u | wc -l)" = 226
test "$(grep -c '^#print axioms' "$out/Audit.lean")" = 226
test "$(wc -l <build/verification.txt)" = 226
if grep -Ev "^'[^']+' (depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]|does not depend on any axioms)$" build/verification.txt; then exit 1; fi
if [[ -f verification.txt ]]; then diff -u verification.txt build/verification.txt; fi
echo 'PASS. 5 imported modules, 44 local modules, 226 theorem reports.'
