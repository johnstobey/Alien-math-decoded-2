#!/usr/bin/env bash
set -euo pipefail
BASE=560f0a54011f058778d4e0d277cd3ca17152a5f9
cd "$(git rev-parse --show-toplevel)"
sha256sum -c SHA256SUMS
git merge-base --is-ancestor "$BASE" HEAD
for spec in \
  'IndependentDuodenary/StationGrammar.lean 6a03b450801122d2e558b0ce59a8f988e6c84cf8' \
  'IndependentDuodenary/AffineStations.lean 8e4ec3625302d45796668e9fbb4666646aa5a894' \
  'IndependentDuodenary/SourceKeyRepresentation.lean faea801fe63726d916b6775dc48a0bf8ea98567b' \
  'IndependentDuodenary/SourceKeys.lean 3df451241781aa6aba190cc3f3b5401013544e04'; do
  read -r path expected <<<"$spec"
  actual=$(git hash-object "$path")
  [[ "$actual" == "$expected" ]] || { echo "Source drift: $path" >&2; exit 1; }
done
[[ $(cat lean-toolchain) == leanprover/lean4:v4.14.0 ]]
mkdir -p verification/rjm-j01-results
python3 verification/check_rjm_j01.py | tee verification/rjm-j01-results/reference-receipt.json
log=verification/rjm-j01-results/lean-build.log
{
  git rev-parse HEAD
  lake env lean --version
  lake build IndependentDuodenary.OrientedFrame IndependentDuodenary.KeyMaskCodec IndependentDuodenary.GeometricAdmission
  lake env lean verification/RJMJ01Checks.lean
} 2>&1 | tee "$log"
if grep -Eiq 'sorryAx|declaration uses .sorry.' "$log"; then
  echo 'FAIL: placeholder proof or sorryAx detected' >&2; exit 1
fi
printf 'PASS: targeted Lean build and axiom-report gate\n' | tee verification/rjm-j01-results/status.txt
