#!/usr/bin/env bash
# Run in Bash from the extracted Lean project.
set -euo pipefail
cd "$(dirname "$0")"
lake env lean --version
lake build
auditDir=$(mktemp -d)
trap 'rm -f "$auditDir/audit.log" "$auditDir/proof.ndjson" && rmdir "$auditDir"' EXIT
lake env lean Audit.lean | tee "$auditDir/audit.log"
targets=()
while read -r directive kind name; do
  if [[ "$directive $kind" == '#print axioms' ]]; then
    grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$auditDir/audit.log" || {
      echo "Unexpected or missing axiom list for $name" >&2
      exit 1
    }
    targets+=("$name")
  fi
done < Audit.lean
test "${#targets[@]}" -eq 100
echo "Checked the axiom lists of ${#targets[@]} declarations."
echo 'Exporting these declarations and their dependencies for kernel replay.'
lake env leanexport Lee -- "${targets[@]}" > "$auditDir/proof.ndjson"
test -s "$auditDir/proof.ndjson"
lake env leanchecker --from-export "$auditDir/proof.ndjson"
echo 'Kernel replay completed for the audited declarations and their dependencies.'
if [[ ${1:-} == "--extended" ]]; then
  lake env leanchecker-paranoid --from-export "$auditDir/proof.ndjson"
  lake env lean4lean --import "$auditDir/proof.ndjson"
  echo 'Both additional checks completed.'
fi
if [[ -n ${LEE_SAVE_EXPORT:-} ]]; then
  # Use an unoccupied destination to preserve any earlier exports.
  (set -o noclobber; cat "$auditDir/proof.ndjson" > "$LEE_SAVE_EXPORT")
fi
