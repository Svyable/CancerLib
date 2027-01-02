#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From `mathlib/`, after `lake build`:
#   lake env bash checks/tumour-containment.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
file=CancerLib/Resistance/Containment.lean
echo "CANCERLIB=$(git rev-parse HEAD) FILE=$(git hash-object $file)"

if [ "$part" != fresh-replay ]; then
  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" $file > "$out/Edited.lean"
    if cmp -s $file "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  # The same command has to accept the unedited file first.
  lean -R . -DautoImplicit=false -DwarningAsError=true $file
  echo 'The unedited file passes'
  try '/^theorem TreatedCourse.rate_le/,/:= by/s/(hg : AntitoneOn g (Ioc 0 K))/(hg : MonotoneOn g (Ioc 0 K))/'
  try '/^theorem TreatedCourse.duration_le /,/:= by/s|log (K / R₀) / g K := by|log (K / R₀) / (2 * g K) := by|'
  try '/^theorem treatedCourse_hold/,/where/s/ (hR : R₀ ≤ K)//'
  try '/^structure TreatedCourse/,/^$/s/N t ≤ K/N t ≤ N t/'
  try '/^structure TreatedCourse/,/^$/s/R t ≤ N t/R t ≤ R t/'
  try '/^theorem TreatedCourse.holdTime_le/,/:= by/s/L ≤ N t) {t/N t ≤ L) {t/'
  try '/^theorem TreatedCourse.duration_le_holdTime/,/:= by/s/max L (R t)) : T/K) : T/'
  try '/^theorem holdTime_eq_add/,/:= by/s/ (hRL : R₀ ≤ L)//'
  try '/^theorem exists_longer_than_holding/,/:= by/s|/ 2 < 1 / 2 := by|/ 2 < 1 / 3 := by|'
  try '/^theorem gompertz_example/,/:= by/s|(log 5 / ρ) ∧|(log 4 / ρ) ∧|'

  python3 -I - "$out" $file <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:noncomputable )?(?:theorem|def|structure) ([\w.₀]+)", src, re.M)
assert len(names) == len(set(names)) == 36, (len(names), names)
names = ["CancerLib.Resistance." + n for n in names]
audit = folder / "ContainmentAudit.lean"
audit.write_text("import CancerLib.Resistance.Containment\n" + "".join(f"#print axioms {n}\n" for n in names))
log = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)], text=True)
print(log)
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert {n for n, _ in rows} == set(names)
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the module and all its imports from scratch'
  leanchecker --verbose --fresh CancerLib.Resistance.Containment > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
