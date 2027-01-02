#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a WaveLib checkout, after `lake build +WaveLib.Recovery.Calibration`:
#   lake env bash /path/to/CancerLib/mathlib/Bridges/check-film.sh /path/to/CancerLib/mathlib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
cancer=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=3299e865ac5993bed726d67597d74ee98bd5945a
donor=WaveLib/Recovery/Calibration
bridge=$cancer/Bridges/FilmDose.lean
test "$(git rev-parse HEAD)" = "$donor_rev"
git diff --exit-code HEAD -- WaveLib lean-toolchain
cmp lean-toolchain "$cancer/lean-toolchain"
python3 -I - "$cancer/lake-manifest.json" "$(git -C .lake/packages/mathlib rev-parse HEAD)" <<'PY'
import json, sys
want = next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib")
assert want == sys.argv[2], (want, sys.argv[2])
print("MATHLIB=" + want)
PY
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r .lake/build/lib/lean/WaveLib "$out/lib/"
cp -r WaveLib "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "CANCERLIB=$(git -C "$cancer" rev-parse HEAD) BRIDGE=$(git hash-object "$bridge")"
echo "WAVELIB=$donor_rev DONOR=$(git hash-object $donor.lean)"
compile "$cancer/Bridges" FilmDose
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_common_readings two_mul_le_sub exists_hidden_inputs isLeast_standards; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R "$cancer/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, isLeast_calibration_error'
  rename isLeast_calibration_error
  compile "$cancer/Bridges" FilmDose
  echo '== donor restored'
  cp "$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile "$cancer/Bridges" FilmDose
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^def Checks/,/^$/s/b < |x - p| → ¬ V y z/b < |x - p| → V y z/'
  try '/^def Checks/,/^$/s/b < |x - p|/b ≤ |x - p|/'
  try '/^noncomputable def near/,/^$/s/- 2 \* (ε + ε)/- (ε + ε)/'
  try '/^theorem exists_check_iff/,/:= by/s/ (hmargin : 4 \* ε ≤ m \* (b - a))//'
  try '/^theorem exists_check_iff/,/:= by/s/ (hbp : b < p)//'
  try '/^theorem exists_check_iff/,/:= by/s/2 \* k + 1 ≤/2 * k ≤/'
  try '/^theorem exists_check_iff/,/:= by/s/p - (a + b) \/ 2/p/;/^theorem exists_check_iff/,/:= by/s/p + (a + b) \/ 2/p/'
  try '/^theorem isLeast_strips_at_plan/,/:= by/s/- 4 \* ε) (k/- 3 * ε) (k/'
  try '/^theorem isLeast_strips_at_edges/,/:= by/s/(2 \* (2 \* k + 1))/(2 * k + 1)/'
  try '/^theorem strips_for_check/,/:=$/s/(2 \* (2 \* k + 1))/(2 * k + 1)/'
  try '/^theorem strips_for_any_dose/,/:= by/s/(24 \*/(23 */'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:noncomputable )?(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 8, (len(names), names)
names = ["CancerLib.FilmDose." + n for n in names]
names += ["WaveLib.Recovery." + n for n in (
    "exists_common_readings", "two_mul_le_sub", "exists_hidden_inputs", "isLeast_standards")]
audit = folder / "FilmDoseAudit.lean"
audit.write_text("import FilmDose\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  echo 'Replaying the bridge and all its imports from scratch'
  leanchecker --verbose --fresh FilmDose > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
