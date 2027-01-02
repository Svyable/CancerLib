#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a WaveLib checkout, after `lake build +WaveLib.Recovery.BadReadings`:
#   lake env bash /path/to/CancerLib/mathlib/Bridges/check-badscan.sh /path/to/CancerLib/mathlib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
cancer=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=7298e37e0463131d4f7b8f6472e0bb40119eee1f
donor=WaveLib/Recovery/BadReadings
bridge=$cancer/Bridges/BadScan.lean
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
compile "$cancer/Bridges" GrowthScans
compile "$cancer/Bridges" BadScan
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_recoversDespite_iff_pairs abs_const_sub_le; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R "$cancer/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, exists_recoversDespite_iff_weighted'
  rename exists_recoversDespite_iff_weighted
  compile "$cancer/Bridges" BadScan
  echo '== donor restored'
  cp "$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile "$cancer/Bridges" BadScan
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem exists_kept_pair/s/#S ≤ 2 \* k/#S ≤ 2 * k + 1/'
  try '/^theorem isLeast_growthError /,/:= by/s/ (ht : Monotone t)//'
  try '/^theorem isLeast_growthError /,/:= by/s/ (hL : t i₀ < t j₀)//'
  try '/^theorem isLeast_growthError /,/:= by/s|(2 \* ε / (t j₀ - t i₀)) := by|(ε / (t j₀ - t i₀)) := by|'
  try '/^theorem isLeast_growthError_evenly/,/:= by/s/ (hm : 1 ≤ m)//'
  try '/^theorem isLeast_growthError_evenly/,/:= by/s|(2 \* ε / (m \* d))|(2 * ε / ((m + 1) * d))|'
  try '/^theorem no_bound_of_few/s/n ≤ 2 \* k + 1/n ≤ 2 * k + 2/'
  try '/^theorem no_bound_of_few/s/ (hε : 0 ≤ ε)//'
  try '/^theorem no_weighted_sum/s/ (hk : 1 ≤ k)//'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:@\[simp\] )?(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 5, (len(names), names)
names = ["CancerLib.BadScan." + n for n in names]
names += ["WaveLib.Recovery." + n for n in (
    "exists_recoversDespite_iff_pairs", "abs_const_sub_le")]
audit = folder / "BadScanAudit.lean"
audit.write_text("import BadScan\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh BadScan > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
