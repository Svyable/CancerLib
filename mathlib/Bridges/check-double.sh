#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a WaveLib checkout, after `lake build +WaveLib.Recovery.Repeat`:
#   lake env bash /path/to/CancerLib/mathlib/Bridges/check-double.sh /path/to/CancerLib/mathlib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
cancer=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=427e22b756d1935ea8549e0308f5fc3627da861a
donor=WaveLib/Recovery/Repeat
bridge=$cancer/Bridges/DoubleReading.lean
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
compile "$cancer/Bridges" DoubleReading
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_reads_ge two_mul_add_one_le_reads isLeast_total; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R "$cancer/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, two_mul_add_one_le_of_fixed'
  rename two_mul_add_one_le_of_fixed
  compile "$cancer/Bridges" DoubleReading
  echo '== donor restored'
  cp "$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile "$cancer/Bridges" DoubleReading
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem can_agree_iff/s/≤ 2 \* ε := by/≤ ε := by/'
  try '/^theorem abs_mean_sub_le/,/:= by/s/- x| ≤ 2 \* ε := by/- x| ≤ ε := by/'
  try '/^theorem nearest_to_third /,/:= by/s/ (hab : |a - c| ≤ |b - c|)//'
  try '/^theorem nearest_to_third /,/:= by/s/- x| ≤ 3 \* ε := by/- x| ≤ 2 * ε := by/'
  try '/^theorem nearest_to_third_sharp/,/:= by/s/= 3 \* ε := by/= 4 * ε := by/'
  try '/^def protocol/,/^theorem/s/if |a - b| ≤ 2 \* ε then/if |a - b| ≤ 3 * ε then/'
  try '/^theorem protocol_right/,/:=$/s/ (hb : b i ≤ 1) :/ :/'
  try '/^theorem protocol_best/,/:= by/s/2 + b i ≤ n i/3 + b i ≤ n i/'
  try '/^theorem three_readers_always/,/:= by/s/C < 2 \* ε/C ≤ 2 * ε/'
  try '/^theorem isLeast_readings /,/:= by/s/(2 \* Fintype.card ι + 1)/(2 * Fintype.card ι)/'
  try '/^theorem isLeast_readings_tight/,/:= by/s/(3 \* Fintype.card ι)/(2 * Fintype.card ι + 1)/'
  try '/^theorem partial_response_of_reports/,/:= by/s/+ Fintype.card ι \* C ≤ 7/≤ 7/'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 15, (len(names), names)
names = ["CancerLib.DoubleReading." + n for n in names]
names += ["WaveLib.Recovery." + n for n in (
    "exists_reads_ge", "two_mul_add_one_le_reads", "tolerance_le", "isLeast_total", "isLeast_total_tight")]
audit = folder / "DoubleReadingAudit.lean"
audit.write_text("import DoubleReading\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh DoubleReading > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
