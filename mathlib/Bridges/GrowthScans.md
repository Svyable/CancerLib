# What a series of scans can guarantee about growth

A lesion is scanned several times. Each volume is measured within a known factor, and the question is how fast the lesion grows, or how large it will be in some months. `GrowthScans.lean` says exactly how well the scans can answer, whatever way of fitting is used. Prepared with Claude assistance.

It uses the theorem in `WaveLib.Recovery.WeightedSum` that for linear readings with bounded errors a weighted sum is as good as any procedure. CancerLib's default build gets no new dependency.

## Statement

The lesion grows exponentially, so the logarithm of its volume is v + g·t on day t. A scan reads that logarithm within ε. If volumes are measured within a factor ρ, then ε = log ρ.

* `isLeast_growthError`. The best guaranteed error of the growth rate g is **exactly 2ε/T**, where T is the time between the first and the last scan. The scans in between do not improve it.
* `isLeast_forecastError`. The best guaranteed error of the logarithm of the volume on a day s after the last scan is exactly ε(1 + 2(s − last)/T).
* `exists_two_scans`. Suppose something is known beforehand, such as limits on size and growth rate. For every convex set of such knowledge and every linear quantity, a weighted sum of **at most two scans** plus a constant has the same guarantee as the best use of all of them. The scans may have different errors.
* `exists_scans_of_model`. If the growth curve has p unknown coefficients, at most p scans are enough.
* `growing_looks_stable_iff`, `doubling_looks_stable_iff`. A growing lesion and a stable one can give the same scans, whatever their number, **if and only if** the lesion has grown at most ρ⁴-fold between the first and the last scan.

## Worked example

Volumes are measured within a quarter, so ρ = 1.25 and ρ⁴ ≈ 2.44. A lesion that doubles every 400 days grows 2.38-fold in 500 days and 2.46-fold in 520 days. So a 500-day series can show the same volumes for it as for a stable lesion, with two scans or with twenty. A 520-day series cannot (`quarter_and_400_days`).

## Limits

* These are statements about a model with worst-case errors. They are not clinical evidence or advice, and the example's numbers are made up.
* Errors that are random and independent partly cancel, and then scans in between do help. The result is about errors that may all lean the wrong way, such as a reader's or a scanner's bias that changes between visits.
* A lesion that speeds up or slows down is outside the two-coefficient model. `exists_scans_of_model` covers curves that are linear in their coefficients.
* "At most two scans" holds for the guarantee. Which two, and with which weights, depends on the prior knowledge. Extra scans also help to find a scan that is badly wrong, which is not allowed here.

## Sources

The general theorem is classical: S. A. Smolyak (1965), C. A. Micchelli and T. J. Rivlin (1977), A. G. Sukharev (1986). The sources are named in `WaveLib/Recovery/WeightedSum.lean`. The bound for the slope of a line from readings with bounded errors is elementary. What the file adds is the exact statement for growth, checked in Lean.

## Reproduction

```sh
python3 -I mathlib/Bridges/check-growth.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout 76dd6d9e6018e595215b8728fc25c76d7235b002
lake update
lake exe cache get
lake build +WaveLib.Recovery.WeightedSum
lake env bash ../mathlib/Bridges/check-growth.sh ../mathlib
```

The script compiles the bridge with warnings as errors, withdraws each of three donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks ten statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control does not use the theorem: it intersects the strips that the scans leave for a difference between two lesions.
