# Growth from scans when some of them are badly wrong

Now and then a scan in a series is worthless: another lesion was measured, a unit was mixed up, a patient was swapped. `BadScan.lean` says exactly what a series still guarantees about growth when up to k of its scans may be like that and nothing says which. Prepared with Claude assistance.

It uses `WaveLib.Recovery.BadReadings` and builds on `GrowthScans.lean`. CancerLib's default build gets no new dependency.

## Statement

The logarithm of the volume is v + g·t on day t. A good scan reads it within ε. A bad one may show anything.

* `isLeast_growthError`. With 2k + m + 1 scans the best guaranteed error of the growth rate g is **exactly 2ε/L**, where L is the shortest time that m + 1 scans in a row take.
* `isLeast_growthError_evenly`. For evenly spaced scans this is what a series without bad scans gives with 2k visits fewer. **One scan that may be bad costs two visits.**
* `no_bound_of_few`. With 2k + 1 scans or fewer there is no guarantee at all. So three scans cannot survive one bad scan, and four can.
* `no_weighted_sum`. If a single scan may be bad, **no weighted sum of the scans has a finite guarantee**, however many scans there are. The slope of a fitted line is such a sum.

The last point is the change from `GrowthScans.lean`. There every scan is within its error bound, and a weighted sum of two scans is as good as any procedure.

## Worked example

Volumes are measured within a quarter, so ε = log 1.25 ≈ 0.223, and a scan is taken every 90 days. Five good scans span 360 days and give the growth rate within 2ε/360. If one of five scans may be bad, the guarantee is 2ε/180, the one that three good scans give. Two more visits bring it back.

## A procedure that attains the bound

Leave out each set of k scans in turn. Keep the growth rates of all lines that pass through the error bars of the other scans. Answer with the middle between the smallest and the largest. The Python control does exactly this, and its worst error equals the formula.

## Limits

* These are statements about a model with worst-case errors. They are not clinical evidence or advice, and the example's numbers are made up.
* k is a number that the reader assumes. The data cannot prove that no more scans are bad.
* A lesion whose growth changes looks like a series with bad scans. The model has constant exponential growth.
* If it is known which scan is bad, leaving it out costs one visit and not two.

## Sources

That unknown errors cost twice as much as known gaps is the usual rule of coding theory. For linear readings it is in E. J. Candès and T. Tao (2005) and H. Fawzi, P. Tabuada and S. Diggavi (2014). The sources are named in `WaveLib/Recovery/BadReadings.lean`. Fits that resist outliers are an old subject. A. F. Siegel, *Robust regression using repeated medians*, Biometrika 69 (1982), is one that survives nearly half of the points being bad. What this file adds is the exact guarantee for growth, checked in Lean.

## Reproduction

```sh
python3 -I mathlib/Bridges/check-badscan.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout 7298e37e0463131d4f7b8f6472e0bb40119eee1f
lake update
lake exe cache get
lake build +WaveLib.Recovery.BadReadings
lake env bash ../mathlib/Bridges/check-badscan.sh ../mathlib
```

The script compiles both bridges with warnings as errors, withdraws each of two donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks nine statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel.
