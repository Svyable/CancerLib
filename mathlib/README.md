<!-- SPDX-License-Identifier: CC0-1.0 -->
# CancerLib — Mathlib tier (founding seed modules)

This subpackage holds the three founding seed modules of CancerLib,
`Resistance.Containment` and the `Trials` modules at
the estate Mathlib pin (Lean v4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) — the pin the root library
reserves in its module registry. It is a separate Lake package from
the root library on purpose: the root library is core-only
(`import Init`, no Mathlib) with its own fast kernel-replay check
(`Checks/verify.sh`), and this tier must not entangle that build.

## Modules

| Module | Content |
| --- | --- |
| `CancerLib.Recovery.MinimaxRecovery` | Sharp minimax error for recovery under gain uncertainty and bounded noise; the worst ambiguity gap is attained at the maximum (scalar reduction); midpoint estimator attains the bound; panel corollary. General core of Sven's FormalChem PR #5/#9 results (Dec 31, 2026). |
| `CancerLib.Identification.TwoMeasurement` | One linear measurement of two unknowns determines only one combination (fiber = a line; explicit non-identifiability family); two independent measurements determine both (Cramer). Abstract core of the certified CHEM-025 / CHEM-041 leaves. |
| `CancerLib.Resistance.TransitionSystem` | Finite resistance transition systems; the bottleneck theorem (blocking a bottleneck blocks all escape) and its converse; decidable reachability and bottleneck check; a worked five-state example (illustrative, not data). Native to CancerLib. |
| `CancerLib.Resistance.Containment` | How long a tumour can be held at a tolerable size before resistant cells fill it: the longest and the shortest time over all treatments, exactly, and the two times for Gompertz growth. See `docs/tumour-containment.md`. |
| `CancerLib.Trials.UnequalChances` | Independent trials in blocks with unequal chances: for given block sums, the worst case of any score of the success counts uses only `0`, `1` and one common chance per block (Hoeffding 1956 for one block). |
| `CancerLib.Trials.TwoStageWorstCase` | A finite natural-number check that bounds the error level of a two-stage trial for all unequal response chances with given stage averages. |
| `CancerLib.Trials.TwoStageDesigns` | Three designs checked: the 5% level holds if each stage has the planned average, can fail if only the overall average is right, and holds again when stage one is a random group. See `docs/two-stage-unequal-chances.md`. |

Four bridges use another library and stay outside the default build:

| Bridge | Content |
| --- | --- |
| `Bridges/GrowthScans.lean` | The best guaranteed growth rate and forecast from a series of scans, exactly; only the first and the last scan matter, and with any convex prior knowledge at most two scans do. Uses `WaveLib.Recovery.WeightedSum`. See `Bridges/GrowthScans.md`. |
| `Bridges/BadScan.lean` | The same when up to k scans may show anything: with 2k + m + 1 scans the best growth rate error is exactly 2ε over the shortest time that m + 1 scans in a row take, and no weighted sum has a finite guarantee. Uses `WaveLib.Recovery.BadReadings`. See `Bridges/BadScan.md`. |
| `Bridges/DoubleReading.lean` | Two readers per lesion and a third where they differ by more than 2ε: every report is within 2ε with the fewest possible readings, and anything better than 2ε takes three readings of every lesion. Uses `WaveLib.Recovery.Repeat`. See `Bridges/DoubleReading.md`. |
| `Bridges/FilmDose.lean` | A film check of one planned dose needs calibration strips only at the two doses halfway between passing and failing: 2k + 1 or 2(2k + 1) in all when k may be spoiled. Uses `WaveLib.Recovery.Calibration`. See `Bridges/FilmDose.md`. |

Per-module provenance and certification records are in the root
`MODULES.md`; proposed cross-library receipt edges are in the root
`LIBLIB.md` (L1 / PROPOSED only).

## Certification

Every module is certified at the estate standard at the pin: build
exit 0 with warnings as errors, zero `sorry`/`admit`/`native_decide`,
`#print axioms` for every headline declaration showing exactly the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or fewer
(`audit/Axioms.lean`), and a fresh replay from clean state reproducing
the build with byte-identical axiom output.

## Building

```sh
cd mathlib
lake exe cache get   # fetch the pinned Mathlib cache
lake build
lake env lean audit/Axioms.lean
```

Code (Lean sources): 0BSD — see `../LICENSE`. Documentation: CC0 1.0 —
see `../CC0-DOCUMENTATION.md`.
