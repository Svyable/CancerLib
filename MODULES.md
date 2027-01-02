<!-- SPDX-License-Identifier: CC0-1.0 -->
# Module registry

## CancerLib.PairedDetection

INDEPENDENTLY REPRODUCED. General mathematics only.
Svyable research program, 2027-01-01, AI-assisted. Native Lean formulation
of classical Fréchet overlap bounds, partially audited pairs, an exact
agreement consistency criterion and arbitrary binary completion.
See [specification](docs/paired-detection-spec.md) and Checks/PairedAudit.lean.
First intended client is oncology H001. No efficacy or priority claim.

Pin Lean 4.36.0, release 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Imports Init only. No Mathlib dependency needed here. Estate Mathlib pin
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 remains reserved.
Run `bash Checks/verify.sh` in the project root.
Independent clean builds, warning-fatal pass, axiom comparison, fresh
kernel replay and explicit enumerations including optimized Python.
No founding module outside this scope is certified by this check.

Certification for donor source SHA-256
`19502d28628474d622d3a4456857f813fbe43feb54396c437560382691b5ede1`
at [71fb35c](https://github.com/Svyable/CancerLib/commit/71fb35ccf3d11915cdea4bbfecfc80d3304dd53f).
[Exact push run 53103609305](https://github.com/Svyable/CancerLib/actions/runs/53103609305)
passed two builds with identical axiom output and fresh kernel replay.
All eight theorem audits use subsets of propext, Classical.choice and
Quot.sound. Python and python3 -O each checked 11,024 margin cases,
728,689 audit combinations and 11,024 agreement cases. The first local
draft used a transitivity projection unavailable in the minimal imports.
It was replaced by Nat.le_trans before publication.

This receipt covers the mathematics only. Biological conclusions, causal
adjustments and external adoption require separate evidence.

## CancerLib.Stratified

INDEPENDENTLY REPRODUCED. [Specification](docs/stratified.md).
Svyable program, AI-assisted native extension, 2027-01-01. Init only,
same Lean and estate pins. Client H001 asks what an unreported stratifier
can change when one group has zero hits. Seven public theorem audits.

Donor source SHA-256 b2f16bb1d3af3bc7f73d94106953bde87db09f5f6b59d3ab2ca770f672a85ac9
at [84752f3a](https://github.com/Svyable/CancerLib/commit/84752f3afa643c5c2444749775b51f23aef115db).
[Exact-head replay](https://github.com/Svyable/CancerLib/actions/runs/53107459014)
and [PR checks](https://github.com/Svyable/CancerLib/actions/runs/53107471598)
passed. The build and warning-fatal rebuild reported the same allowed
axioms for all 15 library theorems. Both Python modes checked 216
two-stratum margins and 13,797 allocations in addition to the paired
tests. The seven new statements are about arithmetic, not measured effects.

## CancerLib.FixedK • INDEPENDENTLY REPRODUCED

Native Svyable extension of CancerLib.Stratified at
45039408a3409952f0d70ce14946ebf3bd5e01c5 for the H001 sensitivity
analysis. Extends two-row attainment to every feasible fixed k ≥ 2
with positive comparison margins. See docs/fixed-k.md. Init only.
No new external dependency or adopted client is claimed.

AI-assisted native construction. [PR replay](https://github.com/Svyable/CancerLib/actions/runs/53111093515)
for head dacea04fecf488d4420505c2a6cedb826198788f and base
45039408a3409952f0d70ce14946ebf3bd5e01c5 passed both builds, the
18 named audits, fresh kernel replay and both Python modes (445
fixed-count margin checks). FixedK.lean SHA-256
b8077326e65cb2274fea25da597a9d0f91bfb7a34e619708905c312234d78ca3.
exchange has no axioms. fixed_min and fixed_max use propext and Quot.sound.
The separate local client removal run is inconclusive. No L4 credit.

## CancerLib.ReferenceCorrection

INDEPENDENTLY REPRODUCED on the exact reference-correction source at df06bdf6bb2c09b1a0872533e91439a90ff36b7a.
Exact joint corrected counts under a shared hypothetical reference-label flip budget; index labels fixed. All fixtures synthetic. No biological accuracy, efficacy, priority or adopted client claimed. Native Feasible and sharp are reused. The minimum number of flips, attained marginal endpoints, zero budget, and fixed-total cost are proved.
[Exact push](https://github.com/Svyable/CancerLib/actions/runs/53111641619) and [PR replay](https://github.com/Svyable/CancerLib/actions/runs/53112329264) passed two builds, twenty new named standard-only audits, fresh kernel replay, and matching exact Python controls. The FixedK registry entries are preserved in this integration; consult current exact-head CI for the merged suite.

## CancerLib.JointLabelLedger

INDEPENDENTLY REPRODUCED on the source at `8d9d23cfd434f68973339b0447070cae1b0fb41a`.
Exact signed integer conservation ledger over the four cyclic paired cells, with both label columns hypothetically mutable. For equal total counts the four-point median characterizes minimum absolute flow and the full interval of minimizing shifts. All tests synthetic; no record-level matching or scheduling theorem, biological accuracy, efficacy, priority or downstream adoption claimed. [Exact push replay](https://github.com/Svyable/CancerLib/actions/runs/53113264117) passed two clean builds, 31 new named standard-only audits, fresh native kernel replay and identical Python controls. Current integration preserves all earlier modules and audits; consult exact-head native CI.

## CancerLib.JointLabelSchedule

INDEPENDENTLY REPRODUCED, [merged-main exact replay](https://github.com/Svyable/CancerLib/actions/runs/53124555928). Constructive realization of the preceding exact signed ledger by safe aggregate integer-count transfers. All intermediate counts are nonnegative; every single-edge move has a unit-count refinement, and the exact median cost is attainable. No indexed-record bijection, patient-level evidence, observed diagnostic changes, biological claims, efficacy or priority claim. All controls synthetic. Native source candidate at `65b90fcae4e0f2812a48918172b2206e3243b493`; see the merged-main receipt above. AI-assisted extension, 2027-01-01.

## CancerLib.JointLabelParity

INDEPENDENTLY REPRODUCED, [merged-main exact replay](https://github.com/Svyable/CancerLib/actions/runs/53129200134): the exact min bit-edit count is the larger opposite-cell absolute change sum, giving a direct O(1) arithmetic equivalent of the signed cycle median schedule. All cases synthetic, no individual matching, biological accuracy, empirical claim or priority claim. 117 distinct permitted named targets, including 15 new, and two clean builds, fresh replays and 819,423 new exact circulation checks passed. AI-assisted, 2027-01-01.

## CancerLib.JointLabelDirectTransport

INDEPENDENTLY REPRODUCED, [merged-main exact replay](https://github.com/Svyable/CancerLib/actions/runs/53135515156): explicit two-by-two block coupling, maximal cross-parity matching followed by residual same-parity matching, then retained diagonal counts. A single full nonnegative aggregate transport attains both least changed-record count and least bit-edit cost. All data synthetic; no patient identification, empirical or priority claim. 138 distinct permitted audits on that merged main.

## CancerLib.ThreeLabelMargins

INDEPENDENTLY REPRODUCED, [merged-main exact replay](https://github.com/Svyable/CancerLib/actions/runs/53142089028). Sharp attainable triple, union and joint-miss cardinality intervals from singles and pairs; 155 distinct permitted named targets across root suite, including 17 new. All controls synthetic, no empirical or clinical conclusion.

## CancerLib.TwoStageAudit

Research candidate: weighted Pascal count relations, rejection and expected-size numerators, exact threshold/cap distinction, historical aggregate fixtures from Orden's published audit. No donor code, no clinical recommendation, no global optimality or priority claim. Exact-head native verification and fresh replay required.

## Mathlib tier — founding seed modules (`mathlib/`)

The three modules below live in the `mathlib/` subpackage at the
reserved estate Mathlib pin (Lean 4.36.0 / Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). They are a separate Lake
package from the root library: the root library is core-only, and its
`Checks/verify.sh` does not certify this tier ("No founding module
outside this scope is certified by this check" — each tier carries its
own check). This tier's check is `.github/workflows/mathlib.yml` plus
the audit at `mathlib/audit/Axioms.lean`.

### CancerLib.Recovery.MinimaxRecovery

CERTIFIED at the pin, Jan 1, 2027 (founding lane). The gain-and-noise
recovery model (`feasible`, `lo`, `hi`, `gap`); the feasible set is
exactly the interval `[lo, hi]` (`mem_feasible_iff`); the sharp
minimax theorem (`minimax_recovery`: error `gap a b C ε / 2`,
impossibility for every estimator by `minimax_lower`, attainment by
the midpoint estimator by `midpoint_attains`); the scalar-reduction
centerpiece (`gap_ambiguity_at_max`: the full gap is realised by two
scenarios at the maximum `x = C`); the diameter bound
(`diam_le_gap`); the panel corollary (`joint_feasible_le`).
Provenance: general core of Sven's FormalChem PR #5 (sharp
concentration recovery) and PR #9 (panel of instruments with hidden
failures; ambiguity gaps reproduced at the maximum concentration),
both merged into the Svyable/FormalChem research branch on
Dec 31, 2026. Extracted and re-proved abstractly; no chemistry is
asserted. Certification: build exit 0 with warnings as errors
(`-DwarningAsError=true`), zero `sorry`/`admit`/`native_decide`, all
8 headline declarations on exactly the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), fresh replay from clean state with
byte-identical axiom output; repo-native `lake build` exit 0 (2026
jobs; its log carries Mathlib's module-system import advisories for
legacy files, which do not fail the build and appear across the
estate's pin-era repositories). Source SHA-256
`4dbaf7e8beeaaef33e9890fbf872079aed12e9a26bdb3c56e4efcccdfb3a8250`.

### CancerLib.Identification.TwoMeasurement

CERTIFIED at the pin, Jan 1, 2027 (founding lane). One linear
measurement of two unknowns determines only the measured combination:
the fiber is an affine line (`fiber_translation`), with an explicit
one-parameter family of rival explanations
(`one_measurement_not_identified`). Two measurements with nonzero
determinant determine both unknowns (`two_measurements_unique`), with
the Cramer formulas giving the solution (`cramer_solution`); the
two-experiment form used by the chemistry clients is
`two_experiment_unique`. Provenance: abstract linear-algebra core of
the certified leaves CHEM-025 (`WarburgIdentification.lean`, leaf
SHA-256 `4894ee19…a8541`) and CHEM-041
(`DiffusivityCrossProtocol.lean`, leaf SHA-256 `9d084c82…a80e5445fd2`),
staged Dec 31, 2026. Chemistry stays in FormalChem; this module is
the reusable core, re-proved from scratch. Certification: build exit
0 with warnings as errors, zero `sorry`/`admit`/`native_decide`, all
5 headline declarations on exactly the standard axioms, fresh replay
from clean state with byte-identical axiom output; `lake build`
exit 0 as above. Source SHA-256
`77629190c1f06e21659e4f7632850265e2e5efaed608e47e67946ff7a968432c`.

### CancerLib.Resistance.TransitionSystem

CERTIFIED at the pin, Jan 1, 2027 (founding lane). Paths as lists of
visited states (`IsPathFrom`); reachability is path existence
(`reachable_iff_isPathFrom`); the node-deleted relation (`Avoids`);
bottleneck nodes (`IsBottleneck`); the **bottleneck theorem**
(`bottleneck_blocks`: if every path from `s` to the resistance set
`T` passes through `v` and `s ≠ v`, then no state of `T` is reachable
from `s` with `v` deleted) and its converse
(`bottleneck_of_not_reachable`); decidable reachability by Finset
iteration (`reachFinset`, `reachable_iff_mem_reachFinset`, with
`Decidable` instances for reachability and for `IsBottleneck`); a
worked five-state example (toy kinase-inhibitor escape graph:
`toy_reactivate_is_bottleneck`, `toy_gatekeeper_not_bottleneck`, both
by `decide`) — an illustrative example of the definitions, not data.
Provenance: native to CancerLib; no donor module. Method ancestry
(finite-state invariant certificates, Rule-30 genre) is recorded as
method, not dependency, in `LIBLIB.md`. Certification: build exit 0
with warnings as errors, zero `sorry`/`admit`/`native_decide`, all 7
headline declarations on the standard axioms or fewer
(`isPathFrom_append` and `reachable_iff_isPathFrom` on `propext`
alone; the rest on exactly the standard three), fresh replay from
clean state with byte-identical axiom output; `lake build` exit 0 as
above. Source SHA-256
`607acf6f6d50fba94001e1db56df0bd4c9eda942b3693e15197a0b239438f080`.

### CancerLib.Resistance.Containment

How long a tumour can be held at a tolerable size `K` when some of its
cells are resistant and all cells compete for room. Resistant cells
grow at a rate `g` of the total size, and treatment chooses that size.
If `g` falls with size, no treatment lasts longer than
`log (K / R₀) / g K`, and holding at `K` reaches it
(`isGreatest_duration`). If the size never falls below `L`, the
shortest time is an explicit integral (`isLeast_duration`), and killing
every cell that can be killed at once lasts no longer than that
(`TreatedCourse.duration_le_holdTime`). For Gompertz growth the two
times are `x / ρ` and `log (1 + x) / ρ` (`gompertz_longest`,
`gompertz_shortest`). If crowding speeds the resistant cells up,
holding is not best (`exists_longer_than_holding`). A formal proof of a
version of a theorem of Viossat and Noble (2021); credit and limits are
in `mathlib/docs/tumour-containment.md`. Checked by
`.github/workflows/tumour-containment.yml`: warnings as errors, ten
edited statements that have to fail, axioms of every declaration on
the standard three or fewer, and a replay from scratch. A statement
about the model, not medical advice.

### CancerLib.Trials (UnequalChances, TwoStageWorstCase, TwoStageDesigns)

Two-stage trials when patients have unequal response chances. For
independent trials in any number of blocks and a score of the block
counts, the extreme expected score for given block sums is reached
with every chance in a block equal to 0, 1 or one common value
(`exists_equal_inside`; Hoeffding 1956 is the one-block case).
`meanScore_le_of_worstTwo` turns this into a finite check in natural
numbers for two blocks. Applied to Simon's designs: stage averages at
most `p₀` never raise the level above the equal-chances value
(`meanScore_le_equal_9_17`, `meanScore_le_equal_10_29`,
`meanScore_le_equal_13_43`, and `measureReal_callsActive_lt` for
independent events in a probability space); an overall average of `p₀`
alone lets `3/13 12/43` exceed 6.7% (`exists_drift_above`); a random
stage one group brings it back to at most 5% (`randomOrder_le_13_43`).
Native to CancerLib, with credit in
`mathlib/docs/two-stage-unequal-chances.md`. Checked by
`.github/workflows/two-stage-unequal.yml`: warnings as errors, nine
edited statements that have to fail, axioms of every declaration on
the standard three or fewer, and a replay from scratch. A statement
about the model, not about any trial.

### Bridges/GrowthScans

What a series of scans can guarantee about growth, for volumes known
within a factor. The best guaranteed error of the growth rate is
exactly `2ε/T`, with `T` the time from the first to the last scan
(`isLeast_growthError`), and there is a matching exact forecast error
(`isLeast_forecastError`). With any convex prior knowledge, a weighted
sum of at most two scans is as good as any use of all of them
(`exists_two_scans`). It uses `WaveLib.Recovery.WeightedSum`, so it
stays outside the default build and adds no dependency. Credit and
limits are in `mathlib/Bridges/GrowthScans.md`. Checked by
`.github/workflows/growth-scans.yml`: warnings as errors, the donor's
theorems withdrawn and restored, ten edited statements that have to
fail, axioms of every declaration on the standard three or fewer, and
a replay from scratch. A statement about the model, not clinical
evidence.

### Bridges/BadScan

Growth from scans when up to `k` of them may be badly wrong and nothing
says which. With `2k + m + 1` scans the best guaranteed error of the
growth rate is exactly `2ε/L`, with `L` the shortest time that `m + 1`
scans in a row take (`isLeast_growthError`), so for evenly spaced scans
one bad scan costs two visits (`isLeast_growthError_evenly`). With
`2k + 1` scans or fewer there is no guarantee (`no_bound_of_few`), and
with a single possibly bad scan no weighted sum of the scans has a
finite one (`no_weighted_sum`). It uses `WaveLib.Recovery.BadReadings`
and `Bridges/GrowthScans`, and stays outside the default build. Credit
and limits are in `mathlib/Bridges/BadScan.md`. Checked by
`.github/workflows/bad-scan.yml`: warnings as errors, two of the
donor's theorems withdrawn and restored, nine edited statements that
have to fail, axioms of every declaration on the standard three or
fewer, and a replay from scratch. A statement about the model, not
clinical evidence.

### Bridges/DoubleReading

Two readers measure each lesion and a third one only where they differ by
more than `2ε`. With at most one mistake per lesion every reported
diameter is within `2ε` and a mistake costs at most one more reading
(`protocol_right`), and no adaptive plan with any finite guarantee needs
fewer (`protocol_best`). For a guarantee below `2ε` every lesion needs
three readings, even without a mistake (`three_readers_always`). With one
mistake on the whole scan the exact counts for `m` lesions are `2m + 1`
and `3m` (`isLeast_readings`, `isLeast_readings_tight`). A third reader
who only picks the nearer of the first two can be off by `3ε`
(`nearest_to_third_sharp`). It uses `WaveLib.Recovery.Repeat` and stays
outside the default build. Credit and limits are in
`mathlib/Bridges/DoubleReading.md`. Checked by
`.github/workflows/double-reading.yml`: warnings as errors, three of the
donor's theorems withdrawn and restored, twelve edited statements that
have to fail, axioms of every declaration on the standard three or
fewer, and a replay from scratch. A statement about the model, not
clinical evidence.

### Bridges/FilmDose

Film is calibrated with strips of known dose, although its curve is not
straight and only its steepness is bounded. A check that passes every
dose within `a` of the plan and fails every dose beyond `b` exists if and
only if each of the two doses halfway between has more than `2k` strips
near it, where `k` strips may be spoiled (`exists_check_iff`). So the
fewest strips are `2k + 1` or `2(2k + 1)` (`isLeast_strips_at_plan`,
`isLeast_strips_at_edges`), and with the example's numbers two do what
takes 24 for a measurement of any dose. It uses
`WaveLib.Recovery.Calibration` and stays outside the default build.
Credit and limits are in `mathlib/Bridges/FilmDose.md`. Checked by
`.github/workflows/film-dose.yml`: warnings as errors, four of the
donor's theorems withdrawn and restored, eleven edited statements that
have to fail, axioms of every declaration on the standard three or
fewer, and a replay from scratch. A statement about the model, not
clinical evidence.

### Measurement allocation and detection bounds — PROPOSED

No Lean claimed. `mathlib/docs/measurement-allocation.md` specifies
the planned module (Cantelli-type one-sided bounds with attaining
laws; design-matrix allocation) and names the running lanes it will
consume (the MathEconLib-ecosystem Cantelli formalization; Dot's
axis-design spine). PROPOSED in the program's label taxonomy.

