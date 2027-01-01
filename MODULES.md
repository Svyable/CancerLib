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

Research candidate, not yet certified: explicit two-by-two block coupling, maximal cross-parity matching followed by residual same-parity matching, then retained diagonal counts. A single full nonnegative aggregate transport attains both least changed-record count and least bit-edit cost. All data synthetic; no patient identification, empirical or priority claim. Exact candidate CI and independent replay required.
