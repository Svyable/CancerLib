<!-- SPDX-License-Identifier: CC0-1.0 -->
# Planned dependency receipts

PROPOSED · L1 reference only. Oncology H001 in Svyable/anticancer-molecules-82
is the intended client of CancerLib.PairedDetection. The staged consumers
orchard, paired and incompatible respectively cite completion_sharp, sharp
and report_iff. No published client pin, adoption or removal credit claimed.
Record immutable donor and client commits before any dependency upgrade.

PROPOSED · L1. CancerLib.Stratified.pooled, lower_witness and
upper_witness are cited by the staged Oncology.H001 envelope, low and
high declarations. No public client pin or removal credit.

## Mathlib tier — founding seed modules (`mathlib/`)

The edges below are **L1 / PROPOSED only**: a CancerLib Mathlib-tier
module *references and re-proves* the general core of a source asset.
No removal test has been run on any of these edges, and nothing here
claims L2–L5 status. An edge is promoted only by the LibLib receipt
process (an unchanged consumer failing when the isolated donor is
removed, and passing when restored), run as its own lane.

PROPOSED · L1 (edge E1). Consumer: `CancerLib.Recovery.MinimaxRecovery`
(`minimax_recovery`, `gap_ambiguity_at_max`, `midpoint_attains`,
`joint_feasible_le`). Donors: Sven's FormalChem PR #5 (sharp
concentration recovery, exact minimax error
`E* = ½·min(C, ((b−a)C + 2ε)/b)` for uncertain gain and bounded noise)
and PR #9 (panel extension; every feasible ambiguity gap reproduced at
the maximum concentration), both merged into the Svyable/FormalChem
research branch on Dec 31, 2026. Kind: proposed transfer (general core
extracted and re-proved at the estate pin in CancerLib; the FormalChem
statements are the chemistry-instantiated originals).

PROPOSED · L1 (edge E2). Consumer:
`CancerLib.Identification.TwoMeasurement` (`fiber_translation`,
`one_measurement_not_identified`, `two_measurements_unique`,
`cramer_solution`, `two_experiment_unique`). Donors: the certified
leaves CHEM-025 (`FormalChem.Electrochemistry.WarburgIdentification`,
leaf SHA-256 `4894ee19…a8541`) and CHEM-041
(`FormalChem.Electrochemistry.DiffusivityCrossProtocol`, leaf SHA-256
`9d084c82…a80e5445fd2`), staged Dec 31, 2026. Kind: proposed transfer
(abstract linear-algebra core extracted and re-proved; the leaves'
chemistry remains in FormalChem as the documented client).

Edge E3 (no edge). Consumer:
`CancerLib.Resistance.TransitionSystem` (`bottleneck_blocks`,
`bottleneck_of_not_reachable`, `reachable_iff_mem_reachFinset`).
Donor: none — native to CancerLib. Its method ancestry (finite-state
invariant certificates in the style of the estate's Rule 30 work) is
a *method* reference, not a dependency, recorded here only so nobody
later mistakes it for one.

PROPOSED · L1, prospective (edge E4). Consumer:
`mathlib/docs/measurement-allocation.md` (docs only, PROPOSED).
Prospective donors: the Cantelli module in progress in the
MathEconLib ecosystem, and the FormalChem design-matrix packet (Dot's
axis-design spine). No consumption has occurred; the page points at
the lanes rather than duplicating them.
