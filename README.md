<!-- SPDX-License-Identifier: CC0-1.0 -->
# CancerLib

**Reusable mathematics for cancer-resistance research, formalized in
Lean 4** — the mathematics layer of the Svyable computational
oncology program. CancerLib certifies the quantitative and logical
facts that resistance research reuses: when a measurement determines a
quantity and when it provably cannot, what the sharp worst-case
recovery error of an instrument is, and when a single intervention
point provably blocks every escape route to resistance.

CancerLib certifies *mathematics*. It makes no biological, clinical,
or therapeutic claims; the toy systems in it are illustrative examples
of the definitions, not data.

## CancerLib 82

The [open molecular registry](registry/README.md) pairs 82 public NCI
brand and generic names and checks two published trial comparisons.
This separate data project includes no private structures. Read the
[draft founding charter](docs/founding-charter.md) and release rules
before contributing. Never submit confidential material to GitHub.

## Two tiers

**Root library (core-only).** Modules directly under `CancerLib/`
(`PairedDetection`, `Stratified`, `FixedK`, `ReferenceCorrection`,
`JointLabelLedger`, `JointLabelSchedule`) import `Init` only — no
Mathlib — and are verified by `bash Checks/verify.sh` (clean builds in
normal and warning-fatal modes, axiom comparison, fresh kernel replay,
explicit enumeration controls). See `MODULES.md` for their records.

**Mathlib tier (`mathlib/`).** A separate Lake package at the estate
Mathlib pin (Lean v4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) — the pin the root library
reserves — holding the founding seed modules, `Resistance.Containment` and the
`Trials` modules:

| Module | Content | Provenance |
| --- | --- | --- |
| `CancerLib.Recovery.MinimaxRecovery` | Sharp minimax recovery under gain uncertainty and bounded noise; scalar reduction at the maximum; panel corollary. | General core of Sven's FormalChem PR #5/#9 (Dec 31, 2026). |
| `CancerLib.Identification.TwoMeasurement` | One measurement determines one combination (fiber = a line); two independent measurements identify both (Cramer). | Abstract core of certified leaves CHEM-025 / CHEM-041. |
| `CancerLib.Resistance.TransitionSystem` | Bottleneck theorem for finite resistance transition systems; decidable reachability and bottleneck check; worked five-state example. | Native to CancerLib. |
| `CancerLib.Resistance.Containment` | How long a tumour can be held at a tolerable size before resistant cells fill it: the longest and the shortest time over all treatments, exactly, and the two times for Gompertz growth. | Viossat and Noble 2021; Alvarez and Viossat 2024; `mathlib/docs/tumour-containment.md`. |
| `CancerLib.Trials.*` (three modules) | Error level of a two-stage trial when patients have unequal response chances: which averages keep it at 5% and which do not. | Hoeffding 1956; Simon 1989; `mathlib/docs/two-stage-unequal-chances.md`. |
| `mathlib/Bridges/GrowthScans.lean` | Best guaranteed growth rate and forecast from a few tumour volume scans with bounded error, and when a growing tumour can look stable. | Uses WaveLib's measurement theorem; `mathlib/Bridges/GrowthScans.md`. |
| `mathlib/Bridges/BadScan.lean` | The same when some of the scans may be badly wrong and nothing says which: one such scan costs two visits, and no fitted line has a finite guarantee. | Uses WaveLib's theorem on bad readings; `mathlib/Bridges/BadScan.md`. |
| `mathlib/Bridges/DoubleReading.lean` | Two readers per lesion and a third only where they disagree: what this guarantees, that no other way of reading needs fewer readings, and when three readings are needed for every lesion. | Uses WaveLib's theorem on repeated readings; `mathlib/Bridges/DoubleReading.md`. |
| `mathlib/Bridges/FilmDose.lean` | Where calibration strips have to go so that a film can check one planned dose, how many are enough, and how many more it takes to measure any dose. | Uses WaveLib's theorem on calibrating an instrument with an unknown curve; `mathlib/Bridges/FilmDose.md`. |

Build and certification for this tier: `mathlib/README.md`. Its
records are appended in `MODULES.md`; its proposed receipt edges are
in `LIBLIB.md` at L1 / PROPOSED only.

**PROPOSED (no Lean claimed):** measurement allocation and detection
bounds — Cantelli-type bounds and design theory — are specified in
`mathlib/docs/measurement-allocation.md`, pointing at the running
Cantelli lane and Dot's axis-design spine rather than duplicating
them.

## The bottleneck theorem

For a step relation `R` on states `V`, a resistance set `T : Finset V`,
and states `s, v` with `s ≠ v`:

> If every path from `s` to a state of `T` passes through `v`
> (`IsBottleneck R T v s`), then no state of `T` is reachable from `s`
> in the system with `v` deleted
> (`¬ Relation.ReflTransGen (Avoids R v) s t` for all `t ∈ T`).

The converse also holds, so a bottleneck is *exactly* a single point
whose removal disconnects the start state from resistance — and the
property is decidable, so for any concrete finite system the question
"is this node a bottleneck?" is settled by computation against the
kernel-checked definitions. (`mathlib/`, `TransitionSystem`.)

## First client

CancerLib's first client is the Svyable computational oncology program
(evidence-ranked hypotheses and computational lead candidates for
overcoming drug resistance; the `anticancer-molecules-82` repository,
its mechanism survey, and its benchmark).

## Label taxonomy

Every claim associated with this library carries exactly one label:

- **PROPOSED** — stated, not yet formalized or proved.
- **COMPUTATIONAL** — established by a computation or a model, not by
  experiment.
- **INDEPENDENTLY REPRODUCED** — re-derived or re-checked by an
  independent route (for Lean modules: fresh replay at the pin).
- **EXPERIMENTALLY VALIDATED** — supported by wet-lab experiment.
  *Nothing in this library is, or could be, in this tier:* the library
  proves mathematics, and its theorems are labeled by their proof
  status, never by biological evidence.

## Licenses

Code (Lean and registry Python sources): 0BSD — see `LICENSE`.
Documentation and data: CC0 1.0 dedication — see
`CC0-DOCUMENTATION.md`.
