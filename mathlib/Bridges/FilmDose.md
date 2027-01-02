# How many calibration strips a film dose check needs

Before a radiotherapy plan is delivered, a film can check the dose at a point. Film darkens with dose along a curve that is not straight and differs between batches, so strips of the same film get known doses first. `FilmDose.lean` says where those strips have to go for a pass or fail check, and how many are enough. Prepared with Claude assistance.

It uses `WaveLib.Recovery.Calibration`. CancerLib's default build gets no new dependency.

## Statement

The darkening rises by at least m and at most M per gray, and nothing else is known about its shape. Every strip, and the film from the plan, is read within ε. Up to k strips may be spoiled, and nothing says which ones. The planned dose is p. The check has to pass every dose within a of p and to fail every dose more than b from it.

* `exists_check_iff`. **Only two doses matter**, the ones halfway between passing and failing, p − (a + b)/2 and p + (a + b)/2. If 4ε ≤ m(b − a), a check exists if and only if each of them has at least 2k + 1 strips within ((M + m)(b − a)/2 − 4ε)/(M − m). Strips elsewhere do not help, however many.
* `isLeast_strips_at_plan`. If the planned dose is that close to both, 2k + 1 strips at the planned dose are enough, and nobody needs fewer.
* `isLeast_strips_at_edges`. Otherwise it takes exactly 2(2k + 1), half of them at each of the two doses. Strips at the planned dose alone are then not enough.
* `strips_for_check`, `strips_for_any_dose`. The worked example below.

## Worked example

Darkening in hundredths of a unit, rising by 4 to 10 per gray and read within 0.1. The plan is 2 gray. Pass within 0.1 gray, fail beyond 0.3 gray.

Two strips are enough, at 1.8 and 2.2 gray, and one is not. Six are needed if one may be spoiled, three at each dose. To measure any dose up to 8 gray within 0.1 gray takes 24 strips, or 72 if one may be spoiled.

## Limits

* These are statements about a model with worst-case errors. They are not clinical evidence or advice, and the example's numbers are made up.
* m, M, ε and k are numbers that the user assumes. Real reading errors are random, and the curve of a batch is usually known better than by two slopes. With a trusted formula for the curve, fewer strips can do.
* Strips are taken to have exactly the dose they were given. An error in that dose counts as a reading error of up to M times as much.
* If 4ε > m(b − a), this theorem says nothing.
* A film shows doses over an area. This is about one point.

## Sources

On calibrating film see H. Bouchard et al. (2009), https://pubmed.ncbi.nlm.nih.gov/19610282/, who recommend at least 12 doses to fit the whole curve. On choosing the calibration doses for a given formula of the curve see J. López-Fidalgo and M. Amo-Salas, https://arxiv.org/abs/2003.05510. `WaveLib/Recovery/Calibration.lean` names the sources on calibration in general. We did not find this condition for a pass or fail check in our search; that is not a claim that it is new.

## Reproduction

```sh
python3 -I mathlib/Bridges/check-film.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout 3299e865ac5993bed726d67597d74ee98bd5945a
lake update
lake exe cache get
lake build +WaveLib.Recovery.Calibration
lake env bash ../mathlib/Bridges/check-film.sh ../mathlib
```

The script compiles the bridge with warnings as errors, withdraws each of four donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks eleven statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel.
