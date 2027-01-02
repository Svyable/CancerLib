<!-- SPDX-License-Identifier: CC0-1.0 -->
# Two-stage trials when patients have unequal response chances

Modules `CancerLib.Trials.UnequalChances`, `CancerLib.Trials.TwoStageWorstCase` and
`CancerLib.Trials.TwoStageDesigns`.

A single-arm two-stage design written `r₁/n₁ r/n` treats `n₁` patients, goes on to `n` if more than
`r₁` respond, and calls the drug active if more than `r` respond in all. Its 5% error level is
computed as if every patient responds with the same chance `p₀`. Here patients respond
independently, each with a chance of their own, and only an average is known.

| What is known | Design `3/13 12/43`, `p₀ = 1/5` | Declaration |
| --- | --- | --- |
| The average within each stage is at most `p₀` | Never above the equal-chances level, which is below 5% | `meanScore_le_equal_13_43`, `measureReal_callsActive_lt` |
| Only the average over all 43 patients is `p₀` | Can exceed 6.7% (stage averages 3/10 and 47/300) | `exists_drift_above` |
| The average over all 43 is `p₀`, and stage one is a random group | At most 5% again | `randomOrder_le_13_43` |

The first row is also proved for `0/9 2/17` at `p₀ = 1/20` and `1/10 5/29` at `p₀ = 1/10`.

## How it works

* `exists_equal_inside`: for independent trials in any number of blocks, and any score that only
  depends on how many trials of each block succeed, the largest expected score for given block sums
  is reached where every chance inside a block is `0`, `1` or one common value.
* `worstTwo` is the resulting finite check, in natural numbers. `meanScore_le_of_worstTwo` says
  that when it returns `true`, the bound holds for all real chances with the given stage averages.
  Any design, and any score `ℕ → ℕ → ℕ`, can be put in.
* `randomOrder_le` reduces a random stage one group to the one-block case.

Equal chances are not the worst case for every score: with two trials and sum 1, "exactly one
success" has probability 1/2 for equal chances and 1 for chances 1 and 0. So the finite check is
needed, and it is run for each design.

## Credit

* W. Hoeffding, *On the distribution of the number of successes in independent trials*, Ann. Math.
  Statist. 27 (1956), 713-721: the one-block case of `exists_equal_inside` (his Theorem 1). Several
  blocks follow by holding the others fixed. L. J. Gleser, Ann. Probab. 3 (1975), 182-188, orders
  such distributions.
* The one-block distribution-function case has been formalised in Lean before, in
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  (`PoissonBinomialExtremal`). Nothing is copied from it.
* R. Simon, *Optimal two-stage designs for phase II clinical trials*, Control. Clin. Trials 10
  (1989), 1-10: the designs.
* Two-stage designs for patient groups with different response rates: R. Sposto and P. S. Gaynon,
  Stat. Med. 28 (2009), [doi:10.1002/sim.3624](https://doi.org/10.1002/sim.3624); S.-H. Jung,
  M. N. Chang and S. J. Kang (2012). They change the design. Here the design is unchanged and the
  question is how far its level can move.
* Exact arithmetic for published design tables: T. S. Orden, audited in
  `CancerLib/TwoStageAudit.lean` in the root library.

No claim is made that these statements are new.

## Checks

* `python3 -I checks/two_stage_unequal.py`: exact fractions, written separately from the proofs.
* `lake env bash checks/two-stage-unequal.sh`: nine edited statements that have to fail, axioms of
  every declaration, and a replay of the three modules and all their imports from scratch.

## Limits

This is mathematics about a model in which patients respond independently. It does not cover
responses that depend on each other, designs adapted during the trial, or the power of a design. It
is not advice on how to run a trial, and no patient data is used.
