<!-- SPDX-License-Identifier: CC0-1.0 -->
# How long a tumour can be held at a tolerable size

Module `CancerLib.Resistance.Containment`.

A drug kills some cells of a tumour and cannot kill the resistant ones. Killing as much as possible
also removes the cells that compete with the resistant ones, so these grow faster. The other way is
to treat just enough to keep the tumour at the largest size `K` that can be tolerated.

In the model, `R` resistant cells grow at a rate `g` of the total size `N`. Treatment chooses `N`,
anywhere between `R` and `K`, and may change it at once. `R₀` is the number of resistant cells at
the start.

| What is known | How long the tumour stays at or below `K` | Declaration |
| --- | --- | --- |
| `g` falls with size | At most `log (K / R₀) / g K`, reached by holding at `K` | `isGreatest_duration`, `exists_treatedCourse_iff` |
| Also, the size never falls below `L` and resistant cells fill `K` at the end | At least `∫ ds / g (max L (R₀ eˢ))` for `s` from `0` to `log (K / R₀)`, reached by holding at `L` | `isLeast_duration`, `holdTime_eq_add` |
| Also, the size is never above both `L` and the resistant cells | At most the same integral | `TreatedCourse.duration_le_holdTime` |
| Gompertz growth, `g N = ρ log (M / N)` | `x / ρ` when held at `K`, `log (1 + x) / ρ` when all other cells are killed at once, with `x = log (K / R₀) / log (M / K)` | `gompertz_longest`, `gompertz_shortest` |
| `g` is constant | `log (K / R₀) / g`, whatever is done | `holdTime_const` |
| `g` rises with size | Holding at `K` is not best | `exists_longer_than_holding` |

With `L ≤ R₀`, the third row is about treatments that kill every cell they can at once.

Example (`gompertz_example`): one resistant cell in ten thousand at the limit, and a limit at a
tenth of the size at which growth stops. Holding lasts `4 / ρ` and killing at once `log 5 / ρ`, less
than half as long. The numbers are made up.

## How it works

The time that the resistant cells need from `R` to `R + dR` is `dR / (g (N) R)`. So it only
depends on the size `N` that treatment keeps while there are `R` resistant cells. It is longest for
the largest `N` and shortest for the smallest. The proofs turn this into a comparison of derivatives
along the course, so `N` may jump and no differential equation has to be solved for a general
treatment.

## Credit

* Y. Viossat and R. Noble, *A theoretical analysis of tumour containment*, Nature Ecology &
  Evolution 5 (2021), 826-835, https://pubmed.ncbi.nlm.nih.gov/33846605/: the model, the
  optimality of containment and the Gompertz comparison. This module is a formal proof of a version
  of their result.
* F. Alvarez and Y. Viossat, *Tumor containment: a more general mathematical analysis*, J. Math.
  Biol. 88 (2024), https://pubmed.ncbi.nlm.nih.gov/38446165/: weaker assumptions, and treatments
  compared at equal numbers of resistant cells, as here.
* Containment at discrete visits: K. Gallagher and coauthors (2025),
  https://pubmed.ncbi.nlm.nih.gov/40921859/. Not covered here.

No claim is made that these statements are new. We found no earlier formal proof.

## Checks

* `python3 -I checks/tumour_containment.py`: exact fractions, written separately from the proofs.
* `lake env bash checks/tumour-containment.sh`: ten edited statements that have to fail, axioms of
  every declaration, and a replay of the module and all its imports from scratch.

## Limits

This is mathematics about a model. Cells that turn resistant later, cells that are only partly
resistant, a cost of resistance, space, side effects of the drug and delays between visits are left
out. Without the competition it assumes, nothing is gained by holding. It is not medical advice, and
no patient data is used.
