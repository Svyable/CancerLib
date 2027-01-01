<!-- SPDX-License-Identifier: CC0-1.0 -->
# Standardization when one group has no detections

INDEPENDENTLY REPRODUCED. H001 motivated the question. No patient data.
This native derivation uses direct standardization, positivity and an
integer representation of rational sums. No imported proof or priority claim.

## Specification

There are L misses in A and no A hits. B contains H hits and M misses.
Each of K strata contains l ≥ 1 from A and h+m ≥ 1 from B. Its risk
difference (A minus B miss fraction) is h/(h+m). Weight by the stratum's
share of all N = L+H+M observations, so the standardized difference is
(H + sum l*h/(h+m))/N. These are pooled empirical weights only.

Table stores x = d times the sum above, and y for its analogous miss sum.
A positive common scale d can be any common multiple of the B stratum
sizes. Row checks both cross-products. The results quantify over these
exactly represented tables. No rounding, regression or causal assumptions.

## Envelope

For C = H+M−K+1, no B stratum exceeds C. Therefore x/d ≥ H/C and
y/d ≥ M/C. At least K−M strata have no B misses and at least K−H have no
B hits, giving additional floors by pure_floor. With mass this yields

    (H + max(H/C,K−M))/N ≤ difference ≤ 1 − (M + max(M/C,K−H))/N.

The pooled theorem gives the universal outer bounds for K ≥ 2 by using
C = H+M−1. For H,M ≥ 1 and L ≥ 2 they are sharp across all such K.
For the lower witness put (l,h,m) = (1,H,M−1) and (L−1,0,1).
For the upper use (1,H−1,M) and (L−1,1,0). Both instantiate d = H+M−1.
No assertion that fractions between endpoints are all attainable.

A single stratum cannot use the two-stratum cap. Empty group cells
invalidate direct standardization. If A has hits, two strata with one A
hit in each and one B hit in one and one B miss in the other give a
negative difference. The source model excludes that case.
The check suite exercises the smallest positive and impossible margins,
and independently enumerates 216 two-stratum margin triples.

The first downstream question is H001. An observed adjusted estimate
requires measured covariate strata. Existence of an extremal table does
not imply that table occurred.
