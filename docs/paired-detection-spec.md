<!-- SPDX-License-Identifier: CC0-1.0 -->
# Paired binary detection — specification

INDEPENDENTLY REPRODUCED · Svyable CancerLib · H001 · 2027-01-01

For n complete pairs with r reference positives and p index positives,
the feasible counts of reference-only calls are exactly the integers
from max(0,r−p) to min(r,n−p), provided both margins are valid.
Supply witnesses, the exact universal miss budget, and the refinement with
audited joint positives and audited reference-only cases.

Given agreement count g, require a feasible m with g+p+2m=n+r.
Exclude rounded percentages. In a different model with r reference
positives, h confirmed joint positives and d confirmed misses, arbitrary
binary completion must attain exactly d ≤ m ≤ r−h if h+d ≤ r.

Falsifiers include margins exceeding n, one pair positive twice with one
claimed miss, and 2 pairs with margins 1 and 1 and agreement 1.
Check the empty table, degenerate margins and both attainable endpoints.

The reference is an assay, not ground truth. Counts do not identify
adjusted associations. Biological evidence and application fixtures
belong in downstream clients. This is a native formulation of classical
Fréchet bounds and count identities. No priority or validation claim.
No change to the allocation or identification lanes.
