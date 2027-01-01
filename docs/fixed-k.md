<!-- SPDX-License-Identifier: CC0-1.0 -->
# Exact extrema with a fixed number of shared strata

INDEPENDENTLY REPRODUCED • Svyable CancerLib • H001 sensitivity analysis

Keep the Table semantics from Stratified. For 2 ≤ k ≤ min(l,h+m)
and positive h and m set C = h+m+1−k. Among tables with these totals,
the minimum of x/d is max(h/C,k−m), and the maximum is
l−max(m/C,k−h), with signed differences in this formula.
The existing bounds and pure_floor give both necessary inequalities.
mass gives the complement. FixedK supplies equality witnesses, possibly
using different positive integer scales. No claim that intermediate
scores are attainable. Add h and divide by l+h+m for the pooled contrast.

When m ≥ k−1, append k−2 pure miss rows to a two-row extremizer.
Otherwise append m−1 pure miss rows and k−m−1 pure hit rows. Each
appended row contains one member of each group. Exchange outcomes for
the other endpoint. The construction requires overlap in every row.

Falsifiers include k=1 where C=h+m fails to give the minimum for l>1,
and m=0 where x/d=l can exceed k. Reject k>l or k>h+m by support.
Check equality at m=k−1, at saturation and in each strict regime.
These are abstract integer tables. Their existence does not establish
a measured adjustment or exchangeability in any study.
