# Three-label aggregate compatibility

Research candidate, not yet certified. Classical three-way binary contingency table identity, independent native Init formulation.
For hypothetical aggregate totals n and single-label counts a,b,c, pair overlaps ab/ac/bc, the unobserved triple count t is exactly constrained by
t≤ab,ac,bc; ab+ac≤a+t, ab+bc≤b+t, ac+bc≤c+t;
a+b+c+t≤n+ab+ac+bc. The remaining seven cell counts are constructed explicitly. This gives exact intervals for a-only count (both other labels miss), and union coverage, with every integer endpoint feasible. The extra guard prevents saturated natural subtraction from accepting inconsistent counts.

All examples and numerical controls synthetic, no individual reconstruction, clinical accuracy, causal inference, treatment recommendation, or priority claim. No real three-assay dataset is asserted or inferred. Optional downstream mathematical client: three outage footprints with known pairwise overlaps and unknown triple intersection; not a grid safety certificate. The two-label direct transport module previously merged at 1efae832de47db313a6e792c239b74560d3a6332 independently passed [merged-main replay](https://github.com/Svyable/CancerLib/actions/runs/53135515156), 138 distinct permitted audit targets, two clean builds and synthetic checker controls. Separate founding Mathlib tier remains owned by #9 and is not touched here.
