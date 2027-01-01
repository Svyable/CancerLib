# Two-stage decision-table arithmetic audit

**Status:** source candidate, pending exact-head native Lean verification.

This independent implementation uses weighted natural-number Pascal rows and exact cross multiplication. Credit for the published comparison: [Tyler Satchel Orden, pinned audit](https://github.com/Tyorden/trial-design-tables-lean/tree/aef2b2e59811218eeae72012dcd6ee9e400bcad8), Palomar 2027-01-01-000133, MIT license. Published source: [Qin et al. 2020, Table 2](https://doi.org/10.1186/s12874-020-01017-8); compare [Mander and Thompson 2010, Table 3](https://doi.org/10.1016/j.cct.2010.07.008). Independently derived arithmetic; no donor code imported.

The formal mathematics separates valid threshold class, a supplied maximum total sample size, the exact rejection-probability constraints and expected-size objective. Strict and inclusive readings can differ. The two comparison designs improve the uncapped expectation while exceeding caps equal to the corresponding printed totals; this is **not** a determination of capped or global optimality. A published optimality label must be interpreted relative to its stated search constraints. This is an aggregate mathematical audit, not a recommendation for any actual trial, clinical efficacy evidence, or allegation of misconduct.

The exact Python controls compare weighted counts with closed binomial coefficients and full small binary outcome enumerations. No patient records. Independent computation before compilation: 4,410 synthetic models, historical aggregate cases. Pending native gate: 54 named targets including definitions and fixture controls, warning-fatal builds, fresh module replay, original and optimized Python runs. Historical priority unclaimed. AI-assisted, 2027-01-01.
