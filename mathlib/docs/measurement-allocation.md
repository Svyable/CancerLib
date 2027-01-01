# Measurement allocation and detection bounds — PROPOSED

**Status: PROPOSED. This page specifies a planned module. It contains no
Lean code and claims no theorems for CancerLib.**

## What this module will contain

The reusable mathematics of *how many measurements, placed where,
guarantee a detection* — the design-theoretic companion to the recovery
and identification modules:

1. **One-sided tail bounds (Cantelli).** For a nonnegative random
   quantity with known mean `μ` and variance `σ²`, the sharp bound
   `P(D ≥ R) ≤ σ² / (σ² + (R − μ)²)` for `R > μ`, with its two-point
   attaining law, and the inverted design form: the least threshold (or
   reserve, or sample allocation) meeting a target exceedance level
   `α`, `R(α) = μ + σ√((1 − α) / α)`, including the regime where a
   nonnegativity constraint binds.
2. **Design-matrix identifiability and allocation.** The
   FormalChem design-matrix pattern (which subsets of measurement
   settings identify which parameter combinations), lifted to an
   abstract allocation statement: given a budget of measurements and a
   family of candidate designs, which designs keep a target parameter
   identified, and what the worst-case information loss of a cheaper
   design is.

## Where the work actually lives today

This page deliberately does **not** duplicate two running lanes:

- The Cantelli inequality is being formalized in the MathEconLib
  ecosystem (ForMathlib-style measure-theoretic statement, following
  Mathlib's Chebyshev–Markov forms), with the reserve-capacity corollary
  developed alongside it. When that module is certified, the abstract
  allocation corollary — not the measure theory — is what ports here.
- The axis-design experimental-identifiability spine (design matrices,
  allocation over design points) is Dot's lane in the FormalChem /
  lightcone ecosystem. CancerLib will consume its certified interfaces,
  not rebuild them.

## Promotion rule

A statement moves from this page into a CancerLib Lean module only when
its source is certified at the estate standard (build exit 0,
warning-fatal, zero sorry, standard axioms, fresh replay) and the port
is re-proved in place. Until then, everything on this page is
**PROPOSED** in the program's label taxonomy.
