-- SPDX-License-Identifier: 0BSD
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-measurement identification (abstract core)

Provenance: this module extracts the general linear-algebra core of two
certified FormalChem leaves — CHEM-025 (Warburg selective probes,
`WarburgIdentification.lean`, landed hash
`4894ee19…a8541`, staged at `~/workspace/chem025-20261231/`) and CHEM-041
(Cottrell × Levich cross-protocol identification,
`DiffusivityCrossProtocol.lean`, SHA-256 `9d084c82…a80e5445fd2`, staged at
`~/workspace/chem041-20261231/`).  The chemistry of those leaves enters only
through the *shape* of the measurement equations; here the shape is stated
abstractly, for two unknown real quantities and linear measurements, and
re-proved from scratch.  Nothing in this module is a chemical claim.

The content, in one paragraph.  A single linear measurement
`α * u + β * v = w` of two unknowns determines only the measured combination:
its solution set is an affine line (the *fiber*), so neither unknown is
identified — there is an explicit one-parameter family of rival explanations
for the same data.  Two measurements whose design vectors are linearly
independent (determinant `α₁ * β₂ - α₂ * β₁ ≠ 0`) determine both unknowns
uniquely, by the Cramer formulas.  This is the abstract reason one Warburg
experiment sees only `a * u + b * v` while two experiments at independent
reciprocal concentrations recover `u` and `v` separately, and it is the
identification pattern the oncology program reuses for dose–response and
recovery models: one assay, one combination; two independent assays, both
quantities.
-/

namespace CancerLib.Identification

/-- The fiber of a single measurement is a line: if `(u, v)` and `(u', v')`
both satisfy `α * u + β * v = w` for a nonzero measurement vector `(α, β)`,
then the difference `(u' - u, v' - v)` is a scalar multiple of `(β, -α)`.
This is the exact form of "one measurement determines one combination":
every rival explanation of the same data lies on this line. -/
theorem fiber_translation {α β u v u' v' w : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (h : α * u + β * v = w) (h' : α * u' + β * v' = w) :
    ∃ t : ℝ, u' = u + t * β ∧ v' = v - t * α := by
  have hdiff : α * (u' - u) + β * (v' - v) = 0 := by linarith
  rcases hαβ with hα | hβ
  · by_cases hβ0 : β = 0
    · subst hβ0
      simp only [zero_mul, add_zero] at hdiff
      have hu : u' - u = 0 := by
        rcases mul_eq_zero.mp hdiff with h1 | h1
        · exact absurd h1 hα
        · exact h1
      refine ⟨-(v' - v) / α, ?_, ?_⟩
      · simp only [mul_zero, add_zero]
        exact sub_eq_zero.mp hu
      · field_simp
        linarith
    · refine ⟨(u' - u) / β, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hβ0]
        linarith
      · have hβq : β * (v' - v) = -α * (u' - u) := by linarith
        field_simp
        linarith
  · refine ⟨(u' - u) / β, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hβ]
      linarith
    · have hβq : β * (v' - v) = -α * (u' - u) := by linarith
      field_simp
      linarith

/-- One measurement does **not** identify the unknowns: from any solution
`(u, v)` of `α * u + β * v = w` with `(α, β) ≠ (0, 0)`, every point of the
explicit family `(u + t * β, v - t * α)` is another solution, and for
`t ≠ 0` it is a genuinely different pair.  This is the abstract
non-identifiability witness behind CHEM-025's one-experiment theorem and
CHEM-041's single-protocol ambiguity theorems. -/
theorem one_measurement_not_identified {α β u v w : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (h : α * u + β * v = w) {t : ℝ} (ht : t ≠ 0) :
    α * (u + t * β) + β * (v - t * α) = w ∧ (u + t * β, v - t * α) ≠ (u, v) := by
  constructor
  · have : α * (u + t * β) + β * (v - t * α) = α * u + β * v := by ring
    rw [this, h]
  · intro hcon
    have h1 : u + t * β = u := congrArg Prod.fst hcon
    have h2 : v - t * α = v := congrArg Prod.snd hcon
    rcases hαβ with hα | hβ
    · have : t * α = 0 := by linarith
      rcases mul_eq_zero.mp this with h1' | h2'
      · exact ht h1'
      · exact hα h2'
    · have : t * β = 0 := by linarith
      rcases mul_eq_zero.mp this with h1' | h2'
      · exact ht h1'
      · exact hβ h2'

/-- Two independent measurements identify both unknowns: any two solutions
of the same pair of equations coincide when the determinant
`α₁ * β₂ - α₂ * β₁` is nonzero. -/
theorem two_measurements_unique {α₁ β₁ α₂ β₂ w₁ w₂ u v u' v' : ℝ}
    (hΔ : α₁ * β₂ - α₂ * β₁ ≠ 0)
    (h₁ : α₁ * u + β₁ * v = w₁) (h₂ : α₂ * u + β₂ * v = w₂)
    (h₁' : α₁ * u' + β₁ * v' = w₁) (h₂' : α₂ * u' + β₂ * v' = w₂) :
    u = u' ∧ v = v' := by
  have hu0 : α₁ * (u - u') + β₁ * (v - v') = 0 := by linarith
  have hv0 : α₂ * (u - u') + β₂ * (v - v') = 0 := by linarith
  have hΔu : (α₁ * β₂ - α₂ * β₁) * (u - u') = 0 := by
    linear_combination β₂ * hu0 - β₁ * hv0
  have hΔv : (α₁ * β₂ - α₂ * β₁) * (v - v') = 0 := by
    linear_combination α₁ * hv0 - α₂ * hu0
  have hu : u - u' = 0 := by
    rcases mul_eq_zero.mp hΔu with h | h
    · exact absurd h hΔ
    · exact h
  have hv : v - v' = 0 := by
    rcases mul_eq_zero.mp hΔv with h | h
    · exact absurd h hΔ
    · exact h
  exact ⟨by linarith, by linarith⟩

/-- The Cramer formulas give a solution: with
`Δ = α₁ * β₂ - α₂ * β₁ ≠ 0`, the pair
`u = (w₁ * β₂ - w₂ * β₁) / Δ`, `v = (α₁ * w₂ - α₂ * w₁) / Δ`
satisfies both measurement equations.  Together with
`two_measurements_unique` this is a complete identification theorem:
existence by formula, uniqueness by determinant. -/
theorem cramer_solution {α₁ β₁ α₂ β₂ w₁ w₂ : ℝ}
    (hΔ : α₁ * β₂ - α₂ * β₁ ≠ 0) :
    α₁ * ((w₁ * β₂ - w₂ * β₁) / (α₁ * β₂ - α₂ * β₁))
        + β₁ * ((α₁ * w₂ - α₂ * w₁) / (α₁ * β₂ - α₂ * β₁)) = w₁
    ∧ α₂ * ((w₁ * β₂ - w₂ * β₁) / (α₁ * β₂ - α₂ * β₁))
        + β₂ * ((α₁ * w₂ - α₂ * w₁) / (α₁ * β₂ - α₂ * β₁)) = w₂ := by
  constructor
  · have hnum : α₁ * (w₁ * β₂ - w₂ * β₁) + β₁ * (α₁ * w₂ - α₂ * w₁)
        = w₁ * (α₁ * β₂ - α₂ * β₁) := by ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hnum, mul_div_assoc,
      div_self hΔ, mul_one]
  · have hnum : α₂ * (w₁ * β₂ - w₂ * β₁) + β₂ * (α₁ * w₂ - α₂ * w₁)
        = w₂ * (α₁ * β₂ - α₂ * β₁) := by ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hnum, mul_div_assoc,
      div_self hΔ, mul_one]

/-- Two-experiment recovery, in the shape of CHEM-025's
`two_experiment_unique`: two experiments whose reciprocal-design pairs
`(a₁, b₁)` and `(a₂, b₂)` are linearly independent — the Cramer condition
`a₁ * b₂ - a₂ * b₁ ≠ 0`, which is exactly "linearly independent" for two
vectors in the plane — determine the two unknowns from the two measured
combinations.  Client reading (documented, not asserted as chemistry):
in CHEM-025 the pairs are reciprocal concentrations and the unknowns are
reciprocal square-root diffusivities; here both are abstract reals. -/
theorem two_experiment_unique {a₁ b₁ a₂ b₂ S₁ S₂ u v u' v' : ℝ}
    (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h₁ : a₁ * u + b₁ * v = S₁) (h₂ : a₂ * u + b₂ * v = S₂)
    (h₁' : a₁ * u' + b₁ * v' = S₁) (h₂' : a₂ * u' + b₂ * v' = S₂) :
    u = u' ∧ v = v' :=
  two_measurements_unique hΔ h₁ h₂ h₁' h₂'

end CancerLib.Identification
