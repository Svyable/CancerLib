-- SPDX-License-Identifier: 0BSD
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Minimax recovery under gain uncertainty and bounded noise (abstract core)

Provenance: this module extracts the general core of Sven's FormalChem
results of Dec 31, 2026 — PR #5 (sharp concentration recovery: exact minimum
worst-case error for an instrument with uncertain gain and additive noise,
`E* = ½ · min(C, ((b - a) * C + 2ε) / b)`, merged into Svyable's research
branch) and PR #9 (recovery for a panel of instruments with hidden failures,
whose key discovery is that every feasible ambiguity gap is reproduced at
the maximum concentration, reducing the recovery problem to scalar
inequalities).  The statements here are the abstract scalar problem those
results solve, stated and proved from scratch; no chemistry is asserted.

The model: an unknown scalar `x ∈ [0, C]` (a concentration, a dose, a
recovery target) is observed through an instrument with unknown gain
`g ∈ [a, b]`, `0 < a ≤ b`, and additive noise `|n| ≤ ε`, producing
`y = g * x + n`.  An *estimator* is any function of the observation.  The
theorem `minimax_recovery` says the sharp minimax error is exactly
`gap a b C ε / 2`, where

`gap a b C ε = min C (((b - a) * C + 2 * ε) / b)`,

the lower bound is witnessed by two indistinguishable scenarios at the
maximum `x = C` (the scalar-reduction step: the worst ambiguity is already
realised at the top of the range), and the midpoint estimator of the
feasible interval attains the bound.  The panel corollary
`joint_feasible_le` records the abstract content of the panel extension:
joint feasibility across instruments is controlled by each instrument's
scalar gap separately.
-/

namespace CancerLib.Recovery

/-- The feasible set of true values consistent with observation `y`:
`x ∈ [0, C]` for which some gain `g ∈ [a, b]` and noise `|n| ≤ ε`
produce `y = g * x + n`. -/
def feasible (a b C ε y : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 C ∧ ∃ g ∈ Set.Icc a b, ∃ n : ℝ, |n| ≤ ε ∧ g * x + n = y}

/-- The left endpoint of the feasible interval: the smallest true value
consistent with `y` (before intersecting with `[0, C]` from below). -/
noncomputable def lo (b ε y : ℝ) : ℝ := max 0 ((y - ε) / b)

/-- The right endpoint of the feasible interval. -/
noncomputable def hi (a C ε y : ℝ) : ℝ := min C ((y + ε) / a)

/-- The sharp ambiguity gap: the largest distance between two true values
that a single observation cannot tell apart. -/
noncomputable def gap (a b C ε : ℝ) : ℝ := min C (((b - a) * C + 2 * ε) / b)

/-- The feasible set is exactly the interval `[lo, hi]`. -/
theorem mem_feasible_iff {a b C ε y x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 ≤ ε) :
    x ∈ feasible a b C ε y ↔ lo b ε y ≤ x ∧ x ≤ hi a C ε y := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  constructor
  · rintro ⟨hx01, g, hg, n, hn, hgn⟩
    have hx0 : 0 ≤ x := hx01.1
    have hxC : x ≤ C := hx01.2
    have hy : y = g * x + n := hgn.symm
    constructor
    · refine max_le_iff.mpr ⟨hx0, ?_⟩
      rw [div_le_iff₀ hb]
      have h1 : g * x ≤ x * b := by
        rw [mul_comm x b]
        exact mul_le_mul_of_nonneg_right hg.2 hx0
      have h2 : y - ε ≤ g * x := by
        have hn' : n ≤ ε := le_trans (le_abs_self n) hn
        linarith
      linarith
    · refine le_min_iff.mpr ⟨hxC, ?_⟩
      rw [le_div_iff₀ ha]
      have h1 : x * a ≤ g * x := by
        rw [mul_comm x a]
        exact mul_le_mul_of_nonneg_right hg.1 hx0
      have h2 : g * x ≤ y + ε := by
        have hn' : -ε ≤ n := by
          have h3 : -|n| ≤ n := neg_abs_le n
          linarith
        linarith
      linarith
  · rintro ⟨hlo, hhi⟩
    have hx0 : 0 ≤ x := le_trans (le_max_left 0 _) hlo
    have hlb : (y - ε) / b ≤ x := le_trans (le_max_right 0 _) hlo
    have hxC : x ≤ C := le_trans hhi (min_le_left C _)
    have hua : x ≤ (y + ε) / a := le_trans hhi (min_le_right C _)
    refine ⟨⟨hx0, hxC⟩, ?_⟩
    have hax : a * x ≤ y + ε := by
      have h := (le_div_iff₀ ha).mp hua
      rwa [mul_comm a x]
    have hyb : y - ε ≤ b * x := by
      have h := (div_le_iff₀ hb).mp hlb
      rwa [mul_comm x b] at h
    by_cases hx : x = 0
    · subst hx
      refine ⟨a, ⟨le_refl a, hab⟩, y, ?_, by simp⟩
      rw [abs_le]
      constructor <;> linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      set z := max (a * x) (y - ε) with hz
      have hz1 : a * x ≤ z := le_max_left _ _
      have hz2 : y - ε ≤ z := le_max_right _ _
      have hz3 : z ≤ b * x :=
        max_le (mul_le_mul_of_nonneg_right hab hx0) hyb
      have hz4 : z ≤ y + ε := max_le hax (by linarith)
      refine ⟨z / x, ⟨?_, ?_⟩, y - z, ?_, ?_⟩
      · exact (le_div_iff₀ hxpos).mpr hz1
      · exact (div_le_iff₀ hxpos).mpr hz3
      · rw [abs_le]
        constructor <;> linarith
      · rw [div_mul_cancel₀ z hx]
        ring

/-- **Scalar reduction.**  The full ambiguity gap is already realised at
the maximum: there is a single observation `y` and two feasible true
values, one of them equal to `C`, at distance exactly `gap a b C ε`.
This is the abstract form of the key step in the panel result (FormalChem
PR #9): every feasible ambiguity gap is reproduced at the maximum
concentration, so the whole recovery problem reduces to scalar
inequalities at the top of the range. -/
theorem gap_ambiguity_at_max {a b C ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C)
    (hε : 0 ≤ ε) :
    ∃ y x₁ x₂ : ℝ, x₁ ∈ feasible a b C ε y ∧ x₂ ∈ feasible a b C ε y
      ∧ |x₁ - x₂| = gap a b C ε := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have haC : 0 ≤ a * C := mul_nonneg ha.le hC.le
  by_cases hcase : 2 * ε ≤ a * C
  · -- The two scenarios at `y = a * C - ε`: `(C, gain a, noise -ε)` and
    -- `((a * C - 2ε) / b, gain b, noise +ε)`.
    refine ⟨a * C - ε, C, (a * C - 2 * ε) / b, ?_, ?_, ?_⟩
    · refine ⟨⟨hC.le, le_refl C⟩, a, ⟨le_refl a, hab⟩, -ε, ?_, by ring⟩
      rw [abs_neg]
      exact le_of_eq (abs_of_nonneg hε)
    · have hx₂0 : 0 ≤ (a * C - 2 * ε) / b :=
        div_nonneg (by linarith) hb.le
      have hx₂C : (a * C - 2 * ε) / b ≤ C := by
        rw [div_le_iff₀ hb]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) hC.le]
      refine ⟨⟨hx₂0, hx₂C⟩, b, ⟨hab, le_refl b⟩, ε, ?_, ?_⟩
      · exact le_of_eq (abs_of_nonneg hε)
      · rw [mul_comm b ((a * C - 2 * ε) / b), div_mul_cancel₀ _ (ne_of_gt hb)]
        ring
    · have hx₂C : (a * C - 2 * ε) / b ≤ C := by
        rw [div_le_iff₀ hb]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) hC.le]
      have hdist : C - (a * C - 2 * ε) / b = ((b - a) * C + 2 * ε) / b := by
        have hb0 : b ≠ 0 := ne_of_gt hb
        field_simp
        ring
      have hle : ((b - a) * C + 2 * ε) / b ≤ C := by
        rw [div_le_iff₀ hb]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) hC.le]
      rw [abs_of_nonneg (sub_nonneg.mpr hx₂C), hdist]
      exact (min_eq_right hle).symm
  · -- Noise dominates: the scenarios `(C, gain a, noise -ε)` and
    -- `(0, gain a, noise a * C - ε)` at the same observation are a full
    -- range apart, and the gap is capped at `C`.
    push Not at hcase
    refine ⟨a * C - ε, C, 0, ?_, ?_, ?_⟩
    · refine ⟨⟨hC.le, le_refl C⟩, a, ⟨le_refl a, hab⟩, -ε, ?_, by ring⟩
      rw [abs_neg]
      exact le_of_eq (abs_of_nonneg hε)
    · refine ⟨⟨le_refl 0, hC.le⟩, a, ⟨le_refl a, hab⟩, a * C - ε, ?_, by simp⟩
      rw [abs_le]
      constructor <;> linarith
    · have hle : C ≤ ((b - a) * C + 2 * ε) / b := by
        rw [le_div_iff₀ hb]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) hC.le]
      rw [sub_zero, abs_of_nonneg hC.le]
      exact (min_eq_left hle).symm

/-- The feasible interval has diameter at most the gap, for every
observation.  Proved by the four endpoint cases; the binding case is the
one where neither endpoint is capped, where the gap is the value at the
maximum (compare `gap_ambiguity_at_max`). -/
theorem hi_sub_lo_le_gap {a b C ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (_hε : 0 ≤ ε)
    (y : ℝ) : hi a C ε y - lo b ε y ≤ gap a b C ε := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hCbound : hi a C ε y - lo b ε y ≤ C := by
    have h1 : hi a C ε y ≤ C := min_le_left C _
    have h2 : 0 ≤ lo b ε y := le_max_left 0 _
    linarith
  refine le_min hCbound ?_
  rw [le_div_iff₀ hb]
  show (min C ((y + ε) / a) - max 0 ((y - ε) / b)) * b ≤ (b - a) * C + 2 * ε
  set u := (y + ε) / a with hu
  set l := (y - ε) / b with hl
  have hau : a * u = y + ε := by
    rw [hu, mul_comm a ((y + ε) / a), div_mul_cancel₀ _ (ne_of_gt ha)]
  have hbl : b * l = y - ε := by
    rw [hl, mul_comm b ((y - ε) / b), div_mul_cancel₀ _ (ne_of_gt hb)]
  rcases min_choice C u with hhi | hhi <;> rcases max_choice 0 l with hlo | hlo
    <;> rw [hhi, hlo]
  · -- `hi = C`, `lo = 0`: then `a * C ≤ y + ε ≤ 2ε`, and the bound is linear.
    have hCu : C ≤ u := by
      rw [← hhi]
      exact min_le_right C u
    have hl0 : l ≤ 0 := by
      rw [← hlo]
      exact le_max_right 0 l
    have hac : a * C ≤ y + ε := by
      have h := mul_le_mul_of_nonneg_left hCu ha.le
      rwa [hau] at h
    have hyl : y - ε ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hl0 hb.le
      rw [hbl] at h
      linarith
    nlinarith
  · -- `hi = C`, `lo = l`: the bound reduces to `y ≥ a * C - ε`.
    have hCu : C ≤ u := by
      rw [← hhi]
      exact min_le_right C u
    have hac : a * C ≤ y + ε := by
      have h := mul_le_mul_of_nonneg_left hCu ha.le
      rwa [hau] at h
    have hlb : l * b = y - ε := by
      rw [mul_comm]
      exact hbl
    nlinarith
  · -- `hi = u`, `lo = 0`: split on whether noise or gain spread dominates.
    have huC : u ≤ C := by
      rw [← hhi]
      exact min_le_left C u
    have hl0 : l ≤ 0 := by
      rw [← hlo]
      exact le_max_right 0 l
    have hyl : y ≤ ε := by
      have h := mul_le_mul_of_nonneg_left hl0 hb.le
      rw [hbl] at h
      linarith
    by_cases hcase : a * C ≤ 2 * ε
    · -- The gap is capped at `C`, and `u ≤ C`.
      have hCG : C ≤ ((b - a) * C + 2 * ε) / b := by
        rw [le_div_iff₀ hb]
        linarith
      have hub : u * b ≤ ((b - a) * C + 2 * ε) := by
        have h1 : u ≤ ((b - a) * C + 2 * ε) / b := le_trans huC hCG
        exact (le_div_iff₀ hb).mp h1
      linarith
    · -- `2ε ≤ a * C`: scale by `a` and use `y ≤ ε`.
      push Not at hcase
      have key : a * (u * b) ≤ a * ((b - a) * C + 2 * ε) := by
        have h1 : a * (u * b) = b * (y + ε) := by
          rw [← hau]
          ring
        rw [h1]
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcase.le)]
      have hub : u * b ≤ (b - a) * C + 2 * ε :=
        le_of_mul_le_mul_left key ha
      have hrw : (u - 0) * b = u * b := by ring
      rw [hrw]
      exact hub
  · -- `hi = u`, `lo = l`: the binding case.  Scale by `a * b` and use
    -- `y ≤ a * C - ε` (from `u ≤ C`) and `y ≥ ε` (from `0 ≤ l`).
    have huC : u ≤ C := by
      rw [← hhi]
      exact min_le_left C u
    have hl0 : 0 ≤ l := by
      rw [← hlo]
      exact le_max_left 0 l
    have hy1 : y + ε ≤ a * C := by
      have h := mul_le_mul_of_nonneg_left huC ha.le
      rwa [hau] at h
    have hy2 : ε ≤ y := by
      have h := mul_le_mul_of_nonneg_left hl0 hb.le
      rw [hbl] at h
      linarith
    have key : a * ((u - l) * b) ≤ a * ((b - a) * C + 2 * ε) := by
      have h1 : a * ((u - l) * b) = b * (y + ε) - a * (y - ε) := by
        rw [← hau, ← hbl]
        ring
      rw [h1]
      have hprod : 0 ≤ (a * C - ε - y) * (b - a) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hab)
      nlinarith
    exact le_of_mul_le_mul_left key ha

/-- Any two feasible values for the same observation are at distance at
most the gap. -/
theorem diam_le_gap {a b C ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 ≤ ε)
    {y x₁ x₂ : ℝ} (h₁ : x₁ ∈ feasible a b C ε y) (h₂ : x₂ ∈ feasible a b C ε y) :
    |x₁ - x₂| ≤ gap a b C ε := by
  have hb1 := (mem_feasible_iff ha hab hε).mp h₁
  have hb2 := (mem_feasible_iff ha hab hε).mp h₂
  have hdiam : hi a C ε y - lo b ε y ≤ gap a b C ε :=
    hi_sub_lo_le_gap ha hab hε y
  rw [abs_le]
  constructor <;> linarith

/-- Impossibility: every estimator errs by at least `gap / 2` on some
feasible scenario.  Immediate from `gap_ambiguity_at_max` and the
triangle inequality. -/
theorem minimax_lower {a b C ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C)
    (hε : 0 ≤ ε) (δ : ℝ → ℝ) :
    ∃ y x, x ∈ feasible a b C ε y ∧ gap a b C ε / 2 ≤ |δ y - x| := by
  obtain ⟨y, x₁, x₂, h₁, h₂, hdist⟩ := gap_ambiguity_at_max ha hab hC hε
  by_cases hcase : gap a b C ε / 2 ≤ |δ y - x₁|
  · exact ⟨y, x₁, h₁, hcase⟩
  · push Not at hcase
    refine ⟨y, x₂, h₂, ?_⟩
    have htri : |x₁ - x₂| ≤ |δ y - x₁| + |δ y - x₂| := by
      have h := abs_add_le (x₁ - δ y) (δ y - x₂)
      have e : x₁ - x₂ = (x₁ - δ y) + (δ y - x₂) := by ring
      rw [← e, abs_sub_comm x₁ (δ y)] at h
      exact h
    rw [hdist] at htri
    linarith

/-- The midpoint estimator: report the centre of the feasible interval. -/
noncomputable def midpointEstimator (a b C ε y : ℝ) : ℝ :=
  (lo b ε y + hi a C ε y) / 2

/-- Attainment: the midpoint estimator never errs by more than `gap / 2`
on a feasible scenario. -/
theorem midpoint_attains {a b C ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 ≤ ε)
    {y x : ℝ} (hx : x ∈ feasible a b C ε y) :
    |midpointEstimator a b C ε y - x| ≤ gap a b C ε / 2 := by
  have hbx := (mem_feasible_iff ha hab hε).mp hx
  have hlo_mem : lo b ε y ∈ feasible a b C ε y :=
    (mem_feasible_iff ha hab hε).mpr ⟨le_refl _, le_trans hbx.1 hbx.2⟩
  have hhi_mem : hi a C ε y ∈ feasible a b C ε y :=
    (mem_feasible_iff ha hab hε).mpr ⟨le_trans hbx.1 hbx.2, le_refl _⟩
  have hdiam := diam_le_gap ha hab hε hlo_mem hhi_mem
  have hgap : hi a C ε y - lo b ε y ≤ gap a b C ε := by
    have h := abs_le.mp hdiam
    linarith [h.1, h.2]
  unfold midpointEstimator
  rw [abs_le]
  constructor <;> linarith [hbx.1, hbx.2]

/-- **The minimax recovery theorem.**  For the gain-and-noise model with
`0 < a ≤ b`, range `[0, C]`, and noise bound `ε`, the sharp worst-case
recovery error is exactly `gap a b C ε / 2`: every estimator errs by at
least that much on some feasible scenario (`minimax_lower`), and the
midpoint estimator errs by at most that much on every feasible scenario
(`midpoint_attains`). -/
theorem minimax_recovery {a b C ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C)
    (hε : 0 ≤ ε) :
    (∀ δ : ℝ → ℝ, ∃ y x, x ∈ feasible a b C ε y
      ∧ gap a b C ε / 2 ≤ |δ y - x|)
    ∧ ∀ y x, x ∈ feasible a b C ε y →
        |midpointEstimator a b C ε y - x| ≤ gap a b C ε / 2 :=
  ⟨minimax_lower ha hab hC hε, fun _y _x hx => midpoint_attains ha hab hε hx⟩

/-- Panel corollary: if two values are jointly feasible for a whole
family of instruments (same range `[0, C]`, each with its own gain
interval and noise bound, each producing its own observation), then
their distance is at most every instrument's scalar gap.  The binding
constraint is the smallest gap; combined with `gap_ambiguity_at_max`
(each gap realised at the maximum) this is the abstract content of the
panel reduction of FormalChem PR #9. -/
theorem joint_feasible_le {ι : Type*} {C : ℝ} {a b ε : ι → ℝ} {y : ι → ℝ}
    {x₁ x₂ : ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) (hε : ∀ i, 0 ≤ ε i)
    (h₁ : ∀ i, x₁ ∈ feasible (a i) (b i) C (ε i) (y i))
    (h₂ : ∀ i, x₂ ∈ feasible (a i) (b i) C (ε i) (y i)) (i₀ : ι) :
    |x₁ - x₂| ≤ gap (a i₀) (b i₀) C (ε i₀) :=
  diam_le_gap (ha i₀) (hab i₀) (hε i₀) (h₁ i₀) (h₂ i₀)

end CancerLib.Recovery
