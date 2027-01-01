-- SPDX-License-Identifier: 0BSD
import CancerLib.PairedDetection

/-!
# Exact paired-count sensitivity to imperfect reference labels

A fixed finite paired table contains n pairs, r observed reference positives,
p index positives and m observed reference-only positives (misses). Index
labels are held fixed. At most k *reference* labels can be changed.

A hypothetical corrected reference is simply a binary relabeling. It is not
asserted to be biological truth. No independence, error probability,
assay performance estimate or clinical conclusion is assumed.

The two index-label cells are disjoint. Changing a count by a signed amount
requires at least its absolute difference in flips, and exactly that many
single-label flips attain it. The native paired table is retained.
-/

namespace CancerLib.ReferenceCorrection

open CancerLib.PairedDetection

/-- Natural-number absolute difference without truncating either direction. -/
def gap (a b : Nat) : Nat := (a - b) + (b - a)

/-- In a cell of size N, turn up original negatives positive and down
original positives negative. The original positive count is a; the new
count is b. The bounds ensure disjoint original records of each kind. -/
def CellFlip (N a b up down : Nat) : Prop :=
  down ≤ a ∧ a + up ≤ N ∧ b + down = a + up

theorem cell_cost_lower {N a b up down : Nat} (h : CellFlip N a b up down) :
    gap a b ≤ up + down := by
  unfold CellFlip at h
  unfold gap
  omega

theorem cell_bounds {N a b up down : Nat} (h : CellFlip N a b up down) :
    a ≤ N ∧ b ≤ N := by
  unfold CellFlip at h
  omega

/-- A minimum-cost relabeling exists: use only one direction of flips.
This is an actual count witness bounded by both available original cells. -/
theorem cell_attained {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) :
    CellFlip N a b (b - a) (a - b) ∧ (b - a) + (a - b) = gap a b := by
  unfold CellFlip gap
  omega

theorem cell_budget_iff {N a b k : Nat} :
    (∃ up down, CellFlip N a b up down ∧ up + down ≤ k) ↔
      a ≤ N ∧ b ≤ N ∧ gap a b ≤ k := by
  constructor
  · rintro ⟨up, down, h, hk⟩
    exact ⟨(cell_bounds h).1, (cell_bounds h).2, Nat.le_trans (cell_cost_lower h) hk⟩
  · rintro ⟨ha, hb, hk⟩
    obtain ⟨h, e⟩ := cell_attained ha hb
    exact ⟨b - a, a - b, h, by omega⟩

/-- Minimum required error budget for a corrected total t and missed count x.
If x > t this expression alone is not a feasibility test. -/
def required (r m t x : Nat) : Nat := gap x m + gap (t - x) (r - m)

/-- Corrected paired table under a single joint flip budget.
The original index-negative cell has size n-p and positive count m.
The index-positive cell has size p and positive count r-m. The new
positive counts are x and y respectively; t = x+y. -/
def Corrected (n r p m t x k : Nat) : Prop :=
  Feasible n r p m ∧
    ∃ y upN downN upP downP : Nat,
      t = x + y ∧ CellFlip (n - p) m x upN downN ∧
      CellFlip p (r - m) y upP downP ∧ upN + downN + upP + downP ≤ k

/-- Both original margins remain fixed, while hypothetical corrected reference
counts may change subject to the original cell sizes and one shared budget. -/
theorem corrected_sharp (n r p m t x k : Nat) :
    Corrected n r p m t x k ↔
      Feasible n r p m ∧ x ≤ t ∧ x ≤ n - p ∧ t - x ≤ p ∧ required r m t x ≤ k := by
  constructor
  · rintro ⟨hobs, y, upN, downN, upP, downP, ht, hn, hp, hk⟩
    have hcostN := cell_cost_lower hn
    have hcostP := cell_cost_lower hp
    have hboundsN := cell_bounds hn
    have hboundsP := cell_bounds hp
    have hy : y = t - x := by omega
    have hreq : required r m t x ≤ k := by
      unfold required
      unfold gap at hcostN hcostP ⊢
      omega
    exact ⟨hobs, by omega, hboundsN.2, by omega, hreq⟩
  · rintro ⟨hobs, hxt, hxn, hyp, hk⟩
    have h := (PairedDetection.sharp n r p m).mp hobs
    have hm : m ≤ n - p := by omega
    have hh : r - m ≤ p := by omega
    obtain ⟨hn, _⟩ := cell_attained hm hxn
    obtain ⟨hp, _⟩ := cell_attained hh hyp
    refine ⟨hobs, t - x, x - m, m - x, (t - x) - (r - m), (r - m) - (t - x),
      by omega, hn, hp, ?_⟩
    unfold required gap at hk
    omega

/-- Exact joint count feasibility is a pair of signed linear inequalities
once the corrected and original miss counts fit their own positive totals.
The condition on the total difference is indispensable. -/
theorem required_interval {r m t x k : Nat} (hm : m ≤ r) (hx : x ≤ t) :
    required r m t x ≤ k ↔
      gap t r ≤ k ∧ 2*x + r ≤ t + 2*m + k ∧ t + 2*m ≤ 2*x + r + k := by
  unfold required gap
  omega

/-- If the corrected reference total is held fixed, moving one positive
between the index cells requires two flips rather than one. -/
theorem fixed_total_cost {r m x : Nat} (hm : m ≤ r) (hx : x ≤ r) :
    required r m r x = 2 * gap x m := by
  unfold required gap
  omega

/-- The corrected counts themselves form an ordinary native paired table. -/
theorem corrected_feasible {n r p m t x k : Nat} (h : Corrected n r p m t x k) :
    Feasible n t p x := by
  have hh := (corrected_sharp n r p m t x k).mp h
  have ho := (PairedDetection.sharp n r p m).mp hh.1
  rw [PairedDetection.sharp]
  omega

/-- On a valid observed table and valid target cell counts, the exact minimum
number of reference-label changes is attained; no cheaper budget works. -/
theorem least_budget {n r p m t x : Nat} (hobs : Feasible n r p m)
    (hxt : x ≤ t) (hxn : x ≤ n - p) (hyp : t - x ≤ p) :
    Corrected n r p m t x (required r m t x) ∧
      ∀ k, Corrected n r p m t x k → required r m t x ≤ k := by
  constructor
  · exact (corrected_sharp n r p m t x _).mpr ⟨hobs, hxt, hxn, hyp, Nat.le_refl _⟩
  · intro k h
    exact ((corrected_sharp n r p m t x k).mp h).2.2.2.2

/-- If the corrected total is unknown, the exact marginal range for missed
counts is obtained by retaining every original index-positive reference label.
Both endpoints are included and attainable. -/
theorem missed_marginal {n r p m x k : Nat} (hobs : Feasible n r p m) :
    (∃ t, Corrected n r p m t x k) ↔ m - k ≤ x ∧ x ≤ min (n - p) (m + k) := by
  constructor
  · rintro ⟨t, h⟩
    have hc := (corrected_sharp n r p m t x k).mp h
    have hk := hc.2.2.2.2
    unfold required gap at hk
    omega
  · intro hx
    have h := (PairedDetection.sharp n r p m).mp hobs
    let t := x + (r - m)
    refine ⟨t, (corrected_sharp n r p m t x k).mpr ⟨hobs, ?_, ?_, ?_, ?_⟩⟩
    · unfold t
      omega
    · omega
    · unfold t
      omega
    · unfold required gap t
      omega

theorem missed_endpoints {n r p m k : Nat} (hobs : Feasible n r p m) :
    (∃ t, Corrected n r p m t (m - k) k) ∧
      (∃ t, Corrected n r p m t (min (n - p) (m + k)) k) := by
  have h := (PairedDetection.sharp n r p m).mp hobs
  constructor
  · apply (missed_marginal hobs).mpr
    omega
  · apply (missed_marginal hobs).mpr
    omega

/-- Zero reference changes retain both observed counts, including degenerate
empty cells. The converse requires a feasible original paired table. -/
theorem zero_budget (n r p m t x : Nat) :
    Corrected n r p m t x 0 ↔ Feasible n r p m ∧ t = r ∧ x = m := by
  rw [corrected_sharp]
  constructor
  · rintro ⟨hobs, hxt, hxn, hyp, hk⟩
    have h := (PairedDetection.sharp n r p m).mp hobs
    unfold required gap at hk
    exact ⟨hobs, by omega, by omega⟩
  · rintro ⟨hobs, ht, hx⟩
    subst t
    subst x
    have h := (PairedDetection.sharp n r p m).mp hobs
    unfold required gap
    exact ⟨hobs, by omega, by omega, by omega, by omega⟩

end CancerLib.ReferenceCorrection
