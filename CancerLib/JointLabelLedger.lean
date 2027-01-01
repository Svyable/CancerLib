-- SPDX-License-Identifier: 0BSD
import CancerLib.PairedDetection

/-!
# Exact signed edit-flow ledger for two binary labels

The four paired cells are ordered clockwise 00, 01, 11, 10. The signed
flow on each edge denotes a net transfer between adjacent cells, i.e. a
single-bit edge. Negative flow means the opposite direction.

For equal-total nonnegative old/new counts, conservation leaves exactly
one free circulation. Its minimum absolute-flow cost is the four-point
median formula. This is a signed integer ledger certificate, not yet a
Lean theorem matching actual individually indexed records or scheduling
every edit. Both label columns are hypothetically mutable; no error law,
biological ground truth, or empirical performance is asserted.
-/

namespace CancerLib.JointLabelLedger

open CancerLib.PairedDetection

/-- Cell counts in cyclic order. -/
structure Counts where
  c00 : Nat
  c01 : Nat
  c11 : Nat
  c10 : Nat

def Counts.total (c : Counts) : Nat := c.c00 + c.c01 + c.c11 + c.c10

/-- Native PairedDetection margins determine the four cells on a feasible table. -/
def ofPaired (n r p m : Nat) : Counts :=
  ⟨n - (m + p), m, r - m, p - (r - m)⟩

theorem ofPaired_total {n r p m : Nat} (h : Feasible n r p m) :
    (ofPaired n r p m).total = n := by
  have he := (PairedDetection.sharp n r p m).mp h
  change n - (m + p) + m + (r - m) + (p - (r - m)) = n
  omega

theorem ofPaired_margins {n r p m : Nat} (h : Feasible n r p m) :
    (ofPaired n r p m).c01 + (ofPaired n r p m).c11 = r ∧
      (ofPaired n r p m).c11 + (ofPaired n r p m).c10 = p ∧
      (ofPaired n r p m).c01 = m := by
  have he := (PairedDetection.sharp n r p m).mp h
  change m + (r - m) = r ∧ (r - m) + (p - (r - m)) = p ∧ m = m
  omega

/-- Four signed integers, used both for flows and centered offsets. -/
structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Absolute value in Int, so costs and comparisons need no real arithmetic. -/
def absZ (x : Int) : Int := if 0 ≤ x then x else -x

def shift (v : Quad) (t : Int) : Quad := ⟨t + v.a, t + v.b, t + v.c, t + v.d⟩

def cost (v : Quad) : Int := absZ v.a + absZ v.b + absZ v.c + absZ v.d

private theorem abs_bounds (x : Int) : x ≤ absZ x ∧ -x ≤ absZ x := by
  unfold absZ
  split <;> omega

private theorem abs_nonpos (x : Int) (h : x ≤ 0) : absZ x = -x := by
  unfold absZ
  split <;> omega

private theorem abs_nonneg (x : Int) (h : 0 ≤ x) : absZ x = x := by
  unfold absZ
  simp [h]

private def lo (a b : Int) : Int := if a ≤ b then a else b
private def hi (a b : Int) : Int := if a ≤ b then b else a

private theorem lo_le_left (a b : Int) : lo a b ≤ a := by
  unfold lo
  split <;> omega

private theorem lo_le_right (a b : Int) : lo a b ≤ b := by
  unfold lo
  split <;> omega

private theorem le_hi_left (a b : Int) : a ≤ hi a b := by
  unfold hi
  split <;> omega

private theorem le_hi_right (a b : Int) : b ≤ hi a b := by
  unfold hi
  split <;> omega

private theorem le_lo {a b c : Int} (hb : a ≤ b) (hc : a ≤ c) : a ≤ lo b c := by
  unfold lo
  split <;> omega

private theorem hi_le {a b c : Int} (ha : a ≤ c) (hb : b ≤ c) : hi a b ≤ c := by
  unfold hi
  split <;> omega

private theorem lo_le_hi (a b : Int) : lo a b ≤ hi a b :=
  Int.le_trans (lo_le_left a b) (le_hi_left a b)

private theorem abs_pair (t a b : Int) :
    absZ (t + lo a b) + absZ (t + hi a b) = absZ (t + a) + absZ (t + b) := by
  by_cases h : a ≤ b
  · simp [lo, hi, h]
  · simp only [lo, hi, ite_eq_right h]
    omega

/-- A five-comparator sorting network. No choice or unbounded search. -/
def order (v : Quad) : Quad :=
  let l := lo v.a v.b
  let h := hi v.a v.b
  let l' := lo v.c v.d
  let h' := hi v.c v.d
  let b := hi l l'
  let c := lo h h'
  ⟨lo l l', lo b c, hi b c, hi h h'⟩

theorem ordered (v : Quad) :
    (order v).a ≤ (order v).b ∧ (order v).b ≤ (order v).c ∧
      (order v).c ≤ (order v).d := by
  let l := lo v.a v.b
  let h := hi v.a v.b
  let l' := lo v.c v.d
  let h' := hi v.c v.d
  have e : l ≤ h := lo_le_hi v.a v.b
  have e' : l' ≤ h' := lo_le_hi v.c v.d
  let b := hi l l'
  let c := lo h h'
  change lo l l' ≤ lo b c ∧ lo b c ≤ hi b c ∧ hi b c ≤ hi h h'
  refine ⟨?_, lo_le_hi b c, ?_⟩
  · apply le_lo
    · exact Int.le_trans (lo_le_left l l') (le_hi_left l l')
    · exact le_lo (Int.le_trans (lo_le_left l l') e)
        (Int.le_trans (lo_le_right l l') e')
  · apply hi_le
    · exact hi_le (Int.le_trans e (le_hi_left h h'))
        (Int.le_trans e' (le_hi_right h h'))
    · exact Int.le_trans (lo_le_left h h') (le_hi_left h h')

/-- Sorting preserves every translated absolute sum, not just the optimum. -/
theorem order_cost (v : Quad) (t : Int) : cost (shift (order v) t) = cost (shift v t) := by
  let l := lo v.a v.b
  let h := hi v.a v.b
  let l' := lo v.c v.d
  let h' := hi v.c v.d
  let b := hi l l'
  let c := lo h h'
  have e0 : absZ (t + l) + absZ (t + h) = absZ (t + v.a) + absZ (t + v.b) :=
    abs_pair t v.a v.b
  have e1 : absZ (t + l') + absZ (t + h') = absZ (t + v.c) + absZ (t + v.d) :=
    abs_pair t v.c v.d
  have e2 : absZ (t + lo l l') + absZ (t + b) = absZ (t + l) + absZ (t + l') :=
    abs_pair t l l'
  have e3 : absZ (t + c) + absZ (t + hi h h') = absZ (t + h) + absZ (t + h') :=
    abs_pair t h h'
  have e4 := abs_pair t b c
  change absZ (t + lo l l') + absZ (t + lo b c) + absZ (t + hi b c) +
      absZ (t + hi h h') =
    absZ (t + v.a) + absZ (t + v.b) + absZ (t + v.c) + absZ (t + v.d)
  omega

/-- The two middle sorted offsets bound the whole interval of optimal shifts. -/
def medianCost (v : Quad) : Int :=
  let w := order v
  w.c + w.d - w.a - w.b

theorem median_lower (v : Quad) (t : Int) : medianCost v ≤ cost (shift v t) := by
  let w := order v
  rw [← order_cost v t]
  change w.c + w.d - w.a - w.b ≤
    absZ (t + w.a) + absZ (t + w.b) + absZ (t + w.c) + absZ (t + w.d)
  have ha := (abs_bounds (t + w.a)).2
  have hb := (abs_bounds (t + w.b)).2
  have hc := (abs_bounds (t + w.c)).1
  have hd := (abs_bounds (t + w.d)).1
  omega

theorem median_attained (v : Quad) (t : Int)
    (hl : -(order v).c ≤ t) (hu : t ≤ -(order v).b) :
    cost (shift v t) = medianCost v := by
  let w := order v
  have h := ordered v
  change w.a ≤ w.b ∧ w.b ≤ w.c ∧ w.c ≤ w.d at h
  change -w.c ≤ t at hl
  change t ≤ -w.b at hu
  rw [← order_cost v t]
  change absZ (t + w.a) + absZ (t + w.b) + absZ (t + w.c) + absZ (t + w.d) =
    w.c + w.d - w.a - w.b
  rw [abs_nonpos _ (by omega : t + w.a ≤ 0), abs_nonpos _ (by omega : t + w.b ≤ 0),
    abs_nonneg _ (by omega : 0 ≤ t + w.c), abs_nonneg _ (by omega : 0 ≤ t + w.d)]
  omega

/-- The exact optimal shifts are the closed integer interval between the
negatives of the middle sorted offsets. -/
theorem median_eq_iff (v : Quad) (t : Int) :
    cost (shift v t) = medianCost v ↔ -(order v).c ≤ t ∧ t ≤ -(order v).b := by
  constructor
  · intro he
    let w := order v
    rw [← order_cost v t] at he
    change absZ (t + w.a) + absZ (t + w.b) + absZ (t + w.c) + absZ (t + w.d) =
      w.c + w.d - w.a - w.b at he
    have ha := abs_bounds (t + w.a)
    have hb := abs_bounds (t + w.b)
    have hc := abs_bounds (t + w.c)
    have hd := abs_bounds (t + w.d)
    change -w.c ≤ t ∧ t ≤ -w.b
    omega
  · rintro ⟨hl, hu⟩
    exact median_attained v t hl hu

/-- Signed old-minus-new counts give the net outflows. -/
def delta (old new : Counts) : Quad :=
  ⟨(old.c00 : Int) - new.c00, (old.c01 : Int) - new.c01,
    (old.c11 : Int) - new.c11, (old.c10 : Int) - new.c10⟩

/-- Edge a goes 00→01, b 01→11, c 11→10, d 10→00. -/
def Balanced (old new : Counts) (f : Quad) : Prop :=
  let q := delta old new
  f.a - f.d = q.a ∧ f.b - f.a = q.b ∧
    f.c - f.b = q.c ∧ f.d - f.c = q.d

/-- A reference circulation with the fourth edge set to zero. -/
def offsets (old new : Counts) : Quad :=
  let q := delta old new
  ⟨q.a, q.a + q.b, q.a + q.b + q.c, 0⟩

/-- Every conservation solution is a single circulation shift, and every
shift of these offsets satisfies conservation precisely at equal totals. -/
theorem balanced_iff (old new : Counts) (f : Quad) :
    Balanced old new f ↔ old.total = new.total ∧ f = shift (offsets old new) f.d := by
  cases f with
  | mk a b c d =>
    simp only [Balanced, delta, offsets, shift, Counts.total, Quad.mk.injEq]
    omega

theorem shifted_balanced {old new : Counts} (h : old.total = new.total) (t : Int) :
    Balanced old new (shift (offsets old new) t) := by
  apply (balanced_iff old new _).mpr
  exact ⟨h, by simp [shift, offsets, delta]⟩

/-- Minimum signed edit-flow cost. The totals condition is checked separately. -/
def minimum (old new : Counts) : Int := medianCost (offsets old new)

def LedgerFeasible (old new : Counts) (k : Nat) : Prop :=
  ∃ f, Balanced old new f ∧ cost f ≤ (k : Int)

/-- Exact attainment is a separate witness, not an infimum argument. -/
theorem ledger_attained {old new : Counts} (ht : old.total = new.total) :
    ∃ f, Balanced old new f ∧ cost f = minimum old new := by
  let v := offsets old new
  let t := -(order v).b
  have horder := ordered v
  have hc : cost (shift v t) = minimum old new :=
    median_attained v t (by unfold t; omega) (by unfold t; omega)
  exact ⟨shift v t, shifted_balanced ht t, hc⟩

/-- Sharp necessary and sufficient condition for an integer ledger, with
a concrete median circulation attaining the bound. -/
theorem ledger_sharp (old new : Counts) (k : Nat) :
    LedgerFeasible old new k ↔ old.total = new.total ∧ minimum old new ≤ (k : Int) := by
  constructor
  · rintro ⟨f, hf, hk⟩
    obtain ⟨ht, he⟩ := (balanced_iff old new f).mp hf
    have hcost := median_lower (offsets old new) f.d
    rw [← he] at hcost
    exact ⟨ht, Int.le_trans hcost hk⟩
  · rintro ⟨ht, hk⟩
    obtain ⟨f, hf, he⟩ := ledger_attained ht
    exact ⟨f, hf, by rw [he]; exact hk⟩

/-- Feasible native paired observations induce the same table totals and the
same sharp ledger condition on their distinct supplied margins. -/
theorem paired_ledger_iff {n r p m t q x k : Nat}
    (hobs : Feasible n r p m) (hnew : Feasible n t q x) :
    LedgerFeasible (ofPaired n r p m) (ofPaired n t q x) k ↔
      minimum (ofPaired n r p m) (ofPaired n t q x) ≤ (k : Int) := by
  rw [ledger_sharp, ofPaired_total hobs, ofPaired_total hnew]
  simp

end CancerLib.JointLabelLedger
