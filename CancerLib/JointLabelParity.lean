-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelSchedule

/-!
# Opposite-cell formula for the sharp paired-label edit ledger

For equal-total tables the minimum signed bit-edit budget is simply the
larger of the two opposite-cell absolute-change sums. This is an exact
alternative to the four-point median, not a patient-record identification
or a claim about biological label errors.
-/

namespace CancerLib.JointLabelParity
open CancerLib.JointLabelLedger CancerLib.JointLabelSchedule

def Between (a b z : Int) : Prop :=
  (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)

private theorem split_dist {a b z : Int} (h : Between a b z) :
    absZ (a-z) + absZ (b-z) = absZ (a-b) := by
  rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
  all_goals unfold absZ
  all_goals split <;> split <;> split <;> omega

private theorem abs_swap (a b : Int) : absZ (a-b) = absZ (b-a) := by
  unfold absZ
  split <;> split <;> omega

private theorem difference_le (a b t : Int) :
    absZ (a-b) ≤ absZ (t+a) + absZ (t+b) := by
  unfold absZ
  split <;> split <;> split <;> omega

def crossA (a b c d : Int) : Int := absZ (a-d) + absZ (c-b)
def crossB (a b c d : Int) : Int := absZ (b-a) + absZ (d-c)

private theorem separated_lt (a b c d : Int)
    (h₁ : a < b) (h₂ : a < c) (h₃ : d < b) (h₄ : d < c) :
    crossA a b c d < crossB a b c d := by
  unfold crossA crossB absZ
  have hp : 0 ≤ b-a := by omega
  have hn : ¬ 0 ≤ d-c := by omega
  rw [ite_eq_left hp, ite_eq_right hn]
  split <;> split <;> omega

private theorem separated_rev_lt (a b c d : Int)
    (h₁ : b < a) (h₂ : c < a) (h₃ : b < d) (h₄ : c < d) :
    crossA a b c d < crossB a b c d := by
  unfold crossA crossB absZ
  have hn : ¬ 0 ≤ b-a := by omega
  have hp : 0 ≤ d-c := by omega
  rw [ite_eq_right hn, ite_eq_left hp]
  split <;> split <;> omega

/-- If one pairing has the larger total within-pair length, the two closed
intervals in that pairing share a point. -/
theorem overlap_of_longer_pairing (a b c d : Int)
    (h : crossB a b c d ≤ crossA a b c d) :
    ∃ z, Between a d z ∧ Between b c z := by
  have hleft : ¬ (a < b ∧ a < c ∧ d < b ∧ d < c) := by
    rintro ⟨h₁,h₂,h₃,h₄⟩
    have hbad := separated_lt a b c d h₁ h₂ h₃ h₄
    omega
  have hright : ¬ (b < a ∧ c < a ∧ b < d ∧ c < d) := by
    rintro ⟨h₁,h₂,h₃,h₄⟩
    have hbad := separated_rev_lt a b c d h₁ h₂ h₃ h₄
    omega
  by_cases had : a ≤ d
  · by_cases hbc : b ≤ c
    · by_cases hab : a ≤ b
      · exact ⟨b, Or.inl ⟨hab, by omega⟩, Or.inl ⟨by omega,hbc⟩⟩
      · exact ⟨a, Or.inl ⟨by omega,had⟩, Or.inl ⟨by omega,by omega⟩⟩
    · by_cases hac : a ≤ c
      · exact ⟨c, Or.inl ⟨hac,by omega⟩, Or.inr ⟨by omega,by omega⟩⟩
      · exact ⟨a, Or.inl ⟨by omega,had⟩, Or.inr ⟨by omega,by omega⟩⟩
  · by_cases hbc : b ≤ c
    · by_cases hdb : d ≤ b
      · exact ⟨b, Or.inr ⟨hdb,by omega⟩, Or.inl ⟨by omega,hbc⟩⟩
      · exact ⟨d, Or.inr ⟨by omega,by omega⟩, Or.inl ⟨by omega,by omega⟩⟩
    · by_cases hdc : d ≤ c
      · exact ⟨c, Or.inr ⟨hdc,by omega⟩, Or.inr ⟨by omega,by omega⟩⟩
      · exact ⟨d, Or.inr ⟨by omega,by omega⟩, Or.inr ⟨by omega,by omega⟩⟩

def pairMax (v : Quad) : Int :=
  if crossA v.a v.b v.c v.d ≤ crossB v.a v.b v.c v.d
  then crossB v.a v.b v.c v.d else crossA v.a v.b v.c v.d

theorem crossA_lower (a b c d t : Int) :
    crossA a b c d ≤ cost (shift ⟨a,b,c,d⟩ t) := by
  have h₁ := difference_le a d t
  have h₂ := difference_le c b t
  simp only [crossA, cost, shift]
  omega

theorem crossB_lower (a b c d t : Int) :
    crossB a b c d ≤ cost (shift ⟨a,b,c,d⟩ t) := by
  have h₁ := difference_le b a t
  have h₂ := difference_le d c t
  simp only [crossB, cost, shift]
  omega

private theorem crossA_attain (a b c d : Int)
    (h : crossB a b c d ≤ crossA a b c d) :
    ∃ t, cost (shift ⟨a,b,c,d⟩ t) = crossA a b c d := by
  obtain ⟨z,h₁,h₂⟩ := overlap_of_longer_pairing a b c d h
  have h₃ := split_dist h₁
  have h₄ := split_dist h₂
  have h₅ := abs_swap b c
  refine ⟨-z, ?_⟩
  simp only [cost, shift, crossA]
  rw [show -z+a = a-z by omega, show -z+b = b-z by omega,
    show -z+c = c-z by omega, show -z+d = d-z by omega]
  omega

private theorem crossB_attain (a b c d : Int)
    (h : crossA a b c d ≤ crossB a b c d) :
    ∃ t, cost (shift ⟨a,b,c,d⟩ t) = crossB a b c d := by
  have h' : crossB b c d a ≤ crossA b c d a := by
    unfold crossA crossB at *
    omega
  obtain ⟨t,ht⟩ := crossA_attain b c d a h'
  refine ⟨t, ?_⟩
  simp only [cost, shift, crossA, crossB] at *
  omega

/-- The median objective is the maximum of the two adjacent-edge pairing
lower bounds. The proof supplies an intersecting interval witness. -/
theorem medianCost_eq_pairMax (v : Quad) : medianCost v = pairMax v := by
  cases v with
  | mk a b c d =>
    let v : Quad := ⟨a,b,c,d⟩
    let t := -(order v).b
    have ho := ordered v
    have ht : cost (shift v t) = medianCost v :=
      median_attained v t (by unfold t; omega) (by unfold t; omega)
    have hA := crossA_lower a b c d t
    have hB := crossB_lower a b c d t
    change crossA a b c d ≤ cost (shift v t) at hA
    change crossB a b c d ≤ cost (shift v t) at hB
    rw [ht] at hA hB
    change medianCost v = (if crossA a b c d ≤ crossB a b c d
      then crossB a b c d else crossA a b c d)
    by_cases h : crossA a b c d ≤ crossB a b c d
    · rw [ite_eq_left h]
      obtain ⟨q,hq⟩ := crossB_attain a b c d h
      have hl := median_lower v q
      change cost (shift v q) = crossB a b c d at hq
      rw [hq] at hl
      omega
    · rw [ite_eq_right h]
      obtain ⟨q,hq⟩ := crossA_attain a b c d (by omega)
      have hl := median_lower v q
      change cost (shift v q) = crossA a b c d at hq
      rw [hq] at hl
      omega

def parityMinimum (old new : Counts) : Int :=
  let d := delta old new
  let even := absZ d.a + absZ d.c
  let odd := absZ d.b + absZ d.d
  if even ≤ odd then odd else even

/-- Sharp bit-edit budget reduces to the two opposite-cell change sums,
provided supplied table totals agree. -/
theorem minimum_eq_parity (old new : Counts) (ht : old.total = new.total) :
    minimum old new = parityMinimum old new := by
  unfold minimum
  rw [medianCost_eq_pairMax]
  let v := offsets old new
  let q := delta old new
  have hbal : Balanced old new v := by
    have h := shifted_balanced ht 0
    change Balanced old new (shift v 0) at h
    have hv : shift v 0 = v := by cases v; simp [shift]
    rwa [hv] at h
  change v.a-v.d=q.a ∧ v.b-v.a=q.b ∧
    v.c-v.b=q.c ∧ v.d-v.c=q.d at hbal
  have hA : crossA v.a v.b v.c v.d = absZ q.a + absZ q.c := by
    unfold crossA
    rw [hbal.1,hbal.2.2.1]
  have hB : crossB v.a v.b v.c v.d = absZ q.b + absZ q.d := by
    unfold crossB
    rw [hbal.2.1,hbal.2.2.2]
  change (if crossA v.a v.b v.c v.d ≤ crossB v.a v.b v.c v.d
    then crossB v.a v.b v.c v.d else crossA v.a v.b v.c v.d) =
    (if absZ q.a + absZ q.c ≤ absZ q.b + absZ q.d
    then absZ q.b + absZ q.d else absZ q.a + absZ q.c)
  rw [hA,hB]

theorem schedule_parity_iff (old new : Counts) (k : Nat) :
    ScheduleFeasible old new k ↔ old.total = new.total ∧ parityMinimum old new ≤ (k : Int) := by
  rw [schedule_sharp, ledger_sharp]
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht, by rwa [minimum_eq_parity old new ht] at h⟩
  · rintro ⟨ht,h⟩
    exact ⟨ht, by rwa [minimum_eq_parity old new ht]⟩

end CancerLib.JointLabelParity
