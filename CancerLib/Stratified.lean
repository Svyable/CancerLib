-- SPDX-License-Identifier: 0BSD
import Init

/-!
Pooled standardization when group A has only misses. B has h hits and m
misses. A stratum has l members of A and h+m members of B. At a common
positive scale d, x and y are l times the B hit and miss proportions
multiplied by d. The standardized A minus B miss difference is
(d*h+x)/(d*(l+h+m)). Integer products avoid rounding.
-/
namespace CancerLib.Stratified

/-- A row requires actual overlap. Choose a scale divisible by every B
stratum size, or any other positive scale satisfying the two equations. -/
structure Row (d l h m x y : Nat) : Prop where
  scale : 0 < d
  left : 0 < l
  right : 0 < h + m
  hits : (h + m) * x = (d * h) * l
  misses : (h + m) * y = (d * m) * l

/-- Exactly k nonempty rows. Indices retain only additive sufficient totals. -/
inductive Table (d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | single {l h m x y} (r : Row d l h m x y) : Table d 1 l h m x y
  | cons {a b c u v k l h m x y} (r : Row d a b c u v)
      (t : Table d k l h m x y) :
      Table d (k+1) (a+l) (b+h) (c+m) (u+x) (v+y)

variable {d k l h m x y cap : Nat}

private theorem row_mass (r : Row d l h m x y) : x+y = d*l := by
  apply Nat.eq_of_mul_eq_mul_left r.right
  rw [Nat.mul_add, r.hits, r.misses, ← Nat.add_mul, ← Nat.mul_add,
    Nat.mul_comm d (h+m), Nat.mul_assoc]

theorem mass (t : Table d k l h m x y) : x + y = d*l := by
  induction t with
  | single r => exact row_mass r
  | cons r _ ih =>
    have he := row_mass r
    rw [Nat.mul_add]
    omega

private theorem row_bound (r : Row d l h m x y) (hc : h+m ≤ cap) :
    d*h ≤ cap*x ∧ d*m ≤ cap*y := by
  constructor
  · calc
      d*h ≤ (d*h)*l := Nat.le_mul_of_pos_right _ r.left
      _ = (h+m)*x := r.hits.symm
      _ ≤ cap*x := Nat.mul_le_mul_right _ hc
  · calc
      d*m ≤ (d*m)*l := Nat.le_mul_of_pos_right _ r.left
      _ = (h+m)*y := r.misses.symm
      _ ≤ cap*y := Nat.mul_le_mul_right _ hc

theorem support (t : Table d k l h m x y) : 1 ≤ k ∧ k ≤ l ∧ k ≤ h+m := by
  induction t with
  | single r => exact ⟨Nat.le_refl _, r.left, r.right⟩
  | cons r _ ih =>
    have hl := r.left
    have hr := r.right
    omega

private theorem row_floor (r : Row d l h m x y) :
    d ≤ x + d*m ∧ d ≤ y + d*h := by
  have e := row_mass r
  have a := Nat.le_mul_of_pos_right d r.left
  constructor
  · by_cases hm : m = 0
    · have z : y = 0 := Nat.eq_of_mul_eq_mul_left r.right
        (by rw [r.misses, hm]; simp)
      omega
    · have := Nat.le_mul_of_pos_right d (by omega : 0 < m)
      omega
  · by_cases hh : h = 0
    · have z : x = 0 := Nat.eq_of_mul_eq_mul_left r.right
        (by rw [r.hits, hh]; simp)
      omega
    · have := Nat.le_mul_of_pos_right d (by omega : 0 < h)
      omega

/-- At most m rows contain a B miss. Each remaining row gives x at
least one unit of the common scale. Exchange hits and misses for y. -/
theorem pure_floor (t : Table d k l h m x y) :
    d*k ≤ x + d*m ∧ d*k ≤ y + d*h := by
  induction t with
  | single r => rw [Nat.mul_one]; exact row_floor r
  | cons r _ ih =>
    have a := row_floor r
    simp only [Nat.mul_add, Nat.mul_one]
    omega

/-- Even without the stratum distribution, at most h+m-k+1 members of B
can be in any one stratum. Both inequalities use the same scale. -/
theorem bounds (t : Table d k l h m x y) (hc : h+m+1 ≤ cap+k) :
    d*h ≤ cap*x ∧ d*m ≤ cap*y := by
  induction t with
  | single r => exact row_bound r (by omega)
  | cons r t ih =>
    have ht := support t
    have hr := r.right
    have a := row_bound (cap := cap) r (by omega)
    have b := ih (by omega)
    simp only [Nat.mul_add]
    omega

/-- With at least two strata the same universal envelope holds whatever
the unknown number of strata. The companion score is the complement. -/
theorem pooled (t : Table d k l h m x y) (hk : 2 ≤ k) :
    (h+m)*(d*h) ≤ (h+m-1)*(d*h+x) ∧
    (h+m)*(d*m) ≤ (h+m-1)*(d*m+y) ∧
    (d*h+x)+(d*m+y) = d*(l+h+m) := by
  have hs := support t
  have hb := bounds (cap := h+m-1) t (by omega)
  have he := mass t
  have aux : ∀ z w : Nat, z ≤ (h+m-1)*w →
      (h+m)*z ≤ (h+m-1)*(z+w) := by
    intro z w hz
    rw [Nat.mul_add (h+m-1) z w]
    have eq : (h+m)*z = (h+m-1)*z + z := by
      calc
        _ = (h+m-1+1)*z := by rw [show h+m-1+1 = h+m by omega]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨aux _ _ hb.1, aux _ _ hb.2, ?_⟩
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Lower endpoint. The second stratum can absorb all remaining A members. -/
theorem lower_witness (a b c : Nat) :
    Table (b+c+1) 2 (a+2) (b+1) (c+1) (b+1) (c+(b+c+1)*(a+1)) := by
  let D := b+c+1
  have r : Row D 1 (b+1) c (b+1) c := by
    have e : b+1+c = D := by unfold D; omega
    exact ⟨by unfold D; omega, by decide, by omega, by rw [e, Nat.mul_one], by rw [e, Nat.mul_one]⟩
  have s : Row D (a+1) 0 1 0 (D*(a+1)) := by
    exact ⟨by unfold D; omega, by omega, by decide, by simp, by simp⟩
  have t := Table.cons r (Table.single s)
  rw [Nat.add_comm 1 (a+1), Nat.add_zero, Nat.add_zero] at t
  exact t

/-- Upper endpoint by exchanging B hit and miss labels. -/
theorem upper_witness (a b c : Nat) :
    Table (b+c+1) 2 (a+2) (b+1) (c+1) (b+(b+c+1)*(a+1)) (c+1) := by
  let D := b+c+1
  have r : Row D 1 b (c+1) b (c+1) := by
    have e : b+(c+1) = D := by unfold D; omega
    exact ⟨by unfold D; omega, by decide, by omega, by rw [e, Nat.mul_one], by rw [e, Nat.mul_one]⟩
  have s : Row D (a+1) 1 0 (D*(a+1)) 0 := by
    exact ⟨by unfold D; omega, by omega, by decide, by simp, by simp⟩
  have t := Table.cons r (Table.single s)
  rw [Nat.add_comm 1 (a+1), Nat.add_zero] at t
  exact t
end CancerLib.Stratified
