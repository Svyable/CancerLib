-- SPDX-License-Identifier: 0BSD
import CancerLib.Stratified

namespace CancerLib.Stratified
variable {d k l h m x y : Nat}

private theorem flipRow (r : Row d l h m x y) : Row d l m h y x := by
  exact ⟨r.scale, r.left, by rw [Nat.add_comm]; exact r.right,
    by rw [Nat.add_comm m h]; exact r.misses, by rw [Nat.add_comm m h]; exact r.hits⟩

theorem exchange (t : Table d k l h m x y) : Table d k l m h y x := by
  induction t with
  | single r => exact .single (flipRow r)
  | cons r _ ih => exact .cons (flipRow r) ih

private theorem pad (t : Table d k l h m x y) (hd : 0 < d) (n : Nat) :
    Table d (k+n) (l+n) h (m+n) x (y+d*n) := by
  induction n with
  | zero => simpa using t
  | succ n ih =>
    have r : Row d 1 0 1 0 d := ⟨hd, by decide, by decide, by simp, by simp⟩
    have s := Table.cons r ih
    simp only [Nat.zero_add, Nat.add_comm 1 (l+n), Nat.add_comm 1 (m+n),
      Nat.add_comm d (y+d*n)] at s
    rw [Nat.mul_succ, ← Nat.add_assoc y]
    exact s

/-- One of the two universal lower inequalities is tight. -/
theorem fixed_min (hk : 2 ≤ k) (hl : k ≤ l) (hh : 0 < h)
    (hm : 0 < m) (ho : k ≤ h+m) :
    ∃ d x y, 0 < d ∧ Table d k l h m x y ∧
      ((h+m+1-k)*x = d*h ∨ d*k = x+d*m) := by
  by_cases enough : k ≤ m+1
  · have s := pad (lower_witness (l-k) (h-1) (m+1-k)) (by omega) (k-2)
    rw [show 2+(k-2) = k by omega, show l-k+2+(k-2) = l by omega,
        show h-1+1 = h by omega, show m+1-k+1+(k-2) = m by omega,
        show h-1+(m+1-k)+1 = h+m+1-k by omega] at s
    refine ⟨_, _, _, ?_, s, Or.inl rfl⟩
    omega
  · have s := lower_witness (l-k) (h+m-k) 0
    simp only [Nat.add_zero] at s
    have a := pad s (by omega) (m-1)
    have b := exchange (pad (exchange a) (by omega) (k-m-1))
    rw [show 2+(m-1)+(k-m-1) = k by omega,
        show l-k+2+(m-1)+(k-m-1) = l by omega,
        show h+m-k+1+(k-m-1) = h by omega,
        show 1+(m-1) = m by omega] at b
    refine ⟨_, _, _, ?_, b, Or.inr ?_⟩
    · omega
    · let D := h+m-k+1
      have e := congrArg (fun n => D*n) (show k = 1+(k-m-1)+m by omega)
      simp only [Nat.mul_add, Nat.mul_one] at e
      exact e

/-- Attainment on the complementary score, hence the upper endpoint by mass. -/
theorem fixed_max (hk : 2 ≤ k) (hl : k ≤ l) (hh : 0 < h)
    (hm : 0 < m) (ho : k ≤ h+m) :
    ∃ d x y, 0 < d ∧ Table d k l h m x y ∧
      ((h+m+1-k)*y = d*m ∨ d*k = y+d*h) := by
  obtain ⟨d, y, x, hd, t, e⟩ := fixed_min hk hl hm hh (by omega)
  rw [Nat.add_comm m h] at e
  exact ⟨d, x, y, hd, exchange t, e⟩

end CancerLib.Stratified
