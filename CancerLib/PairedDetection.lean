-- SPDX-License-Identifier: 0BSD
import Init

/-!
Native count formulation for paired binary assays.
Classical Frechet bounds with an optional audited subset and agreement check.
No assumption that the reference measures biological truth.
-/

namespace CancerLib.PairedDetection

/-- n pairs, r reference positives, p index positives, m reference-only.
The witnesses are joint positives, index-only, and joint negatives. -/
def Feasible (n r p m : Nat) : Prop :=
  ∃ h f z : Nat, h + m = r ∧ h + f = p ∧ h + m + f + z = n

/-- Every integer in the interval is attainable, even at degenerate margins. -/
theorem sharp (n r p m : Nat) :
    Feasible n r p m ↔ r ≤ n ∧ p ≤ n ∧ r - p ≤ m ∧ m ≤ min r (n - p) := by
  constructor
  · rintro ⟨h, f, z, hr, hp, hn⟩
    omega
  · intro hm
    exact ⟨r - m, p - (r - m), n - (m + p), by omega, by omega, by omega⟩

theorem endpoints {n r p : Nat} (hr : r ≤ n) (hp : p ≤ n) :
    Feasible n r p (r - p) ∧ Feasible n r p (min r (n - p)) := by
  rw [sharp, sharp]
  omega

/-- Exact guarantee for every linkage of valid margins. -/
theorem budget_iff {n r p : Nat} (hr : r ≤ n) (hp : p ≤ n) (b : Nat) :
    (∀ m, Feasible n r p m → m ≤ b) ↔ min r (n - p) ≤ b := by
  constructor
  · exact fun h => h _ (endpoints hr hp).2
  · exact fun h m hm => Nat.le_trans ((sharp n r p m).mp hm).2.2.2 h

/-- Known h joint positives and d misses have been audited among reference
positives. All remaining pairs, including reference negatives, are unresolved. -/
def Audited (n r p h d m : Nat) : Prop :=
  ∃ a f z : Nat, h + a + m = r ∧ h + a + f = p ∧
    h + a + m + f + z = n ∧ d ≤ m

theorem audited_sharp (n r p h d m : Nat) :
    Audited n r p h d m ↔ r ≤ n ∧ p ≤ n ∧ h + d ≤ r ∧
      max d (r - p) ≤ m ∧ m ≤ min (r - h) (n - p) ∧ h ≤ p := by
  constructor
  · rintro ⟨a, f, z, hr, hp, hn, hd⟩
    omega
  · intro hm
    exact ⟨r - m - h, p - (r - m), n - (m + p),
      by omega, by omega, by omega, by omega⟩

/-- Agreement is a count, before rounding percentages. -/
def Report (n r p g : Nat) : Prop :=
  ∃ h m f z : Nat, h + m = r ∧ h + f = p ∧ h + m + f + z = n ∧ h + z = g

/-- The balance identity avoids signed subtraction. It enforces parity
as well as the feasible range. -/
theorem report_iff (n r p g : Nat) :
    Report n r p g ↔ ∃ m, Feasible n r p m ∧ g + p + 2*m = n + r := by
  constructor
  · rintro ⟨h, m, f, z, hr, hp, hn, hg⟩
    exact ⟨m, ⟨h, f, z, hr, hp, hn⟩, by omega⟩
  · rintro ⟨m, ⟨h, f, z, hr, hp, hn⟩, he⟩
    exact ⟨h, m, f, z, hr, hp, hn, by omega⟩

theorem report_unique {n r p g x y : Nat}
    (hx : g + p + 2*x = n + r) (hy : g + p + 2*y = n + r) : x = y := by
  omega

/-- r reference positives, h observed detections and d observed misses.
Each unpaired reference positive is assigned one hypothetical binary outcome. -/
def Completion (r h d m : Nat) : Prop :=
  ∃ extraHits extraMisses : Nat, h + d + extraHits + extraMisses = r ∧
    d + extraMisses = m

theorem completion_sharp (r h d m : Nat) :
    Completion r h d m ↔ d ≤ m ∧ m + h ≤ r := by
  constructor
  · rintro ⟨a, b, hs, hm⟩
    omega
  · intro hb
    exact ⟨r - (m + h), m - d, by omega, by omega⟩

theorem completion_endpoints {r h d : Nat} (hv : h + d ≤ r) :
    Completion r h d d ∧ Completion r h d (r - h) := by
  rw [completion_sharp, completion_sharp]
  omega

end CancerLib.PairedDetection
