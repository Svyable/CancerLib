-- SPDX-License-Identifier: 0BSD
import Init

/-!
# Sharp completion of three paired binary count margins

Classical finite contingency-table arithmetic for three observed binary
labels. No reference label is assumed biologically correct. The eight
cells are aggregate counts; all numerical fixtures use synthetic data.
-/

namespace CancerLib.ThreeLabelMargins

/-- For total n, single-positive counts a,b,c and pair-positive overlaps
ab,ac,bc, the three-way positive cell is t. The seven witnesses are the
three exact pair cells, three singleton cells, and the all-zero cell. -/
def Feasible (n a b c ab ac bc t : Nat) : Prop :=
  ∃ xab xac xbc xa xb xc x0 : Nat,
    t + xab = ab ∧ t + xac = ac ∧ t + xbc = bc ∧
    t + xab + xac + xa = a ∧
    t + xab + xbc + xb = b ∧
    t + xac + xbc + xc = c ∧
    t + xab + xac + xbc + xa + xb + xc + x0 = n

/-- The full feasibility test has seven linear inequalities, with explicit
nonnegative integer witnesses in the reverse direction. -/
theorem sharp (n a b c ab ac bc t : Nat) :
    Feasible n a b c ab ac bc t ↔
      t ≤ ab ∧ t ≤ ac ∧ t ≤ bc ∧
      ab + ac ≤ a + t ∧ ab + bc ≤ b + t ∧ ac + bc ≤ c + t ∧
      a + b + c + t ≤ n + ab + ac + bc := by
  constructor
  · rintro ⟨xab, xac, xbc, xa, xb, xc, x0, hab, hac, hbc, ha, hb, hc, hn⟩
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨ab - t, ac - t, bc - t, a + t - (ab + ac),
      b + t - (ab + bc), c + t - (ac + bc),
      n + ab + ac + bc - (a + b + c + t),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

def lower (a b c ab ac bc : Nat) : Nat :=
  max (ab + ac - a) (max (ab + bc - b) (ac + bc - c))

def upper (n a b c ab ac bc : Nat) : Nat :=
  min ab (min ac (min bc (n + ab + ac + bc - (a + b + c))))

/-- The guard prevents natural subtraction from treating a negative upper
endpoint as zero in inconsistent published margins. -/
theorem interval (n a b c ab ac bc t : Nat) :
    Feasible n a b c ab ac bc t ↔
      a + b + c ≤ n + ab + ac + bc ∧
        lower a b c ab ac bc ≤ t ∧ t ≤ upper n a b c ab ac bc := by
  rw [sharp]
  unfold lower upper
  omega

/-- Existence of any compatible three-way table is decidable from the
published one- and two-label margins alone. -/
theorem exists_iff (n a b c ab ac bc : Nat) :
    (∃ t, Feasible n a b c ab ac bc t) ↔
      a + b + c ≤ n + ab + ac + bc ∧
        lower a b c ab ac bc ≤ upper n a b c ab ac bc := by
  constructor
  · rintro ⟨t, ht⟩
    have h := (interval n a b c ab ac bc t).mp ht
    exact ⟨h.1, Nat.le_trans h.2.1 h.2.2⟩
  · intro h
    exact ⟨lower a b c ab ac bc,
      (interval n a b c ab ac bc _).mpr ⟨h.1, Nat.le_refl _, h.2⟩⟩

theorem endpoints (n a b c ab ac bc : Nat)
    (hg : a + b + c ≤ n + ab + ac + bc)
    (hLU : lower a b c ab ac bc ≤ upper n a b c ab ac bc) :
    Feasible n a b c ab ac bc (lower a b c ab ac bc) ∧
      Feasible n a b c ab ac bc (upper n a b c ab ac bc) := by
  exact ⟨(interval n a b c ab ac bc _).mpr ⟨hg, Nat.le_refl _, hLU⟩,
    (interval n a b c ab ac bc _).mpr ⟨hg, hLU, Nat.le_refl _⟩⟩

/-- If the first label is positive, the number missed by both other labels is
the singleton cell a+t-ab-ac. Its sharp range is the translated interval. -/
def JointMiss (n a b c ab ac bc m : Nat) : Prop :=
  ∃ t, Feasible n a b c ab ac bc t ∧ m + ab + ac = a + t

theorem joint_miss_interval (n a b c ab ac bc m : Nat) :
    JointMiss n a b c ab ac bc m ↔
      a + b + c ≤ n + ab + ac + bc ∧
      lower a b c ab ac bc ≤ upper n a b c ab ac bc ∧
      a + lower a b c ab ac bc - (ab + ac) ≤ m ∧
      m ≤ a + upper n a b c ab ac bc - (ab + ac) := by
  constructor
  · rintro ⟨t, ht, hm⟩
    have h := (interval n a b c ab ac bc t).mp ht
    omega
  · rintro ⟨hg, hLU, hml, hmu⟩
    have hl : ab + ac ≤ a + lower a b c ab ac bc := by
      unfold lower
      omega
    let t := m + ab + ac - a
    have ht : lower a b c ab ac bc ≤ t ∧ t ≤ upper n a b c ab ac bc ∧
        m + ab + ac = a + t := by
      dsimp [t]
      omega
    exact ⟨t, (interval n a b c ab ac bc t).mpr ⟨hg, ht.1, ht.2.1⟩, ht.2.2⟩

/-- A synthetic parity construction: every one-label and pair-label margin
agrees, while the unknown triple overlap and two-label joint miss differ. -/
theorem pairwise_insufficient :
    Feasible 4 2 2 2 1 1 1 0 ∧ Feasible 4 2 2 2 1 1 1 1 ∧
      JointMiss 4 2 2 2 1 1 1 0 ∧ JointMiss 4 2 2 2 1 1 1 1 := by
  have h0 : Feasible 4 2 2 2 1 1 1 0 :=
    (sharp 4 2 2 2 1 1 1 0).mpr (by omega)
  have h1 : Feasible 4 2 2 2 1 1 1 1 :=
    (sharp 4 2 2 2 1 1 1 1).mpr (by omega)
  exact ⟨h0, h1, ⟨0, h0, by omega⟩, ⟨1, h1, by omega⟩⟩

/-- The guard in interval cannot be dropped even if the truncated upper
endpoint is zero. -/
theorem truncation_falsifier :
    lower 1 1 1 0 0 0 = 0 ∧ upper 2 1 1 1 0 0 0 = 0 ∧
      ¬ Feasible 2 1 1 1 0 0 0 0 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [sharp]
  omega

/-- Number covered by at least one of three labels, with all one- and two-label
margins fixed. E.g. three observed outage footprints, without inventing their
unobserved triple intersection. -/
def UnionCount (n a b c ab ac bc u : Nat) : Prop :=
  ∃ t, Feasible n a b c ab ac bc t ∧ u + ab + ac + bc = a + b + c + t

theorem union_interval (n a b c ab ac bc u : Nat) :
    UnionCount n a b c ab ac bc u ↔
      a + b + c ≤ n + ab + ac + bc ∧
      lower a b c ab ac bc ≤ upper n a b c ab ac bc ∧
      a + b + c + lower a b c ab ac bc - (ab + ac + bc) ≤ u ∧
      u ≤ a + b + c + upper n a b c ab ac bc - (ab + ac + bc) := by
  constructor
  · rintro ⟨t, ht, hu⟩
    have h := (interval n a b c ab ac bc t).mp ht
    omega
  · rintro ⟨hg, hLU, hul, huu⟩
    have he := (endpoints n a b c ab ac bc hg hLU).1
    have hl := (sharp n a b c ab ac bc _).mp he
    have hbase : ab + ac + bc ≤ a + b + c + lower a b c ab ac bc := by
      omega
    let t := u + ab + ac + bc - (a + b + c)
    have ht : lower a b c ab ac bc ≤ t ∧ t ≤ upper n a b c ab ac bc ∧
        u + ab + ac + bc = a + b + c + t := by
      dsimp [t]
      omega
    exact ⟨t, (interval n a b c ab ac bc t).mpr ⟨hg, ht.1, ht.2.1⟩, ht.2.2⟩

theorem union_ambiguity : UnionCount 4 2 2 2 1 1 1 3 ∧
    UnionCount 4 2 2 2 1 1 1 4 := by
  exact ⟨⟨0, pairwise_insufficient.1, by omega⟩,
    ⟨1, pairwise_insufficient.2.1, by omega⟩⟩

end CancerLib.ThreeLabelMargins
