-- SPDX-License-Identifier: 0BSD
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Resistance transition systems and the bottleneck theorem

Provenance: this is CancerLib's native foundation module — it has no
single source leaf.  It is the Rule-30-genre invariant machinery of the
estate (finite state systems, reachability, and certificates that a
quantity cannot change) made general and reusable, pointed at a new
subject: escape from therapy.  The mathematics is elementary and is
proved here from scratch.

The model: a finite directed transition system over states `V` (read, in
the client application, as cell or genotype states) with step relation
`R`, and a designated *resistance set* `T` (a `Finset V`).  A node `v` is
a *bottleneck* for a starting state `s` if every path from `s` into `T`
passes through `v`.  The headline theorem `bottleneck_blocks` says that
blocking a bottleneck blocks all escape: in the system with `v` removed,
no state of `T` is reachable from `s`.  The converse
`bottleneck_of_not_reachable` also holds, so "bottleneck" is *exactly*
"single point whose removal disconnects `s` from resistance" — and the
final section makes the check decidable: reachability in a finite system
is computed by a `Finset` iteration (`reachFinset`), proved equal to
inductive reachability, which yields a `Decidable` instance for
`IsBottleneck` and lets the worked example be settled by `decide`.

The worked example is a five-state toy (sensitive, gatekeeper mutant,
bypass track, pathway reactivation, resistant) in which reactivation is a
bottleneck and the gatekeeper mutation is not.  It is an *illustrative
example of the definitions*, not biological data; no empirical claim is
made anywhere in this module.
-/

namespace CancerLib.Resistance

variable {V : Type*} (R : V → V → Prop)

/-- A path from `s` to `t`, represented by the list of states visited
after `s`: `IsPathFrom R s l t` means that starting at `s` and following
the states of `l` in order, each consecutive pair is related by `R`, and
the walk ends at `t`.  The empty list is the trivial path from `s` to
itself.  The full trajectory of the walk is `s :: l`. -/
def IsPathFrom : V → List V → V → Prop
  | s, [], t => s = t
  | s, x :: xs, t => R s x ∧ IsPathFrom x xs t

theorem isPathFrom_nil {s t : V} : IsPathFrom R s [] t ↔ s = t := Iff.rfl

theorem isPathFrom_cons {s x t : V} {xs : List V} :
    IsPathFrom R s (x :: xs) t ↔ R s x ∧ IsPathFrom R x xs t := Iff.rfl

/-- Paths concatenate. -/
theorem isPathFrom_append {s u t : V} {l₁ l₂ : List V}
    (h₁ : IsPathFrom R s l₁ u) (h₂ : IsPathFrom R u l₂ t) :
    IsPathFrom R s (l₁ ++ l₂) t := by
  induction l₁ generalizing s with
  | nil =>
    rw [isPathFrom_nil] at h₁
    subst h₁
    simpa using h₂
  | cons x xs ih =>
    rw [isPathFrom_cons] at h₁
    rw [List.cons_append, isPathFrom_cons]
    exact ⟨h₁.1, ih h₁.2⟩

/-- Reachability is the existence of a path. -/
theorem reachable_iff_isPathFrom {s t : V} :
    Relation.ReflTransGen R s t ↔ ∃ l, IsPathFrom R s l t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hr ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ [_], isPathFrom_append R hl ⟨hr, rfl⟩⟩
  · rintro ⟨l, hl⟩
    induction l generalizing s with
    | nil =>
      rw [isPathFrom_nil] at hl
      subst hl
      exact Relation.ReflTransGen.refl
    | cons x xs ih =>
      rw [isPathFrom_cons] at hl
      exact Relation.ReflTransGen.head hl.1 (ih hl.2)

/-- The relation obtained by deleting a node `v`: steps that neither
leave nor enter `v`. -/
def Avoids (v : V) : V → V → Prop := fun x y => R x y ∧ x ≠ v ∧ y ≠ v

/-- A path in a subrelation is a path in the relation. -/
theorem isPathFrom_mono {R' : V → V → Prop} (hm : ∀ x y, R' x y → R x y)
    {s t : V} {l : List V} (h : IsPathFrom R' s l t) : IsPathFrom R s l t := by
  induction l generalizing s with
  | nil =>
    rw [isPathFrom_nil] at h ⊢
    exact h
  | cons x xs ih =>
    rw [isPathFrom_cons] at h ⊢
    exact ⟨hm _ _ h.1, ih h.2⟩

/-- A path none of whose states is `v` is a path in the system with `v`
deleted. -/
theorem isPathFrom_avoids_of_forall_ne {v s t : V} {l : List V}
    (h : IsPathFrom R s l t) (hne : ∀ w ∈ s :: l, w ≠ v) :
    IsPathFrom (Avoids R v) s l t := by
  induction l generalizing s with
  | nil =>
    rw [isPathFrom_nil] at h ⊢
    exact h
  | cons x xs ih =>
    rw [isPathFrom_cons] at h ⊢
    refine ⟨⟨h.1, hne s List.mem_cons_self, hne x ?_⟩, ih h.2 ?_⟩
    · exact List.mem_cons_of_mem s List.mem_cons_self
    · intro w hw
      exact hne w (List.mem_cons_of_mem s hw)

/-- Every state of a `v`-avoiding path differs from `v` (the start state
is assumed different from `v`). -/
theorem forall_ne_of_isPathFrom_avoids {v s t : V} {l : List V}
    (h : IsPathFrom (Avoids R v) s l t) (hs : s ≠ v) :
    ∀ w ∈ s :: l, w ≠ v := by
  induction l generalizing s with
  | nil =>
    intro w hw
    simp only [List.mem_singleton] at hw
    rw [hw]
    exact hs
  | cons x xs ih =>
    rw [isPathFrom_cons] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hs
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact h.1.2.2
      · exact ih h.2 h.1.2.2 w (List.mem_cons_of_mem x hw)

/-- The endpoint of a path is one of its states. -/
theorem end_mem {s t : V} {l : List V} (h : IsPathFrom R s l t) : t ∈ s :: l := by
  induction l generalizing s with
  | nil =>
    rw [isPathFrom_nil] at h
    rw [h]
    exact List.mem_cons_self
  | cons x xs ih =>
    rw [isPathFrom_cons] at h
    exact List.mem_cons_of_mem s (ih h.2)

/-- `v` is a **bottleneck** for `s` with respect to the resistance set
`T` if every path from `s` to a state of `T` passes through `v`. -/
def IsBottleneck (T : Finset V) (v s : V) : Prop :=
  ∀ t ∈ T, ∀ l, IsPathFrom R s l t → v ∈ s :: l

/-- **The bottleneck theorem.**  If `v` is a bottleneck for `s` with
respect to the resistance set `T`, and `s ≠ v`, then blocking `v`
blocks all escape from `s`: no state of `T` is reachable from `s` in
the transition system with `v` deleted. -/
theorem bottleneck_blocks {T : Finset V} {v s : V} (hb : IsBottleneck R T v s)
    (hs : s ≠ v) : ∀ t ∈ T, ¬ Relation.ReflTransGen (Avoids R v) s t := by
  intro t ht hreach
  obtain ⟨l, hl⟩ := (reachable_iff_isPathFrom (Avoids R v)).mp hreach
  have hlR : IsPathFrom R s l t := isPathFrom_mono R (fun x y h => h.1) hl
  have hmem : v ∈ s :: l := hb t ht l hlR
  exact forall_ne_of_isPathFrom_avoids R hl hs v hmem rfl

/-- The converse: if no resistant state is reachable from `s` with `v`
deleted, then `v` is a bottleneck for `s`.  Together with
`bottleneck_blocks`, "bottleneck" is exactly "single point whose removal
disconnects `s` from the resistance set" (for `s ≠ v`). -/
theorem bottleneck_of_not_reachable {T : Finset V} {v s : V}
    (h : ∀ t ∈ T, ¬ Relation.ReflTransGen (Avoids R v) s t) :
    IsBottleneck R T v s := by
  intro t ht l hl
  by_contra hnot
  have hne : ∀ w ∈ s :: l, w ≠ v := fun w hw hweq => hnot (hweq ▸ hw)
  have hl' : IsPathFrom (Avoids R v) s l t := isPathFrom_avoids_of_forall_ne R hl hne
  exact h t ht ((reachable_iff_isPathFrom (Avoids R v)).mpr ⟨l, hl'⟩)

/-! ## Decidable reachability

Reachability in a finite system is decidable: iterate the one-step
expansion of a `Finset` of states `Fintype.card V` times.  The iteration
is proved sound and complete against `Relation.ReflTransGen`. -/

section DecidableReachability

variable [DecidableEq V] [Fintype V] [DecidableRel R]

/-- One step of the reachable-set expansion: the successors of a set of
states. -/
def succFinset (S : Finset V) : Finset V :=
  S.biUnion (fun x => Finset.univ.filter (R x))

/-- The inflationary expansion: a set together with its successors. -/
def stepFinset (S : Finset V) : Finset V := S ∪ succFinset R S

theorem mem_succFinset {S : Finset V} {y : V} :
    y ∈ succFinset R S ↔ ∃ x ∈ S, R x y := by
  simp [succFinset, Finset.mem_biUnion, Finset.mem_filter]

theorem mem_stepFinset {S : Finset V} {y : V} :
    y ∈ stepFinset R S ↔ y ∈ S ∨ ∃ x ∈ S, R x y := by
  simp [stepFinset, mem_succFinset]

theorem self_subset_stepFinset (S : Finset V) : S ⊆ stepFinset R S :=
  Finset.subset_union_left

theorem stepFinset_mono {S S' : Finset V} (h : S ⊆ S') :
    stepFinset R S ⊆ stepFinset R S' := by
  intro y hy
  rw [mem_stepFinset] at hy ⊢
  rcases hy with hy | ⟨x, hx, hrx⟩
  · exact Or.inl (h hy)
  · exact Or.inr ⟨x, h hx, hrx⟩

/-- Soundness: everything the iteration reaches is reachable. -/
theorem reflTransGen_of_mem_iterate {s : V} :
    ∀ (n : ℕ) (y : V), y ∈ (stepFinset R)^[n] {s} →
      Relation.ReflTransGen R s y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hy
    subst hy
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply', mem_stepFinset] at hy
    rcases hy with hy | ⟨x, hx, hrx⟩
    · exact ih y hy
    · exact (ih x hx).tail hrx

/-- Every reachable state appears at some finite stage of the
iteration. -/
theorem mem_iterate_of_reflTransGen {s y : V} (h : Relation.ReflTransGen R s y) :
    ∃ n, y ∈ (stepFinset R)^[n] {s} := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hr ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', mem_stepFinset]
    exact Or.inr ⟨_, hn, hr⟩

/-- The iteration is monotone in the number of steps. -/
theorem iterate_stepFinset_mono {s : V} {m n : ℕ} (hmn : m ≤ n) :
    (stepFinset R)^[m] {s} ⊆ (stepFinset R)^[n] {s} := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine Finset.Subset.trans ih ?_
    rw [Function.iterate_succ_apply']
    exact self_subset_stepFinset R _

/-- The iteration reaches a fixed point within `Fintype.card V` steps:
a strictly growing chain of subsets of a finite type cannot have more
than `Fintype.card V` strict inclusions. -/
theorem exists_fixed_point (s : V) :
    ∃ j ≤ Fintype.card V,
      stepFinset R ((stepFinset R)^[j] {s}) = (stepFinset R)^[j] {s} := by
  by_contra hcon
  push Not at hcon
  have hcard : ∀ j, j ≤ Fintype.card V →
      j + 1 ≤ ((stepFinset R)^[j] {s}).card := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have ih' := ih (Nat.le_of_succ_le hj)
      have hss : (stepFinset R)^[j] {s} ⊂ (stepFinset R)^[j + 1] {s} := by
        rw [Function.iterate_succ_apply']
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨self_subset_stepFinset R _, Ne.symm (hcon j (Nat.le_of_succ_le hj))⟩
      have hlt := Finset.card_lt_card hss
      omega
  have hfin := hcard (Fintype.card V) (le_refl _)
  have hle : ((stepFinset R)^[Fintype.card V] {s}).card ≤ Fintype.card V := by
    have h := Finset.card_le_card (Finset.subset_univ ((stepFinset R)^[Fintype.card V] {s}))
    rwa [Finset.card_univ] at h
  omega

/-- Iterating from a fixed point changes nothing. -/
theorem iterate_eq_of_fixed {S : Finset V} (h : stepFinset R S = S) :
    ∀ n, (stepFinset R)^[n] S = S := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]

/-- The computed reachable set: `Fintype.card V` expansion steps from
the singleton. -/
def reachFinset (s : V) : Finset V := (stepFinset R)^[Fintype.card V] {s}

/-- The iteration computes reachability exactly. -/
theorem reachable_iff_mem_reachFinset {s y : V} :
    Relation.ReflTransGen R s y ↔ y ∈ reachFinset R s := by
  constructor
  · intro h
    obtain ⟨j, hjN, hjfix⟩ := exists_fixed_point R s
    obtain ⟨n, hn⟩ := mem_iterate_of_reflTransGen R h
    unfold reachFinset
    rcases le_total n (Fintype.card V) with hle | hle
    · exact iterate_stepFinset_mono R hle hn
    · have h1 : (stepFinset R)^[n] {s} = (stepFinset R)^[j] {s} := by
        conv_lhs => rw [show n = (n - j) + j by omega]
        rw [Function.iterate_add_apply, iterate_eq_of_fixed R hjfix]
      have h2 : (stepFinset R)^[Fintype.card V] {s} = (stepFinset R)^[j] {s} := by
        conv_lhs => rw [show Fintype.card V = (Fintype.card V - j) + j by omega]
        rw [Function.iterate_add_apply, iterate_eq_of_fixed R hjfix]
      rw [h2, ← h1]
      exact hn
  · intro hy
    exact reflTransGen_of_mem_iterate R (Fintype.card V) _ hy

/-- Reachability in a finite system with decidable step relation is
decidable. -/
instance decidableReflTransGen (s t : V) :
    Decidable (Relation.ReflTransGen R s t) :=
  decidable_of_decidable_of_iff (reachable_iff_mem_reachFinset R).symm

instance decidableRel_avoids (v : V) : DecidableRel (Avoids R v) :=
  fun x y => inferInstanceAs (Decidable (R x y ∧ x ≠ v ∧ y ≠ v))

end DecidableReachability

/-- The bottleneck property is a finite check: it is equivalent to
"`s = v`, or no resistant state is reachable from `s` with `v`
deleted". -/
theorem isBottleneck_iff_check {T : Finset V} {v s : V} :
    IsBottleneck R T v s ↔
      (s = v ∨ ∀ t ∈ T, ¬ Relation.ReflTransGen (Avoids R v) s t) := by
  constructor
  · intro h
    by_cases hsv : s = v
    · exact Or.inl hsv
    · exact Or.inr (bottleneck_blocks R h hsv)
  · rintro (rfl | h)
    · intro t _ l _
      exact List.mem_cons_self
    · exact bottleneck_of_not_reachable R h

section BottleneckDecidable

variable [DecidableEq V] [Fintype V] [DecidableRel R]

/-- The bottleneck property is decidable. -/
instance decidableIsBottleneck {T : Finset V} (v s : V) :
    Decidable (IsBottleneck R T v s) :=
  decidable_of_decidable_of_iff (isBottleneck_iff_check R).symm

end BottleneckDecidable

/-! ## A worked example (illustrative, not data)

Five states: `sensitive`, a `gatekeeper` mutant, a `bypass` track,
pathway `reactivate`ion, and `resistant`.  Edges: sensitive → gatekeeper,
sensitive → bypass, gatekeeper → reactivate, bypass → reactivate,
reactivate → resistant.  Reactivation is a bottleneck for the sensitive
state with respect to `{resistant}` — every escape route reactivates the
pathway — while the gatekeeper mutation is not: the bypass track escapes
without it.  Both facts are decided by the decidability instances
above. -/

/-- The five states of the toy example. -/
inductive ToyState
  | sensitive
  | gatekeeper
  | bypass
  | reactivate
  | resistant
  deriving DecidableEq, Repr

instance : Fintype ToyState :=
  ⟨{ToyState.sensitive, ToyState.gatekeeper, ToyState.bypass,
    ToyState.reactivate, ToyState.resistant},
   by intro x; cases x <;> simp⟩

/-- Adjacency of the toy example, as a Boolean table. -/
def toyAdj : ToyState → ToyState → Bool
  | .sensitive, .gatekeeper => true
  | .sensitive, .bypass => true
  | .gatekeeper, .reactivate => true
  | .bypass, .reactivate => true
  | .reactivate, .resistant => true
  | _, _ => false

/-- The step relation of the toy example. -/
def toyStep (x y : ToyState) : Prop := toyAdj x y = true

instance : DecidableRel toyStep :=
  fun x y => inferInstanceAs (Decidable (toyAdj x y = true))

/-- Reactivation is a bottleneck: every escape from `sensitive` to
`resistant` passes through `reactivate`. -/
theorem toy_reactivate_is_bottleneck :
    IsBottleneck toyStep {ToyState.resistant} ToyState.reactivate
      ToyState.sensitive := by
  decide

/-- The gatekeeper mutation is not a bottleneck: the bypass track
reaches resistance without it. -/
theorem toy_gatekeeper_not_bottleneck :
    ¬ IsBottleneck toyStep {ToyState.resistant} ToyState.gatekeeper
      ToyState.sensitive := by
  decide

end CancerLib.Resistance
