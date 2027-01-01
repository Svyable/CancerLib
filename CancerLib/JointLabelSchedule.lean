-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelLedger

/-!
# Realizing the optimal paired-label ledger by nonnegative count transfers

The verified four-point median cost chooses a circulation with an empty edge.
Removing that edge leaves a path. Orient the other edges by their signed flow;
execute all incoming transfers before outgoing transfers at each internal cell.
The finite three-edge sign cases below are an explicit scheduling certificate.

A move transfers an integer count on one adjacent-cell edge. Every intermediate
cell count is nonnegative. This is an aggregate integer-count schedule, not an
indexed-record matching proof or an empirical claim about either label.
-/

namespace CancerLib.JointLabelSchedule

open CancerLib.JointLabelLedger

def asQuad (x : Counts) : Quad := ⟨x.c00, x.c01, x.c11, x.c10⟩

def Nonnegative (s : Quad) : Prop := 0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.c ∧ 0 ≤ s.d

inductive Edge where
  | a | b | c | d

/-- Transfer on one cycle edge; sign indicates direction. -/
structure Move where
  edge : Edge
  amount : Int

def addQuad (u v : Quad) : Quad := ⟨u.a+v.a, u.b+v.b, u.c+v.c, u.d+v.d⟩

def moveFlow (m : Move) : Quad :=
  match m.edge with
  | .a => ⟨m.amount, 0, 0, 0⟩
  | .b => ⟨0, m.amount, 0, 0⟩
  | .c => ⟨0, 0, m.amount, 0⟩
  | .d => ⟨0, 0, 0, m.amount⟩

def applyFlow (s f : Quad) : Quad :=
  ⟨s.a - f.a + f.d, s.b - f.b + f.a, s.c - f.c + f.b, s.d - f.d + f.c⟩

def net : List Move → Quad
  | [] => ⟨0, 0, 0, 0⟩
  | m :: ms => addQuad (moveFlow m) (net ms)

def scheduleCost : List Move → Int
  | [] => 0
  | m :: ms => absZ m.amount + scheduleCost ms

/-- All visited aggregate cell counts, including endpoints, are nonnegative. -/
def SafeRun (s : Quad) : List Move → Quad → Prop
  | [], t => Nonnegative s ∧ s = t
  | m :: ms, t => Nonnegative s ∧ SafeRun (applyFlow s (moveFlow m)) ms t

theorem balanced_apply_iff (old new : Counts) (f : Quad) :
    Balanced old new f ↔ applyFlow (asQuad old) f = asQuad new := by
  simp only [Balanced, delta, applyFlow, asQuad, Quad.mk.injEq]
  omega

private theorem apply_add (s f g : Quad) :
    applyFlow (applyFlow s f) g = applyFlow s (addQuad f g) := by
  simp only [applyFlow, addQuad, Quad.mk.injEq]
  omega

theorem run_net {s t : Quad} {ms : List Move} (h : SafeRun s ms t) :
    applyFlow s (net ms) = t := by
  induction ms generalizing s with
  | nil =>
    have he : s = t := h.2
    rw [← he]
    cases s
    simp [net, applyFlow]
  | cons m ms ih =>
    have he := ih (s := applyFlow s (moveFlow m)) h.2
    rw [net, ← apply_add]
    exact he

private theorem abs_triangle (a b : Int) :
    absZ (a+b) ≤ absZ a + absZ b := by
  unfold absZ
  split <;> split <;> split <;> omega

private theorem cost_add_le (a b : Quad) : cost (addQuad a b) ≤ cost a + cost b := by
  have h0 := abs_triangle a.a b.a
  have h1 := abs_triangle a.b b.b
  have h2 := abs_triangle a.c b.c
  have h3 := abs_triangle a.d b.d
  simp only [cost, addQuad]
  omega

private theorem move_cost (m : Move) : cost (moveFlow m) = absZ m.amount := by
  cases m with
  | mk e a =>
    cases e <;> simp [moveFlow, cost, absZ]

theorem net_cost_le (ms : List Move) : cost (net ms) ≤ scheduleCost ms := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have h := cost_add_le (moveFlow m) (net ms)
    rw [move_cost] at h
    change cost (addQuad (moveFlow m) (net ms)) ≤ absZ m.amount + scheduleCost ms
    omega

/-- Every safe sequence of moves has a balanced net signed flow; arbitrary
backtracking cannot beat the median lower bound. -/
theorem schedule_lower {old new : Counts} {ms : List Move}
    (h : SafeRun (asQuad old) ms (asQuad new)) : minimum old new ≤ scheduleCost ms := by
  have hb := (balanced_apply_iff old new (net ms)).mpr (run_net h)
  obtain ⟨_, he⟩ := (balanced_iff old new (net ms)).mp hb
  have hc := median_lower (offsets old new) (net ms).d
  rw [← he] at hc
  exact Int.le_trans hc (net_cost_le ms)

private theorem abs_step (x : Int) (h : x ≠ 0) :
    absZ (x+1) + absZ (x-1) = 2 * absZ x := by
  unfold absZ
  split <;> split <;> split <;> omega

private theorem shifted_step (f : Quad)
    (ha : f.a ≠ 0) (hb : f.b ≠ 0) (hc : f.c ≠ 0) (hd : f.d ≠ 0) :
    cost (shift f 1) + cost (shift f (-1)) = 2 * cost f := by
  have e0 := abs_step f.a ha
  have e1 := abs_step f.b hb
  have e2 := abs_step f.c hc
  have e3 := abs_step f.d hd
  simp only [cost, shift]
  rw [show 1 + f.a = f.a + 1 by omega, show 1 + f.b = f.b + 1 by omega,
    show 1 + f.c = f.c + 1 by omega, show 1 + f.d = f.d + 1 by omega,
    show -1 + f.a = f.a - 1 by omega, show -1 + f.b = f.b - 1 by omega,
    show -1 + f.c = f.c - 1 by omega, show -1 + f.d = f.d - 1 by omega]
  omega

private theorem shift_twice (v : Quad) (s t : Int) :
    shift (shift v s) t = shift v (t+s) := by
  simp only [shift, Quad.mk.injEq]
  omega

/-- The right endpoint of the exact median interval has a zero coordinate.
This uses public optimality, not private details of the sorting network. If
none of the four offsets is zero there, the discrete second difference is
zero; both neighbors are weakly worse and the right neighbor cannot tie. -/
theorem median_zero_edge (v : Quad) :
    let f := shift v (-(order v).b)
    f.a = 0 ∨ f.b = 0 ∨ f.c = 0 ∨ f.d = 0 := by
  let t := -(order v).b
  let f := shift v t
  change f.a = 0 ∨ f.b = 0 ∨ f.c = 0 ∨ f.d = 0
  by_cases hz : f.a = 0 ∨ f.b = 0 ∨ f.c = 0 ∨ f.d = 0
  · exact hz
  · have ha : f.a ≠ 0 := fun e => hz (Or.inl e)
    have hb : f.b ≠ 0 := fun e => hz (Or.inr (Or.inl e))
    have hc : f.c ≠ 0 := fun e => hz (Or.inr (Or.inr (Or.inl e)))
    have hd : f.d ≠ 0 := fun e => hz (Or.inr (Or.inr (Or.inr e)))
    have ho := ordered v
    have he := median_attained v t (by unfold t; omega) (by unfold t; omega)
    have hs := shifted_step f ha hb hc hd
    change cost (shift (shift v t) 1) + cost (shift (shift v t) (-1)) =
      2 * cost (shift v t) at hs
    rw [shift_twice, shift_twice, he] at hs
    have hl := median_lower v (-1+t)
    have hr := median_lower v (1+t)
    have eq : cost (shift v (1+t)) = medianCost v := by omega
    have bad := ((median_eq_iff v (1+t)).mp eq).2
    exfalso
    unfold t at bad
    omega

/-- A balanced ledger with a zero edge has a safe aggregate schedule using
the other three edges at most once each. We split on the zero edge and on
the three remaining signs. Every listed order is topological for its
oriented path; safety itself is checked by integer arithmetic. -/
theorem zero_edge_schedule {old new : Counts} {f : Quad}
    (hf : Balanced old new f) (hz : f.a = 0 ∨ f.b = 0 ∨ f.c = 0 ∨ f.d = 0) :
    ∃ ms : List Move, SafeRun (asQuad old) ms (asQuad new) ∧
      net ms = f ∧ scheduleCost ms = cost f := by
  cases f with
  | mk a b c d =>
    simp only [Balanced, delta] at hf
    change a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 at hz
    rcases hz with ha | hb | hc | hd
    · by_cases h1 : 0 ≤ b <;> by_cases h2 : 0 ≤ c <;>
        by_cases h3 : 0 ≤ d
      · refine ⟨[⟨.b, b⟩, ⟨.c, c⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.c, c⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.c, c⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.d, d⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.c, c⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.c, c⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.b, b⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.c, c⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, ha]
        · simp [scheduleCost, cost, ha, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    · by_cases h1 : 0 ≤ c <;> by_cases h2 : 0 ≤ d <;>
        by_cases h3 : 0 ≤ a
      · refine ⟨[⟨.c, c⟩, ⟨.d, d⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.d, d⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.d, d⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.a, a⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.d, d⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.d, d⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.c, c⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.d, d⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hb]
        · simp [scheduleCost, cost, hb, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    · by_cases h1 : 0 ≤ d <;> by_cases h2 : 0 ≤ a <;>
        by_cases h3 : 0 ≤ b
      · refine ⟨[⟨.d, d⟩, ⟨.a, a⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.a, a⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.a, a⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.b, b⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.a, a⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.d, d⟩, ⟨.a, a⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.d, d⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.a, a⟩, ⟨.d, d⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hc]
        · simp [scheduleCost, cost, hc, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    · by_cases h1 : 0 ≤ a <;> by_cases h2 : 0 ≤ b <;>
        by_cases h3 : 0 ≤ c
      · refine ⟨[⟨.a, a⟩, ⟨.b, b⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.b, b⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.b, b⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.c, c⟩, ⟨.b, b⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.b, b⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.a, a⟩, ⟨.b, b⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.b, b⟩, ⟨.a, a⟩, ⟨.c, c⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · refine ⟨[⟨.c, c⟩, ⟨.b, b⟩, ⟨.a, a⟩], ?_, ?_, ?_⟩
        · simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
          omega
        · simp [net, addQuad, moveFlow, hd]
        · simp [scheduleCost, cost, hd, absZ, Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- The sharp median cost is attained by a safe aggregate integer schedule. -/
theorem optimal_schedule {old new : Counts} (ht : old.total = new.total) :
    ∃ ms : List Move, SafeRun (asQuad old) ms (asQuad new) ∧
      scheduleCost ms = minimum old new := by
  let v := offsets old new
  let t := -(order v).b
  let f := shift v t
  have hf : Balanced old new f := shifted_balanced ht t
  have hz : f.a = 0 ∨ f.b = 0 ∨ f.c = 0 ∨ f.d = 0 := median_zero_edge v
  have ho := ordered v
  have hcost : cost f = minimum old new :=
    median_attained v t (by unfold t; omega) (by unfold t; omega)
  obtain ⟨ms, hs, _, hc⟩ := zero_edge_schedule hf hz
  exact ⟨ms, hs, hc.trans hcost⟩

/-- Integer amount of a directional transfer of n records. -/
def signedAmount (forward : Bool) (n : Nat) : Int :=
  if forward then (n : Int) else -(n : Int)

/-- The state after j unit transfers on one fixed directed edge. -/
def unitState (s : Quad) (e : Edge) (forward : Bool) (j : Nat) : Quad :=
  applyFlow s (moveFlow ⟨e, signedAmount forward j⟩)

theorem unit_start (s : Quad) (e : Edge) (forward : Bool) :
    unitState s e forward 0 = s := by
  cases s
  cases e <;> cases forward <;> simp [unitState, signedAmount, applyFlow, moveFlow]

/-- Every partial integer transfer is safe when its original and final
states are nonnegative. Only one source decreases along this path. -/
theorem unit_prefix (s : Quad) (e : Edge) (forward : Bool) (n j : Nat)
    (hj : j ≤ n) (hs : Nonnegative s) (ht : Nonnegative (unitState s e forward n)) :
    Nonnegative (unitState s e forward j) := by
  cases e <;> cases forward
  all_goals simp [unitState, signedAmount, applyFlow, moveFlow, Nonnegative] at *
  all_goals omega

/-- Consecutive states differ by exactly one directed adjacent-cell count. -/
theorem unit_successor (s : Quad) (e : Edge) (forward : Bool) (j : Nat) :
    applyFlow (unitState s e forward j) (moveFlow ⟨e, signedAmount forward 1⟩) =
      unitState s e forward (j+1) := by
  cases e <;> cases forward
  all_goals simp [unitState, signedAmount, applyFlow, moveFlow, Quad.mk.injEq]
  all_goals omega

theorem unit_amount_cost (forward : Bool) : absZ (signedAmount forward 1) = 1 := by
  cases forward <;> decide

/-- A single safe aggregate move with directional magnitude n thus has an
explicit n-step count refinement. Each step has unit bit-edit cost. This
does not identify individual records across the whole schedule. -/
theorem unit_path (s : Quad) (e : Edge) (forward : Bool) (n : Nat)
    (hs : Nonnegative s) (ht : Nonnegative (unitState s e forward n)) :
    ∃ states : Nat → Quad, states 0 = s ∧ states n = unitState s e forward n ∧
      (∀ j, j ≤ n → Nonnegative (states j)) ∧
      (∀ j, j < n → applyFlow (states j) (moveFlow ⟨e, signedAmount forward 1⟩) =
        states (j+1)) ∧ absZ (signedAmount forward 1) = 1 := by
  exact ⟨unitState s e forward, unit_start s e forward, rfl,
    fun j hj => unit_prefix s e forward n j hj hs ht,
    fun j _ => unit_successor s e forward j, unit_amount_cost forward⟩

theorem signed_amount_repr (z : Int) : ∃ forward : Bool, ∃ n : Nat,
    signedAmount forward n = z := by
  cases z with
  | ofNat n => exact ⟨true, n, rfl⟩
  | negSucc n => exact ⟨false, n+1, rfl⟩

theorem signed_amount_cost (forward : Bool) (n : Nat) :
    absZ (signedAmount forward n) = (n : Int) := by
  cases forward
  · change absZ (-(n : Int)) = (n : Int)
    unfold absZ
    split <;> omega
  · change absZ (n : Int) = (n : Int)
    unfold absZ
    split <;> omega

/-- Every actual safe one-edge aggregate move has a unit-count refinement
with exactly its cost many transitions. In particular no fractional
transfer or borrowing from a negative intermediate cell is used. -/
theorem safe_move_units {s t : Quad} {m : Move} (h : SafeRun s [m] t) :
    ∃ forward : Bool, ∃ n : Nat, ∃ states : Nat → Quad,
      (n : Int) = absZ m.amount ∧ states 0 = s ∧ states n = t ∧
      (∀ j, j ≤ n → Nonnegative (states j)) ∧
      (∀ j, j < n → applyFlow (states j) (moveFlow ⟨m.edge, signedAmount forward 1⟩) =
        states (j+1)) := by
  obtain ⟨forward, n, hn⟩ := signed_amount_repr m.amount
  have hs : Nonnegative s := h.1
  have ht : Nonnegative (applyFlow s (moveFlow m)) := h.2.1
  have he : applyFlow s (moveFlow m) = t := h.2.2
  have hm : (⟨m.edge, signedAmount forward n⟩ : Move) = m := by
    rw [hn]
    cases m
    rfl
  have hg : unitState s m.edge forward n = t := by
    unfold unitState
    rw [hm]
    exact he
  have hu : Nonnegative (unitState s m.edge forward n) := by
    unfold unitState
    rw [hm]
    exact ht
  obtain ⟨states, h0, hN, hsafe, hstep, _⟩ := unit_path s m.edge forward n hs hu
  have hcost := signed_amount_cost forward n
  rw [hn] at hcost
  exact ⟨forward, n, states, hcost.symm, h0, hN.trans hg, hsafe, hstep⟩

def ScheduleFeasible (old new : Counts) (k : Nat) : Prop :=
  ∃ ms, SafeRun (asQuad old) ms (asQuad new) ∧ scheduleCost ms ≤ (k : Int)

/-- Budget feasibility of a safe aggregate path of integer transfers is exactly
the old verified median-ledger condition. No indexed-record bijection claimed. -/
theorem schedule_sharp (old new : Counts) (k : Nat) :
    ScheduleFeasible old new k ↔ LedgerFeasible old new k := by
  constructor
  · rintro ⟨ms, hs, hk⟩
    have hb := (balanced_apply_iff old new (net ms)).mpr (run_net hs)
    exact ⟨net ms, hb, Int.le_trans (net_cost_le ms) hk⟩
  · intro h
    obtain ⟨ht, hk⟩ := (ledger_sharp old new k).mp h
    obtain ⟨ms, hs, he⟩ := optimal_schedule ht
    exact ⟨ms, hs, by rw [he]; exact hk⟩

end CancerLib.JointLabelSchedule
