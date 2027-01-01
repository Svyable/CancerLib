-- SPDX-License-Identifier: 0BSD
import Init

/-!
# Exact arithmetic for a two-stage binary-count decision audit

Independent integer-weight construction inspired by Tyler Satchel Orden,
"A machine-checked audit of two published tables of two-stage phase II
designs" (Zenodo DOI 10.5281/zenodo.25157510), and the MIT-licensed
Tyorden/trial-design-tables-lean revision
aef2b2e59811218eeae72012dcd6ee9e400bcad8. Classical two-stage binomial
design context: Simon (1989), Qin et al. (2020), Mander and Thompson (2010).
No donor code or external Lean package is imported.

The success and failure weights a,b are natural numbers, with a+b>0 for a
probability interpretation. Independent potential Bernoulli outcomes at
both stages give denominator (a+b)^(n1+n2). A dynamic weighted Pascal
row counts their exact numerator weights. A stopped path is counted with
all its latent second-stage outcomes, but contributes only n1 observations.
This is a conventional finite model audit, not actual trial advice.

Early futility uses <=, early rejection and final rejection use >=.
A separately named strict reading increments the latter two thresholds.
Sample-size eligibility and expected-size comparisons are distinct.
-/

namespace CancerLib.TwoStageAudit

/-- Extend a weighted Pascal row, carrying the previous coefficient. -/
def carry (a b prev : Nat) : List Nat → List Nat
  | [] => [a * prev]
  | x :: xs => (b*x + a*prev) :: carry a b x xs

def extend (a b : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (b*x) :: carry a b x xs

def row (a b : Nat) : Nat → List Nat
  | 0 => [1]
  | n+1 => extend a b (row a b n)

theorem carry_sum (a b prev : Nat) (xs : List Nat) :
    (carry a b prev xs).sum = a*prev + (a+b)*xs.sum := by
  induction xs generalizing prev with
  | nil => simp [carry]
  | cons x xs ih =>
    simp only [carry, List.sum_cons, ih, Nat.mul_add, Nat.add_mul]
    omega

theorem extend_sum (a b : Nat) (xs : List Nat) :
    (extend a b xs).sum = (a+b)*xs.sum := by
  cases xs with
  | nil => simp [extend]
  | cons x xs =>
    simp only [extend, List.sum_cons, carry_sum, Nat.mul_add, Nat.add_mul]
    omega

/-- Total binomial numerator mass. In particular no probability leaks from
the recurrence, including a zero success or failure weight. -/
theorem row_sum (a b n : Nat) : (row a b n).sum = (a+b)^n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row, extend_sum, ih, Nat.pow_succ, Nat.mul_comm]

/-- Zero outside the finite row, rather than saturated indexing. -/
def coeff : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k+1 => coeff xs k

theorem carry_coeff_zero (a b prev : Nat) (xs : List Nat) :
    coeff (carry a b prev xs) 0 = a*prev + b*coeff xs 0 := by
  cases xs <;> simp [carry, coeff, Nat.add_comm]

theorem carry_coeff_succ (a b prev : Nat) (xs : List Nat) (k : Nat) :
    coeff (carry a b prev xs) (k+1) = b*coeff xs (k+1) + a*coeff xs k := by
  induction xs generalizing prev k with
  | nil => simp [carry, coeff]
  | cons x xs ih =>
    cases k with
    | zero => simp [carry, coeff, carry_coeff_zero, Nat.add_comm]
    | succ k => simpa only [carry, coeff] using ih x k

theorem extend_coeff_zero (a b : Nat) (xs : List Nat) :
    coeff (extend a b xs) 0 = b*coeff xs 0 := by
  cases xs <;> simp [extend, coeff]

theorem extend_coeff_succ (a b : Nat) (xs : List Nat) (k : Nat) :
    coeff (extend a b xs) (k+1) = b*coeff xs (k+1) + a*coeff xs k := by
  cases xs with
  | nil => simp [extend, coeff]
  | cons x xs =>
    cases k with
    | zero => simp [extend, coeff, carry_coeff_zero, Nat.add_comm]
    | succ k => simpa only [extend, coeff] using carry_coeff_succ a b x xs k

/-- The direct weighted count recurrence for independent binary trials:
append a failure of weight b, or a success of weight a. -/
def binaryWeight (a b : Nat) : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => b * binaryWeight a b n 0
  | n+1, k+1 => b * binaryWeight a b n (k+1) + a * binaryWeight a b n k

/-- The efficient row agrees coefficient-by-coefficient with the direct
weighted Bernoulli count recurrence, including indices beyond n. -/
theorem row_coeff (a b n k : Nat) : coeff (row a b n) k = binaryWeight a b n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => simp only [row, extend_coeff_zero, ih, binaryWeight]
    | succ k => simp only [row, extend_coeff_succ, ih, binaryWeight]

/-- Weighted evaluation with list position as the success count. -/
def weighted : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => x * f 0 + weighted xs (fun k => f (k+1))

theorem weighted_add (xs : List Nat) (f g : Nat → Nat) :
    weighted xs (fun j => f j + g j) = weighted xs f + weighted xs g := by
  induction xs generalizing f g with
  | nil => simp [weighted]
  | cons x xs ih =>
    simp only [weighted, Nat.mul_add, ih]
    omega

theorem weighted_const (xs : List Nat) (c : Nat) :
    weighted xs (fun _ => c) = xs.sum*c := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    simp only [weighted, List.sum_cons, ih, Nat.add_mul]

theorem weighted_mono (xs : List Nat) (f g : Nat → Nat) (h : ∀ j, f j ≤ g j) :
    weighted xs f ≤ weighted xs g := by
  induction xs generalizing f g with
  | nil => simp [weighted]
  | cons x xs ih =>
    have hp := Nat.mul_le_mul_left x (h 0)
    have ht := ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j => h (j+1))
    exact Nat.add_le_add hp ht

/-- n2 is additional sample size, not total sample size. -/
structure Design where
  n1 : Nat
  n2 : Nat
  futile : Nat
  early : Nat
  final : Nat

def Design.total (d : Design) : Nat := d.n1+d.n2

/-- Canonical search class; early=n1+1 forbids early rejection. -/
def Valid (d : Design) : Prop :=
  0 < d.n1 ∧ 0 < d.n2 ∧ d.futile < d.early ∧ d.early ≤ d.n1+1

def Continues (d : Design) (x : Nat) : Prop := d.futile < x ∧ x < d.early

/-- Actual rejection event for potential stage counts x,y. -/
def Rejects (d : Design) (x y : Nat) : Prop :=
  d.futile < x ∧ (d.early ≤ x ∨ (x < d.early ∧ d.final ≤ x+y))

def strictReading (d : Design) : Design :=
  ⟨d.n1, d.n2, d.futile, d.early+1, d.final+1⟩

theorem strict_rule (d : Design) (x y : Nat) :
    Rejects (strictReading d) x y ↔
      d.futile < x ∧ (d.early < x ∨ (x ≤ d.early ∧ d.final < x+y)) := by
  change (d.futile < x ∧ (d.early + 1 ≤ x ∨
    (x < d.early + 1 ∧ d.final + 1 ≤ x + y))) ↔
    d.futile < x ∧ (d.early < x ∨ (x ≤ d.early ∧ d.final < x + y))
  omega

theorem strict_subset (d : Design) (x y : Nat) :
    Rejects (strictReading d) x y → Rejects d x y := by
  rw [strict_rule]
  unfold Rejects
  omega

/-- Explicit decidable event tests, not statistical estimators. -/
def continueIndicator (d : Design) (x : Nat) : Nat :=
  if d.futile < x ∧ x < d.early then 1 else 0

def stopIndicator (d : Design) (x : Nat) : Nat :=
  if d.futile < x ∧ x < d.early then 0 else 1

def rejectIndicator (d : Design) (x y : Nat) : Nat :=
  if d.futile < x ∧ (d.early ≤ x ∨ (x < d.early ∧ d.final ≤ x+y)) then 1 else 0

theorem rejectIndicator_le_one (d : Design) (x y : Nat) : rejectIndicator d x y ≤ 1 := by
  unfold rejectIndicator
  split <;> omega

theorem strict_indicator_le (d : Design) (x y : Nat) :
    rejectIndicator (strictReading d) x y ≤ rejectIndicator d x y := by
  by_cases h : Rejects (strictReading d) x y
  · have he := strict_subset d x y h
    unfold Rejects at h he
    simp [rejectIndicator, h, he]
  · unfold Rejects at h
    simp [rejectIndicator, h]

def continueWeight (d : Design) (a b : Nat) : Nat :=
  weighted (row a b d.n1) (continueIndicator d)

def stopWeight (d : Design) (a b : Nat) : Nat :=
  weighted (row a b d.n1) (stopIndicator d)

def rejectNumerator (d : Design) (a b : Nat) : Nat :=
  weighted (row a b d.n1) (fun x =>
    weighted (row a b d.n2) (rejectIndicator d x))

def denominator (d : Design) (a b : Nat) : Nat := (a+b)^d.total

theorem stage_partition (d : Design) (a b : Nat) :
    stopWeight d a b + continueWeight d a b = (a+b)^d.n1 := by
  unfold stopWeight continueWeight
  rw [← weighted_add]
  have he : (fun x => stopIndicator d x + continueIndicator d x) = fun _ => 1 := by
    funext x
    unfold stopIndicator continueIndicator
    split <;> simp_all
  rw [he, weighted_const, row_sum, Nat.mul_one]

theorem reject_bounded (d : Design) (a b : Nat) :
    rejectNumerator d a b ≤ denominator d a b := by
  have hinner (x : Nat) :
      weighted (row a b d.n2) (rejectIndicator d x) ≤ (a+b)^d.n2 := by
    have h := weighted_mono (row a b d.n2) (rejectIndicator d x) (fun _ => 1)
      (rejectIndicator_le_one d x)
    rw [weighted_const, row_sum, Nat.mul_one] at h
    exact h
  unfold rejectNumerator denominator Design.total
  have h := weighted_mono (row a b d.n1)
    (fun x => weighted (row a b d.n2) (rejectIndicator d x))
    (fun _ => (a+b)^d.n2) hinner
  rw [weighted_const, row_sum] at h
  rw [Nat.pow_add]
  exact h

/-- Strict thresholds can only decrease exact rejection probability at a
fixed Bernoulli weight pair; they need not preserve a lower power target. -/
theorem strict_reject_le (d : Design) (a b : Nat) :
    rejectNumerator (strictReading d) a b ≤ rejectNumerator d a b := by
  unfold rejectNumerator
  change weighted (row a b d.n1)
      (fun x => weighted (row a b d.n2) (rejectIndicator (strictReading d) x)) ≤ _
  apply weighted_mono
  intro x
  apply weighted_mono
  exact strict_indicator_le d x

/-- Expected observation count numerator has denominator (a+b)^n1.
The latent second-stage variables do not make stopped paths longer. -/
def expectedNumerator (d : Design) (a b : Nat) : Nat :=
  d.n1*(a+b)^d.n1 + d.n2*continueWeight d a b

theorem expected_from_stop (d : Design) (a b : Nat) :
    expectedNumerator d a b =
      d.n1*(a+b)^d.n1 + d.n2*((a+b)^d.n1 - stopWeight d a b) := by
  have h := stage_partition d a b
  have he : continueWeight d a b = (a+b)^d.n1 - stopWeight d a b := by omega
  unfold expectedNumerator
  rw [he]

theorem expected_bounds (d : Design) (a b : Nat) :
    d.n1*(a+b)^d.n1 ≤ expectedNumerator d a b ∧
      expectedNumerator d a b ≤ d.total*(a+b)^d.n1 := by
  have hp := stage_partition d a b
  have hle : continueWeight d a b ≤ (a+b)^d.n1 := by omega
  have hm := Nat.mul_le_mul_left d.n2 hle
  unfold expectedNumerator Design.total
  rw [Nat.add_mul]
  omega

/-- A common explicit cap is part of eligibility, never inferred from a
label such as optimal. -/
def CapEligible (cap : Nat) (d : Design) : Prop := Valid d ∧ d.total ≤ cap

theorem cap_mono {cap cap' : Nat} {d : Design} (h : cap ≤ cap') :
    CapEligible cap d → CapEligible cap' d := by
  intro hd
  exact ⟨hd.1, Nat.le_trans hd.2 h⟩

theorem cap_excludes {cap : Nat} {d : Design} (h : cap < d.total) :
    ¬ CapEligible cap d := by
  intro hd
  have := hd.2
  omega

/-- Cross-multiplied rejection limits at supplied null and alternative laws.
The four weights represent two independent artificial Bernoulli models.
The rejection lower target is power itself, not its complement.
This definition is separate from valid class/cap eligibility. -/
def Meets (d : Design) (a0 b0 a1 b1 errorNum errorDen powerNum powerDen : Nat) : Prop :=
  0 < a0+b0 ∧ 0 < a1+b1 ∧ 0 < errorDen ∧ 0 < powerDen ∧
    errorNum ≤ errorDen ∧ powerNum ≤ powerDen ∧
    rejectNumerator d a0 b0 * errorDen ≤ errorNum * denominator d a0 b0 ∧
    powerNum * denominator d a1 b1 ≤ rejectNumerator d a1 b1 * powerDen

/-- Exact expected-size comparison at the same supplied weight pair.
Positive total weight ensures cross multiplication is meaningful. -/
def Cheaper (a b : Nat) (candidate baseline : Design) : Prop :=
  0 < a+b ∧ expectedNumerator candidate a b * (a+b)^baseline.n1 <
    expectedNumerator baseline a b * (a+b)^candidate.n1

end CancerLib.TwoStageAudit
