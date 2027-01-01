-- SPDX-License-Identifier: 0BSD
import CancerLib.FixedK
open CancerLib.Stratified

#print axioms CancerLib.Stratified.mass
#print axioms CancerLib.Stratified.support
#print axioms CancerLib.Stratified.bounds
#print axioms CancerLib.Stratified.pooled
#print axioms CancerLib.Stratified.lower_witness
#print axioms CancerLib.Stratified.upper_witness

example : ¬ Row 1 0 1 0 0 0 := fun r => (Nat.lt_irrefl _) r.left
example : ¬ Row 1 1 0 0 0 0 := fun r => (Nat.lt_irrefl _) r.right
example : ¬ Row 0 1 1 0 0 0 := fun r => (Nat.lt_irrefl _) r.scale
example : ¬ Table 1 2 1 1 1 1 0 := by
  intro t
  have := support t
  omega
example : Table 1 2 2 1 1 1 1 := lower_witness 0 0 0
example : Table 2 2 3 2 1 2 4 := lower_witness 1 1 0
example : Table 2 2 3 2 1 5 1 := upper_witness 1 1 0
-- A one-stratum row defeats the proposed two-stratum cap.
example : Table 1 1 1 1 0 1 0 ∧ ¬ (1 ≤ (1+0-1)*1) :=
  ⟨.single ⟨by decide, by decide, by decide, rfl, rfl⟩, by decide⟩

#print axioms CancerLib.Stratified.pure_floor
#print axioms CancerLib.Stratified.exchange
#print axioms CancerLib.Stratified.fixed_min
#print axioms CancerLib.Stratified.fixed_max
example : Table 1 1 2 1 1 1 1 ∧ 1 < 2*1 :=
  ⟨.single ⟨by decide, by decide, by decide, rfl, rfl⟩, by decide⟩
example : ¬ Table 1 3 3 1 1 1 2 := by
  intro t
  have := support t
  omega
