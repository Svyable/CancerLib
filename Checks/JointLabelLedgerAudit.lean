-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelLedger
open CancerLib.JointLabelLedger

#print axioms CancerLib.JointLabelLedger.Counts
#print axioms CancerLib.JointLabelLedger.Counts.total
#print axioms CancerLib.JointLabelLedger.ofPaired
#print axioms CancerLib.JointLabelLedger.ofPaired_total
#print axioms CancerLib.JointLabelLedger.ofPaired_margins
#print axioms CancerLib.JointLabelLedger.Quad
#print axioms CancerLib.JointLabelLedger.absZ
#print axioms CancerLib.JointLabelLedger.shift
#print axioms CancerLib.JointLabelLedger.cost
#print axioms CancerLib.JointLabelLedger.order
#print axioms CancerLib.JointLabelLedger.ordered
#print axioms CancerLib.JointLabelLedger.order_cost
#print axioms CancerLib.JointLabelLedger.medianCost
#print axioms CancerLib.JointLabelLedger.median_lower
#print axioms CancerLib.JointLabelLedger.median_attained
#print axioms CancerLib.JointLabelLedger.median_eq_iff
#print axioms CancerLib.JointLabelLedger.delta
#print axioms CancerLib.JointLabelLedger.Balanced
#print axioms CancerLib.JointLabelLedger.offsets
#print axioms CancerLib.JointLabelLedger.balanced_iff
#print axioms CancerLib.JointLabelLedger.shifted_balanced
#print axioms CancerLib.JointLabelLedger.minimum
#print axioms CancerLib.JointLabelLedger.LedgerFeasible
#print axioms CancerLib.JointLabelLedger.ledger_attained
#print axioms CancerLib.JointLabelLedger.ledger_sharp
#print axioms CancerLib.JointLabelLedger.paired_ledger_iff

namespace CancerLib.JointLabelLedger.Checks

/-- Neighboring cells differ by one binary label. -/
theorem adjacent_cost :
    LedgerFeasible ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ 1 ∧
      ¬ LedgerFeasible ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ 0 := by
  rw [ledger_sharp, ledger_sharp]
  decide

/-- Opposite cells need two edge edits; a budget of one cannot suffice. -/
theorem opposite_cost :
    LedgerFeasible ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ 2 ∧
      ¬ LedgerFeasible ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ 1 := by
  rw [ledger_sharp, ledger_sharp]
  decide

/-- A genuine flat median interval: both routes between opposite cells tie. -/
theorem flat_median :
    minimum ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 2 ∧
      cost (shift (offsets ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩) 0) = 2 ∧
      cost (shift (offsets ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩) (-1)) = 2 := by
  decide

/-- A changed number of records is never a feasible conservation ledger. -/
theorem wrong_total : ¬ LedgerFeasible ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ 10 := by
  rw [ledger_sharp]
  decide

theorem empty_control : LedgerFeasible ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ 0 := by
  rw [ledger_sharp]
  decide

end CancerLib.JointLabelLedger.Checks

#print axioms CancerLib.JointLabelLedger.Checks.adjacent_cost
#print axioms CancerLib.JointLabelLedger.Checks.opposite_cost
#print axioms CancerLib.JointLabelLedger.Checks.flat_median
#print axioms CancerLib.JointLabelLedger.Checks.wrong_total
#print axioms CancerLib.JointLabelLedger.Checks.empty_control
