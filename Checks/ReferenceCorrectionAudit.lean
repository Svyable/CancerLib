-- SPDX-License-Identifier: 0BSD
import CancerLib.ReferenceCorrection
open CancerLib.PairedDetection CancerLib.ReferenceCorrection

#print axioms CancerLib.ReferenceCorrection.gap
#print axioms CancerLib.ReferenceCorrection.CellFlip
#print axioms CancerLib.ReferenceCorrection.cell_cost_lower
#print axioms CancerLib.ReferenceCorrection.cell_bounds
#print axioms CancerLib.ReferenceCorrection.cell_attained
#print axioms CancerLib.ReferenceCorrection.cell_budget_iff
#print axioms CancerLib.ReferenceCorrection.required
#print axioms CancerLib.ReferenceCorrection.Corrected
#print axioms CancerLib.ReferenceCorrection.corrected_sharp
#print axioms CancerLib.ReferenceCorrection.required_interval
#print axioms CancerLib.ReferenceCorrection.fixed_total_cost
#print axioms CancerLib.ReferenceCorrection.corrected_feasible
#print axioms CancerLib.ReferenceCorrection.least_budget
#print axioms CancerLib.ReferenceCorrection.missed_marginal
#print axioms CancerLib.ReferenceCorrection.missed_endpoints
#print axioms CancerLib.ReferenceCorrection.zero_budget

namespace CancerLib.ReferenceCorrection.Checks

/-- Two records: a reference positive is moved from the index-negative
record to the index-positive record. Total positives stay one, but two flips
are necessary. Separate marginal bounds would miss the common budget. -/
theorem swap_cost :
    Corrected 2 1 1 1 1 0 2 ∧ ¬ Corrected 2 1 1 1 1 0 1 := by
  rw [corrected_sharp, corrected_sharp]
  simp only [PairedDetection.sharp, required, gap]
  decide

/-- Either one-direction edit alone fits budget one. The preceding swap
combines them and cannot use the same unit of budget twice. -/
theorem separate_changes :
    Corrected 2 1 1 1 0 0 1 ∧ Corrected 2 1 1 1 2 1 1 := by
  rw [corrected_sharp, corrected_sharp]
  simp only [PairedDetection.sharp, required, gap]
  decide

/-- Natural subtraction alone cannot certify a corrected missed count
greater than its corrected total. -/
theorem truncated_count_rejected : ¬ Corrected 2 1 1 1 0 1 10 := by
  rw [corrected_sharp]
  simp only [PairedDetection.sharp, required, gap]
  decide

/-- Empty observations are feasible at zero corrected counts for every budget,
but cannot contain a corrected positive. -/
theorem empty_control : Corrected 0 0 0 0 0 0 0 ∧ ¬ Corrected 0 0 0 0 1 0 5 := by
  rw [corrected_sharp, corrected_sharp]
  simp only [PairedDetection.sharp, required, gap]
  decide

end CancerLib.ReferenceCorrection.Checks

#print axioms CancerLib.ReferenceCorrection.Checks.swap_cost
#print axioms CancerLib.ReferenceCorrection.Checks.separate_changes
#print axioms CancerLib.ReferenceCorrection.Checks.truncated_count_rejected
#print axioms CancerLib.ReferenceCorrection.Checks.empty_control
