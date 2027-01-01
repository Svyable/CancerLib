-- SPDX-License-Identifier: 0BSD
import CancerLib.TwoStageAudit
open CancerLib.TwoStageAudit

#print axioms CancerLib.TwoStageAudit.carry
#print axioms CancerLib.TwoStageAudit.extend
#print axioms CancerLib.TwoStageAudit.row
#print axioms CancerLib.TwoStageAudit.carry_sum
#print axioms CancerLib.TwoStageAudit.extend_sum
#print axioms CancerLib.TwoStageAudit.row_sum
#print axioms CancerLib.TwoStageAudit.coeff
#print axioms CancerLib.TwoStageAudit.carry_coeff_zero
#print axioms CancerLib.TwoStageAudit.carry_coeff_succ
#print axioms CancerLib.TwoStageAudit.extend_coeff_zero
#print axioms CancerLib.TwoStageAudit.extend_coeff_succ
#print axioms CancerLib.TwoStageAudit.binaryWeight
#print axioms CancerLib.TwoStageAudit.row_coeff
#print axioms CancerLib.TwoStageAudit.weighted
#print axioms CancerLib.TwoStageAudit.weighted_add
#print axioms CancerLib.TwoStageAudit.weighted_const
#print axioms CancerLib.TwoStageAudit.weighted_mono
#print axioms CancerLib.TwoStageAudit.Design
#print axioms CancerLib.TwoStageAudit.Design.total
#print axioms CancerLib.TwoStageAudit.Valid
#print axioms CancerLib.TwoStageAudit.Continues
#print axioms CancerLib.TwoStageAudit.Rejects
#print axioms CancerLib.TwoStageAudit.strictReading
#print axioms CancerLib.TwoStageAudit.strict_rule
#print axioms CancerLib.TwoStageAudit.strict_subset
#print axioms CancerLib.TwoStageAudit.continueIndicator
#print axioms CancerLib.TwoStageAudit.stopIndicator
#print axioms CancerLib.TwoStageAudit.rejectIndicator
#print axioms CancerLib.TwoStageAudit.rejectIndicator_le_one
#print axioms CancerLib.TwoStageAudit.strict_indicator_le
#print axioms CancerLib.TwoStageAudit.continueWeight
#print axioms CancerLib.TwoStageAudit.stopWeight
#print axioms CancerLib.TwoStageAudit.rejectNumerator
#print axioms CancerLib.TwoStageAudit.denominator
#print axioms CancerLib.TwoStageAudit.stage_partition
#print axioms CancerLib.TwoStageAudit.reject_bounded
#print axioms CancerLib.TwoStageAudit.strict_reject_le
#print axioms CancerLib.TwoStageAudit.expectedNumerator
#print axioms CancerLib.TwoStageAudit.expected_from_stop
#print axioms CancerLib.TwoStageAudit.expected_bounds
#print axioms CancerLib.TwoStageAudit.CapEligible
#print axioms CancerLib.TwoStageAudit.cap_mono
#print axioms CancerLib.TwoStageAudit.cap_excludes
#print axioms CancerLib.TwoStageAudit.Meets
#print axioms CancerLib.TwoStageAudit.Cheaper

namespace CancerLib.TwoStageAudit.Checks

/-- Small artificial fair-coin control: inclusive rejection at 1 is
different from strict rejection above 1. Expected observation counts
are 1 and 3/2, respectively. -/
theorem threshold_control :
    let d : Design := ⟨1,1,0,1,1⟩
    rejectNumerator d 1 1 = 2 ∧ rejectNumerator (strictReading d) 1 1 = 1 ∧
      denominator d 1 1 = 4 ∧ expectedNumerator d 1 1 = 2 ∧
      expectedNumerator (strictReading d) 1 1 = 3 := by
  decide

/-- Pascal weights for three independent binary outcomes. -/
theorem row_control : row 2 3 3 = [27,54,36,8] ∧ row 0 1 2 = [1,0,0] := by
  decide

/-- Historical aggregate table fixtures, not a design proposal.
See Orden, revision aef2b2e5, T1, Qin Table 2 compared to Mander–Thompson. -/
def printed1 : Design := ⟨18,24,6,11,18⟩
def alternative1 : Design := ⟨15,31,5,12,19⟩
def printed2 : Design := ⟨25,31,8,14,23⟩
def alternative2 : Design := ⟨24,39,8,15,25⟩

/- These inequalities reproduce the historical aggregate model comparison
only in an uncapped class. They do not prove a global optimum. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_one_comparison :
    Valid printed1 ∧ Valid alternative1 ∧
      Meets printed1 3 7 1 1 1 20 4 5 ∧
      Meets alternative1 3 7 1 1 1 20 4 5 ∧
      Cheaper 3 7 alternative1 printed1 ∧
      5 * rejectNumerator (strictReading printed1) 1 1 <
        4 * denominator printed1 1 1 := by
  unfold Valid Meets Cheaper
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_two_comparison :
    Valid printed2 ∧ Valid alternative2 ∧
      Meets printed2 3 7 1 1 1 20 9 10 ∧
      Meets alternative2 3 7 1 1 1 20 9 10 ∧
      Cheaper 3 7 alternative2 printed2 ∧
      10 * rejectNumerator (strictReading printed2) 1 1 <
        9 * denominator printed2 1 1 := by
  unfold Valid Meets Cheaper
  decide

/-- The two improving witnesses are excluded by a cap equal to their
respective printed totals. This does not establish capped optimality. -/
theorem cap_control :
    CapEligible 42 printed1 ∧ ¬ CapEligible 42 alternative1 ∧
      CapEligible 56 printed2 ∧ ¬ CapEligible 56 alternative2 := by
  unfold CapEligible Valid
  decide

end CancerLib.TwoStageAudit.Checks

#print axioms CancerLib.TwoStageAudit.Checks.threshold_control
#print axioms CancerLib.TwoStageAudit.Checks.row_control
#print axioms CancerLib.TwoStageAudit.Checks.printed1
#print axioms CancerLib.TwoStageAudit.Checks.alternative1
#print axioms CancerLib.TwoStageAudit.Checks.printed2
#print axioms CancerLib.TwoStageAudit.Checks.alternative2
#print axioms CancerLib.TwoStageAudit.Checks.row_one_comparison
#print axioms CancerLib.TwoStageAudit.Checks.row_two_comparison
#print axioms CancerLib.TwoStageAudit.Checks.cap_control
