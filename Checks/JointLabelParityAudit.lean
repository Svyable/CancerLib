-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelParity

open CancerLib.JointLabelLedger CancerLib.JointLabelSchedule CancerLib.JointLabelParity

#print axioms CancerLib.JointLabelParity.Between
#print axioms CancerLib.JointLabelParity.crossA
#print axioms CancerLib.JointLabelParity.crossB
#print axioms CancerLib.JointLabelParity.overlap_of_longer_pairing
#print axioms CancerLib.JointLabelParity.pairMax
#print axioms CancerLib.JointLabelParity.crossA_lower
#print axioms CancerLib.JointLabelParity.crossB_lower
#print axioms CancerLib.JointLabelParity.medianCost_eq_pairMax
#print axioms CancerLib.JointLabelParity.parityMinimum
#print axioms CancerLib.JointLabelParity.minimum_eq_parity
#print axioms CancerLib.JointLabelParity.schedule_parity_iff

namespace CancerLib.JointLabelParity.Checks

/-- Moving between opposite types costs two bit edits, not one. -/
theorem opposite_two : parityMinimum ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ = 2 := by decide

theorem adjacent_one : parityMinimum ⟨1,0,0,0⟩ ⟨0,1,0,0⟩ = 1 := by decide

theorem asymmetric_control : parityMinimum ⟨4,0,1,2⟩ ⟨0,3,2,2⟩ = 5 := by decide

theorem opposite_budget :
    ScheduleFeasible ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ 2 ∧
      ¬ ScheduleFeasible ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ 1 := by
  rw [schedule_parity_iff, schedule_parity_iff]
  decide

end CancerLib.JointLabelParity.Checks
#print axioms CancerLib.JointLabelParity.Checks.opposite_two
#print axioms CancerLib.JointLabelParity.Checks.adjacent_one
#print axioms CancerLib.JointLabelParity.Checks.asymmetric_control
#print axioms CancerLib.JointLabelParity.Checks.opposite_budget
