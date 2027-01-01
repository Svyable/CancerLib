-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelDirectTransport
open CancerLib.JointLabelLedger CancerLib.JointLabelDirectTransport

namespace CancerLib.JointLabelDirectTransport.Checks

theorem opposite_two :
    (fullDirect ⟨2,0,0,0⟩ ⟨0,0,2,0⟩).changed = 2 ∧
    (fullDirect ⟨2,0,0,0⟩ ⟨0,0,2,0⟩).bitCost = 4 := by decide

theorem cross_two :
    (fullDirect ⟨2,0,0,0⟩ ⟨0,2,0,0⟩).changed = 2 ∧
    (fullDirect ⟨2,0,0,0⟩ ⟨0,2,0,0⟩).bitCost = 2 := by decide

theorem retention :
    (fullDirect ⟨2,1,3,2⟩ ⟨2,1,3,2⟩).changed = 0 ∧
    (fullDirect ⟨2,1,3,2⟩ ⟨2,1,3,2⟩).bitCost = 0 := by decide

theorem mixed_matrix :
    ∃ p : Transport, p.ok (oldEven ⟨2,1,3,2⟩) (oldOdd ⟨2,1,3,2⟩)
      (oldEven ⟨0,3,4,1⟩) (oldOdd ⟨0,3,4,1⟩) ∧
      p.changed = 3 ∧ p.bitCost = 3 := by
  refine ⟨fullDirect ⟨2,1,3,2⟩ ⟨0,3,4,1⟩,fullDirect_ok _ _ (by decide),?_⟩
  decide

end CancerLib.JointLabelDirectTransport.Checks

#print axioms CancerLib.JointLabelDirectTransport.Pair.total_add
#print axioms CancerLib.JointLabelDirectTransport.Pair.total_sub
#print axioms CancerLib.JointLabelDirectTransport.Block.rows_total
#print axioms CancerLib.JointLabelDirectTransport.Block.cols_total
#print axioms CancerLib.JointLabelDirectTransport.fill_mass
#print axioms CancerLib.JointLabelDirectTransport.fill_fits
#print axioms CancerLib.JointLabelDirectTransport.fill_exhausts
#print axioms CancerLib.JointLabelDirectTransport.remaining_balance
#print axioms CancerLib.JointLabelDirectTransport.construct_ok
#print axioms CancerLib.JointLabelDirectTransport.transport_total
#print axioms CancerLib.JointLabelDirectTransport.direct_ok
#print axioms CancerLib.JointLabelDirectTransport.direct_no_diagonal
#print axioms CancerLib.JointLabelDirectTransport.direct_costs
#print axioms CancerLib.JointLabelDirectTransport.full_lower
#print axioms CancerLib.JointLabelDirectTransport.fullDirect_ok
#print axioms CancerLib.JointLabelDirectTransport.fullDirect_costs
#print axioms CancerLib.JointLabelDirectTransport.simultaneous_minimum
#print axioms CancerLib.JointLabelDirectTransport.Checks.opposite_two
#print axioms CancerLib.JointLabelDirectTransport.Checks.cross_two
#print axioms CancerLib.JointLabelDirectTransport.Checks.retention
#print axioms CancerLib.JointLabelDirectTransport.Checks.mixed_matrix
