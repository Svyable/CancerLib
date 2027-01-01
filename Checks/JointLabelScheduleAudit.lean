-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelSchedule

open CancerLib.JointLabelLedger CancerLib.JointLabelSchedule

#print axioms CancerLib.JointLabelSchedule.asQuad
#print axioms CancerLib.JointLabelSchedule.Nonnegative
#print axioms CancerLib.JointLabelSchedule.Edge
#print axioms CancerLib.JointLabelSchedule.Move
#print axioms CancerLib.JointLabelSchedule.addQuad
#print axioms CancerLib.JointLabelSchedule.moveFlow
#print axioms CancerLib.JointLabelSchedule.applyFlow
#print axioms CancerLib.JointLabelSchedule.net
#print axioms CancerLib.JointLabelSchedule.scheduleCost
#print axioms CancerLib.JointLabelSchedule.SafeRun
#print axioms CancerLib.JointLabelSchedule.balanced_apply_iff
#print axioms CancerLib.JointLabelSchedule.run_net
#print axioms CancerLib.JointLabelSchedule.net_cost_le
#print axioms CancerLib.JointLabelSchedule.schedule_lower
#print axioms CancerLib.JointLabelSchedule.median_zero_edge
#print axioms CancerLib.JointLabelSchedule.zero_edge_schedule
#print axioms CancerLib.JointLabelSchedule.optimal_schedule
#print axioms CancerLib.JointLabelSchedule.signedAmount
#print axioms CancerLib.JointLabelSchedule.unitState
#print axioms CancerLib.JointLabelSchedule.unit_start
#print axioms CancerLib.JointLabelSchedule.unit_prefix
#print axioms CancerLib.JointLabelSchedule.unit_successor
#print axioms CancerLib.JointLabelSchedule.unit_amount_cost
#print axioms CancerLib.JointLabelSchedule.unit_path
#print axioms CancerLib.JointLabelSchedule.signed_amount_repr
#print axioms CancerLib.JointLabelSchedule.signed_amount_cost
#print axioms CancerLib.JointLabelSchedule.safe_move_units
#print axioms CancerLib.JointLabelSchedule.ScheduleFeasible
#print axioms CancerLib.JointLabelSchedule.schedule_sharp

namespace CancerLib.JointLabelSchedule.Checks

/-- Opposite labels have a safe two-edge path at exact budget two. -/
theorem opposite_schedule :
    ScheduleFeasible ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ 2 ∧
      ¬ ScheduleFeasible ⟨1,0,0,0⟩ ⟨0,0,1,0⟩ 1 := by
  rw [schedule_sharp, schedule_sharp, ledger_sharp, ledger_sharp]
  decide

/-- One record flows toward the center from each side of the path.
The witnessed signed transfers are a=1, b=0, c=-1, d=0. -/
theorem crossing_signs :
    SafeRun (asQuad ⟨1,0,0,1⟩) [⟨.a, 1⟩, ⟨.c, -1⟩] (asQuad ⟨0,1,1,0⟩) ∧
      scheduleCost [⟨.a, 1⟩, ⟨.c, -1⟩] = minimum ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ := by
  simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
  decide

/-- Circulation conservation alone does not certify a safe execution order.
The second transfer cannot draw from an initially empty middle cell. -/
theorem bad_order :
    ¬ SafeRun (asQuad ⟨1,0,0,0⟩) [⟨.b, 1⟩, ⟨.a, 1⟩] (asQuad ⟨0,0,1,0⟩) := by
  simp only [SafeRun, Nonnegative, applyFlow, moveFlow, asQuad, Quad.mk.injEq]
  decide

theorem empty_schedule : SafeRun (asQuad ⟨0,0,0,0⟩) [] (asQuad ⟨0,0,0,0⟩) := by
  simp [SafeRun, Nonnegative, asQuad]

end CancerLib.JointLabelSchedule.Checks

#print axioms CancerLib.JointLabelSchedule.Checks.opposite_schedule
#print axioms CancerLib.JointLabelSchedule.Checks.crossing_signs
#print axioms CancerLib.JointLabelSchedule.Checks.bad_order
#print axioms CancerLib.JointLabelSchedule.Checks.empty_schedule
