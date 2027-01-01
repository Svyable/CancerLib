-- SPDX-License-Identifier: 0BSD
import CancerLib.ThreeLabelMargins
open CancerLib.ThreeLabelMargins

namespace CancerLib.ThreeLabelMargins.Checks

theorem empty : Feasible 0 0 0 0 0 0 0 0 := (sharp _ _ _ _ _ _ _ _).mpr (by omega)

theorem forced : Feasible 3 3 2 1 2 1 1 1 ∧
    ¬ Feasible 3 3 2 1 2 1 1 0 := by
  constructor <;> rw [sharp] <;> omega

theorem inconsistent : ¬ (∃ t, Feasible 2 1 1 1 0 0 0 t) := by
  rw [exists_iff]
  omega

end CancerLib.ThreeLabelMargins.Checks

#print axioms CancerLib.ThreeLabelMargins.Feasible
#print axioms CancerLib.ThreeLabelMargins.sharp
#print axioms CancerLib.ThreeLabelMargins.lower
#print axioms CancerLib.ThreeLabelMargins.upper
#print axioms CancerLib.ThreeLabelMargins.interval
#print axioms CancerLib.ThreeLabelMargins.exists_iff
#print axioms CancerLib.ThreeLabelMargins.endpoints
#print axioms CancerLib.ThreeLabelMargins.JointMiss
#print axioms CancerLib.ThreeLabelMargins.joint_miss_interval
#print axioms CancerLib.ThreeLabelMargins.pairwise_insufficient
#print axioms CancerLib.ThreeLabelMargins.truncation_falsifier
#print axioms CancerLib.ThreeLabelMargins.UnionCount
#print axioms CancerLib.ThreeLabelMargins.union_interval
#print axioms CancerLib.ThreeLabelMargins.union_ambiguity
#print axioms CancerLib.ThreeLabelMargins.Checks.empty
#print axioms CancerLib.ThreeLabelMargins.Checks.forced
#print axioms CancerLib.ThreeLabelMargins.Checks.inconsistent
