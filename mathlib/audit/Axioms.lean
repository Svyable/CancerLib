-- SPDX-License-Identifier: 0BSD
import CancerLib

/-!
# Axiom audit

Run with `lake env lean audit/Axioms.lean`.  Every headline declaration
of the library must depend on exactly the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) or fewer — no `sorryAx`,
no custom axioms.
-/

-- Recovery / minimax
#print axioms CancerLib.Recovery.mem_feasible_iff
#print axioms CancerLib.Recovery.gap_ambiguity_at_max
#print axioms CancerLib.Recovery.hi_sub_lo_le_gap
#print axioms CancerLib.Recovery.diam_le_gap
#print axioms CancerLib.Recovery.minimax_lower
#print axioms CancerLib.Recovery.midpoint_attains
#print axioms CancerLib.Recovery.minimax_recovery
#print axioms CancerLib.Recovery.joint_feasible_le

-- Identification
#print axioms CancerLib.Identification.fiber_translation
#print axioms CancerLib.Identification.one_measurement_not_identified
#print axioms CancerLib.Identification.two_measurements_unique
#print axioms CancerLib.Identification.cramer_solution
#print axioms CancerLib.Identification.two_experiment_unique

-- Resistance transition systems
#print axioms CancerLib.Resistance.isPathFrom_append
#print axioms CancerLib.Resistance.reachable_iff_isPathFrom
#print axioms CancerLib.Resistance.bottleneck_blocks
#print axioms CancerLib.Resistance.bottleneck_of_not_reachable
#print axioms CancerLib.Resistance.reachable_iff_mem_reachFinset
#print axioms CancerLib.Resistance.toy_reactivate_is_bottleneck
#print axioms CancerLib.Resistance.toy_gatekeeper_not_bottleneck

-- Two-stage trials with unequal response chances
#print axioms CancerLib.Trials.exists_equal_inside
#print axioms CancerLib.Trials.exists_runMean_of_block
#print axioms CancerLib.Trials.measureReal_successes
#print axioms CancerLib.Trials.meanScore_le_of_worstTwo
#print axioms CancerLib.Trials.meanScore_le_of_worstTwo_of_le
#print axioms CancerLib.Trials.meanScore_le_equal
#print axioms CancerLib.Trials.meanScore_le_equal_9_17
#print axioms CancerLib.Trials.meanScore_le_equal_10_29
#print axioms CancerLib.Trials.meanScore_le_equal_13_43
#print axioms CancerLib.Trials.measureReal_callsActive_lt
#print axioms CancerLib.Trials.exists_drift_above
#print axioms CancerLib.Trials.randomOrder_le
#print axioms CancerLib.Trials.randomOrder_le_13_43

-- How long a tumour can be held at a tolerable size
#print axioms CancerLib.Resistance.TreatedCourse.duration_le
#print axioms CancerLib.Resistance.isGreatest_duration
#print axioms CancerLib.Resistance.exists_treatedCourse_iff
#print axioms CancerLib.Resistance.TreatedCourse.holdTime_le
#print axioms CancerLib.Resistance.TreatedCourse.duration_le_holdTime
#print axioms CancerLib.Resistance.isLeast_duration
#print axioms CancerLib.Resistance.holdTime_eq_add
#print axioms CancerLib.Resistance.exists_longer_than_holding
#print axioms CancerLib.Resistance.gompertz_longest
#print axioms CancerLib.Resistance.gompertz_shortest
#print axioms CancerLib.Resistance.gompertz_example
