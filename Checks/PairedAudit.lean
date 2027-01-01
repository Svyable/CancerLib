-- SPDX-License-Identifier: 0BSD
import CancerLib.PairedDetection
open CancerLib.PairedDetection

#print axioms CancerLib.PairedDetection.sharp
#print axioms CancerLib.PairedDetection.endpoints
#print axioms CancerLib.PairedDetection.budget_iff
#print axioms CancerLib.PairedDetection.audited_sharp
#print axioms CancerLib.PairedDetection.report_iff
#print axioms CancerLib.PairedDetection.report_unique

example : Feasible 0 0 0 0 := by rw [sharp]; decide
example : ¬ Feasible 0 1 0 0 := by rw [sharp]; decide
example : ¬ Feasible 1 1 1 1 := by rw [sharp]; decide
example : Report 2 1 1 0 ∧ Report 2 1 1 2 := by
  exact ⟨⟨0,1,1,0,rfl,rfl,rfl,rfl⟩, ⟨1,0,0,1,rfl,rfl,rfl,rfl⟩⟩
example : ¬ Report 2 1 1 1 := by
  rw [report_iff]
  rintro ⟨m, _, h⟩
  omega
example : Audited 4 2 2 1 1 1 := by rw [audited_sharp]; decide
example : ¬ Audited 1 1 0 1 0 0 := by rw [audited_sharp]; decide

#print axioms CancerLib.PairedDetection.completion_sharp
#print axioms CancerLib.PairedDetection.completion_endpoints
example : Completion 1 0 0 0 ∧ Completion 1 0 0 1 := by
  exact completion_endpoints (by decide : 0 + 0 ≤ 1)
example : ¬ Completion 0 1 0 0 := by rw [completion_sharp]; decide
