# SPDX-License-Identifier: 0BSD
from pathlib import Path
import re
import sys

s = Path(sys.argv[1]).read_text()
names = 'sharp endpoints budget_iff audited_sharp report_iff report_unique completion_sharp completion_endpoints'.split()
targets = ['CancerLib.PairedDetection.' + name for name in names]
targets += ['CancerLib.Stratified.' + name for name in 'mass support bounds pooled lower_witness upper_witness pure_floor exchange fixed_min fixed_max'.split()]
targets += ["CancerLib.ReferenceCorrection.gap","CancerLib.ReferenceCorrection.CellFlip","CancerLib.ReferenceCorrection.cell_cost_lower","CancerLib.ReferenceCorrection.cell_bounds","CancerLib.ReferenceCorrection.cell_attained","CancerLib.ReferenceCorrection.cell_budget_iff","CancerLib.ReferenceCorrection.required","CancerLib.ReferenceCorrection.Corrected","CancerLib.ReferenceCorrection.corrected_sharp","CancerLib.ReferenceCorrection.required_interval","CancerLib.ReferenceCorrection.fixed_total_cost","CancerLib.ReferenceCorrection.corrected_feasible","CancerLib.ReferenceCorrection.least_budget","CancerLib.ReferenceCorrection.missed_marginal","CancerLib.ReferenceCorrection.missed_endpoints","CancerLib.ReferenceCorrection.zero_budget","CancerLib.ReferenceCorrection.Checks.swap_cost","CancerLib.ReferenceCorrection.Checks.separate_changes","CancerLib.ReferenceCorrection.Checks.truncated_count_rejected","CancerLib.ReferenceCorrection.Checks.empty_control"]
for n in targets:
    m = re.search("'" + re.escape(n) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", s)
    if not m:
        raise SystemExit('missing audit ' + n)
    if m[1] and set(re.split(r',\s*', m[1].strip())) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('unexpected axiom ' + n)
