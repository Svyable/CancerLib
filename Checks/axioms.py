# SPDX-License-Identifier: 0BSD
from pathlib import Path
import re
import sys

s = Path(sys.argv[1]).read_text()
names = 'sharp endpoints budget_iff audited_sharp report_iff report_unique completion_sharp completion_endpoints'.split()
for name in names:
    n = 'CancerLib.PairedDetection.' + name
    m = re.search("'" + re.escape(n) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", s)
    if not m:
        raise SystemExit('missing audit ' + n)
    if m[1] and set(re.split(r',\s*', m[1].strip())) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('unexpected axiom ' + n)
