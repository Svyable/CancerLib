#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
set -euo pipefail
python3 -B -m unittest discover -s registry
python3 -B registry/registry.py
grep -Fx 'leanprover/lean4:v4.36.0' lean-toolchain
lean --version | grep -F 'version 4.36.0'
if grep -Enw 'sorry|admit|axiom|native_decide' CancerLib.lean CancerLib/*.lean Checks/*.lean; then exit 1; fi
work=$(mktemp -d)
echo "Audit directory $work"
for mode in normal strict; do
  mkdir -p "$work/$mode"
  cp -R CancerLib CancerLib.lean Checks lakefile.toml lake-manifest.json lean-toolchain "$work/$mode/"
  (
    cd "$work/$mode"
    if [[ "$mode" == strict ]]; then
      printf '\n[leanOptions]\nwarningAsError = true\n' >> lakefile.toml
    fi
    lake build
    lake env lean -DwarningAsError=true -o PairedAudit.olean Checks/PairedAudit.lean | tee axioms.log
    lake env lean -DwarningAsError=true Checks/StratifiedAudit.lean | tee -a axioms.log
    mkdir -p .lake/build/lib/lean/Checks
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/ReferenceCorrectionAudit.olean Checks/ReferenceCorrectionAudit.lean | tee -a axioms.log
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/JointLabelLedgerAudit.olean Checks/JointLabelLedgerAudit.lean | tee -a axioms.log
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/JointLabelScheduleAudit.olean Checks/JointLabelScheduleAudit.lean | tee -a axioms.log
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/JointLabelParityAudit.olean Checks/JointLabelParityAudit.lean | tee -a axioms.log
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/JointLabelDirectTransportAudit.olean Checks/JointLabelDirectTransportAudit.lean | tee -a axioms.log
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/ThreeLabelMarginsAudit.olean Checks/ThreeLabelMarginsAudit.lean | tee -a axioms.log
    lake env lean -DwarningAsError=true --root=. -o .lake/build/lib/lean/Checks/TwoStageDesignAudit.olean Checks/TwoStageDesignAudit.lean | tee -a axioms.log
    python3 Checks/axioms.py axioms.log
    if [[ "$mode" == strict ]]; then
      lake env leanchecker --fresh CancerLib
      lake env leanchecker --fresh CancerLib.ReferenceCorrection
      lake env leanchecker --fresh Checks.ReferenceCorrectionAudit
      lake env leanchecker --fresh CancerLib.JointLabelLedger
      lake env leanchecker --fresh Checks.JointLabelLedgerAudit
      lake env leanchecker --fresh CancerLib.JointLabelSchedule
      lake env leanchecker --fresh Checks.JointLabelScheduleAudit
      lake env leanchecker --fresh CancerLib.JointLabelParity
      lake env leanchecker --fresh Checks.JointLabelParityAudit
      lake env leanchecker --fresh CancerLib.JointLabelDirectTransport
      lake env leanchecker --fresh Checks.JointLabelDirectTransportAudit
      lake env leanchecker --fresh CancerLib.ThreeLabelMargins
      lake env leanchecker --fresh Checks.ThreeLabelMarginsAudit
      lake env leanchecker --fresh CancerLib.TwoStageAudit
      lake env leanchecker --fresh Checks.TwoStageDesignAudit
    fi
  )
done
diff -u "$work/normal/axioms.log" "$work/strict/axioms.log"
{ python3 Checks/paired.py; python3 Checks/stratified.py; python3 Checks/reference_correction.py; python3 Checks/joint_label_ledger.py; python3 Checks/joint_label_schedule.py; python3 Checks/joint_label_parity.py; python3 Checks/joint_label_direct_transport.py; python3 Checks/three_label_margins.py; python3 Checks/two_stage_audit.py; } | tee "$work/python"
{ python3 -O Checks/paired.py; python3 -O Checks/stratified.py; python3 -O Checks/reference_correction.py; python3 -O Checks/joint_label_ledger.py; python3 -O Checks/joint_label_schedule.py; python3 -O Checks/joint_label_parity.py; python3 -O Checks/joint_label_direct_transport.py; python3 -O Checks/three_label_margins.py; python3 -O Checks/two_stage_audit.py; } | tee "$work/optimized"
diff -u "$work/python" "$work/optimized"
