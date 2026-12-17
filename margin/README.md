# PER-005-D4 optimal single-probe margin

Target is the 24 nonmirror candidates (the six published Simon pairs and independent reversal choices for both sides), not all binary rhythmic words of period 24, not all length-24 3-deck collisions. For each integer stretch b>=2 repeat every original bit b times. Define the anchored four-point count in Dilation.lean.

For all legal anchored lags l,m,n<24b, at least one candidate pair has absolute difference at most floor(b/2). The explicitly constructed probe (2b+floor(b/2), 5b, 8b+floor(b/2)) has absolute difference at least floor(b/2) on every candidate pair. Therefore its worst-pair margin is optimal.

Proof decomposition:
- Dilation one_probe (lower bound construction).
- Phase existsSorted and phase_formula (arbitrary positive integer stretch and arbitrary legal anchored lags; sorted remainders yield four nonnegative integer weights totaling b, including ties and zero weights).
- Canonical: permutations and any choice of original anchor preserve base score, allowing compression of score data.
- Arithmetic: type A all-zero row, type B two rows with componentwise sum of absolute coefficients <=1, type C one signed pair row and four omission rows. These imply weighted margin <=floor(b/2).
- DataDefs / DataProof: packed canonical table with sentinel 0 for absent entries, one exact difference +25 for present cells; logical bridge to the original score.
- CertDefs / CertTable: 13,824 ordered quotient templates, packed witness indices. Witness classes A=11,808, B=1,728, C=288. Full checks assert row index and entry presence and the actual arithmetic witness condition. Python generator tracks 2,775 unique score-difference entries, 392 nonzero.
- Conditional: actual score and phase bridge, with just the finite certificate as explicit premise.
- Complete: optimalMarginComplete proves both bounds by discharging that premise with certificate from CertTable.

VERIFIED: DataProof, CertTable, Conditional, Complete compiled successfully in Lean 4.37.0. Final theorem optimalMarginComplete audited [propext, Classical.choice, Quot.sound]; no sorryAx, no native_decide, all finite computations are decide +kernel. See logs/complete.txt.

Build.ps1 lists the authoritative module order for an independent clean rebuild. Development variants Data.lean, Cert.lean, CertProof.lean, Optimal.lean, ProofTest and Check*.lean are not needed. No reliance on the Python generator or its output apart from the kernel-checked numerical constants.
