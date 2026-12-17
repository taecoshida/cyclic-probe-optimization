# PER-005-D6 R5 Lean proof artifacts (fixed 99 oriented pairs)

The statements use anchored four-point lag triples `(0,l,m,n)` with `0<l<m<n<24*b`. `Phase.lean` also handles arbitrary ordering and zero/coincident non-anchor lags for its one-probe lemma. The use of anchored triples represents translation normalization on the cyclic group; translation invariance for arbitrary unanchored probes on the stretched cycle is a mathematical reduction, not separately formalized here. The original 99-pair set is fixed exactly as in `Probe99Data.lean`; exhaustiveness of that set among all 24-bit cyclic collisions is not proved here.

## Verified Lean modules

- `SimonProbe.lean`, `Dilation.lean`, `Probe99Data.lean`, `Oriented.lean`, `OrientedStretch.lean`: copied verified prior results and recompiled (Lean 4.37.0, Std only, warnings as errors).
- `Phase.lean` gives `Simon.Stretch.phase_formula` and `existsSorted`, for arbitrary block stretch multiplier and lag ordering, with exact four consecutive phase coefficients, including ties and wraparound. 
- `FastScore.lean` gives `Simon.fastScore_correct`, a proved equivalent six-nibble count implementation (faster kernel evaluation).
- `TwoCore.lean`: `Oriented.Stretch.fast2_correct` is actual b=2 measurement equality to direct score formula, valid for every lag below 48.
- `TwoDraft.lean`: audited `optimal2` conditional on a precise finite list certificate (`allSlices`), `upper2` unconditional. This is not a complete b=2 lower bound by itself.
- `OneLower.lean`: `noOne`, `lowerAll`, `optimalBig` conditional on explicit `TemplateOK`; `upperBig` unconditional, b≥3. `Canonical.lean` (shared with D4) and `DataR6.lean` validate packed lookup data for r2,r0 by kernel.

FINAL SUCCESS: `CertR6.lean` and `TwoOpt.lean` both compiled exit 0; the former proves `templateOK6`, `noOne6`, and `optimalBig6`, the latter `allSlices2` and `optimal2Final`, unconditionally. The four `TwoCert0.lean` through `TwoCert3.lean` kernel-decided certificate slices all compiled exit 0. `UnifiedR6.lean` compiled exit 0, providing the unified unconditional theorem `Oriented.Stretch.optimalAll`: for every positive integer b, the least number of legal anchored four-point count probes distinguishing all fixed 99 pairs is 4 at b=1, 3 at b=2, and 2 at b>=3. Audit dependencies are only [propext, Classical.choice, Quot.sound] (no sorryAx or native-decide oracle). Compiler/audit logs accompany the source. Exclude the superseded exploratory `drafts` directory from the reproducible proof package.

Python `explore.py` independently calculates full 24^3 templates and all 16,215 anchored b=2 probes. Zero-support witnesses r2/r0 suffice for each template. Eight b=2 witnesses r2,r88,r66,r91,r94,r22,r32,r47 yield 37 masks. Maximal masks 46,89,102,149,170,197,202,210,233,252; no two have a union of all eight bits. The three upper-bound probes are (0,2,7,21),(0,2,10,19),(0,4,11,19). Python is supporting evidence only; proved conversions and Lean kernel checks are the formal certificate route.

