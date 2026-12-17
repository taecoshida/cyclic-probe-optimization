# Optimal separating probes under block dilation of cyclic words

AI-assisted mathematical research initiated by Tae Coshida. This is an inspectable public research note, not a peer-reviewed publication or a claim of priority.

## Statements

Let a list of P candidate pairs of binary cyclic words of common positive length n be specified. Replace each bit by b identical consecutive bits. A probe is a count of the intersection of h distinct cyclic shifts (h >= 2). Two candidates are separated by a probe when their counts differ.

For a quotient-lag template, order the fractional block phases; at the base length the h successive phase contrasts define its support, the candidate pairs on which at least one contrast is nonzero. Let c be the minimum set-cover size of these finite template supports (no cover if separation is impossible). Every b >= 1 needs at least c probes if a cover exists. For b >= P+h the achievable minimum is exactly c, including equivalence of cover existence. This is a sufficient bound, not a claim of a sharp general threshold.

Two separate exact fixed-dataset results, based on known collision examples from Jan Simon's 2017 thesis:

- For the 24 non-mirror oriented pairs, the best worst-pair absolute difference under a single legal four-point probe is floor(b/2) for b >= 2.
- For the fixed 99 rotation-only oriented pairs, the least legal four-point probe count is 4 when b=1, 3 when b=2, and 2 for every b>=3.

The fixed input pairs are part of the statements. We do not claim to have discovered the original collisions or enumerated every collision at the dilated length. These are not claims of general reconstruction of all binary words.

## Proof outline

Sort the residues modulo b of the lags. The actual count difference is a weighted sum of the successive base contrasts, with nonnegative integer weights totaling b, including zero weights. So a probe never separates a pair outside its template support. Conversely choose positive integer phase weights to realize distinct actual lags. Eliminate one weight. For each supported pair the resulting affine form in k=h-1 positive integer variables is nonzero. For a list of at most P nonzero affine forms, there is a positive integer assignment avoiding all their zeros with sum at most P+k: induct on k, separating forms with zero first coefficient; after choosing the remaining variables by induction, each remaining form forbids at most one value of the first variable. Choose that coordinate from 1 through one more than the number of remaining forms. When b>=P+h the eliminated weight is also positive. Thus each template support can be realized exactly by a legal probe, and the set-cover optimum is attained.

For the fixed 24 pairs, the upper margin certificate covers all 24^3 ordered base templates using three classes of arithmetic witnesses (zero row, two small summed rows, or a signed row plus omission rows). An explicit four-point probe attains floor(b/2) on every pair. For the fixed 99 pairs, exact kernel-checked finite certificates prove the b=1 and b=2 lower bounds and exclude all one-probe template choices; explicit probes attain the declared counts. Normalization bridges cover arbitrary legal lag lists, not solely anchored ordered probes.

## Related work and novelty under review

- J. Simon, [Reconstructing Colourings of Finite Groups](https://d-nb.info/1162499656/34), 2017, Example 3.15, pp. 108–111: source of the known 24-beat collision examples.
- P. Jaming and M. N. Kolountzakis, [Reconstruction of functions from their triple correlations](https://nyjm.albany.edu/j/2003/9-12.pdf), 2003.
- T. Keleti and M. N. Kolountzakis, [On the determination of sets by their triple correlation in finite cyclic groups](https://arxiv.org/abs/math/0603415), 2006; L. Pebody, [The Reconstructibility of Finite Abelian Groups](https://doi.org/10.1017/S0963548303005807), 2004. Reconstruction from complete decks is distinct from minimizing fixed separating measurements for specified pairs.
- R. Crowston et al., [Parameterized Study of the Test Cover Problem](https://arxiv.org/abs/1212.0117), 2012. The set-cover formulation is known.
- A. Bishnoi et al., [On Zeros of a Polynomial in a Finite Grid](https://community.middlebury.edu/~jschmitt/papers/AlonFuredi_August_20.pdf), 2015 preprint; [Exact Operator Inference with Minimal Data](https://doi.org/10.1137/25M1772484), Thm. A.2. Polynomial nonvanishing on grids and simplex interpolation are known ingredients.

The exact fixed-probe optimization statements and general stabilization statement were not located in the literature search conducted for this note. The interpolation, finite cover, and hyperplane avoidance techniques are known. Whether the precise results are already known, routine corollaries, or useful as a mathematical research note remains to be assessed. No empirical noise robustness or general deck-reconstruction claim is made.

## Verification / reproducibility

Lean 4.37.0, Std only. Main verified declarations:

- [generic/SharpMinimum.lean](generic/SharpMinimum.lean): PER.Generic.raw_minimum_stabilizes_sharper (general minimum equality); [generic/SharpRaw.lean](generic/SharpRaw.lean): raw_stabilization_sharper (cover existence equivalence and bound).
- [margin/lean/Complete.lean](margin/lean/Complete.lean): optimalMarginComplete (fixed 24 pairs).
- [oriented/lean/UnifiedR6.lean](oriented/lean/UnifiedR6.lean): Oriented.Stretch.optimalAll (fixed 99 pairs).
- [bridge/FixedRaw.lean](bridge/FixedRaw.lean) and [bridge/FixedOptimal.lean](bridge/FixedOptimal.lean): arbitrary raw lags, including raw_margin_upper and raw_optimal99_all.

Individual proof builds and audits are recorded in the included logs. No sorryAx or native-decide oracle in the final theorem audits. At the original publication, the convenience script combining modules into one clean run had not been run end-to-end by the project. A later AI-assisted review report described an end-to-end clean build and stated that the combined script passed (see below); raw logs have not been archived here. The fixed input and numerical certificates are kernel checked; Python is supporting evidence.

Run: `python rebuild_period_all.py --lean /path/to/lean`. Separate scripts: generic/rebuild.py, margin/Build.ps1, oriented/build.ps1. Some kernel checks can take several minutes. See the subdirectory READMEs for scope of intermediate statements; the bridge files discharge the normalization restriction identified in the oriented README.

The earlier independent [integer-distance graph research](https://github.com/taecoshida/mathematical-discoveries) is a different result and is not reproduced here.

## Subsequent AI-assisted review (2026-12-17)

The project coordinator received separate review reports from Grok and Claude. Claude reported clean Lean 4.37.0 compilation, independent checks that all 99 fixed pairs are triple-correlation collisions, and minimum probe counts 4, 3, 2, 2 for b=1–4; the reported 24-pair margin checks agreed for b=1–4. Grok found no obvious gap in the stated stabilization argument but did not rebuild Lean. These are reported AI-assisted checks, not human peer review, and raw scripts, logs and exact reviewed commit identifiers were not supplied. Claude could not inspect the cited Simon thesis itself, so the attribution of the fixed data still requires a source check. No novelty or general reconstruction conclusion follows.
