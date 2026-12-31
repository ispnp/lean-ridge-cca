# Gaussian spectral limits and local eigenvalue counts for ridge CCA

This Lean 4.36 package combines PaperLib's Gaussian spectral limits with the
manuscript proofs used in Proposition C.2.

* `RidgeCCA.canonicalGaussianGramLimits` gives convergence in probability of
  the largest observation Gram eigenvalue and of the empirical spectral
  integral for each bounded continuous test function. The sample size may
  follow any diverging sequence. Known means and sample centering both use the
  original divisor. The feature-to-sample ratio has a positive limit.
* `RidgeCCA.SphericalDesign.canonicalBulk_schurMinEigenvalue_fixedOffset`
  controls the smallest Schur eigenvalue at each fixed signed offset from the
  sample center, for either centering convention. It assumes the signed
  Gaussian Fan–Johnstone left-edge estimate. Its proof supplies both Gram
  limits from PaperLib.
* [`RidgeCCA.SphericalDesign.canonicalBulk_leadingRoot_confinement`](GaussianRootConfinement.lean)
  proves that the largest Gaussian noise root differs from the empirical
  conditional edge by `O_P(N^(-2/3))`. Both aspect ratios and both ridge
  penalties converge to positive limits. Known means and sample centering
  use the same divisor `N` and the same Fan–Johnstone hypothesis.
* [`RidgeCCA.SphericalDesign.canonicalBulk_conditionalStieltjes_sqrt`](GaussianStieltjesBound.lean)
  bounds the imaginary part of the conditional deterministic Stieltjes
  transform at the empirical center by a constant times the square root of
  the imaginary part of the spectral argument. The bound holds on a common
  event with probability tending to one for both centerings and all widths
  between `1/N` and a fixed positive constant. Its Gaussian Gram inputs
  come from PaperLib.
* [`RidgeCCA.SphericalDesign.canonicalBulk_conditionalAveragedLocalLaw`](GaussianAveragedLocalLaw.lean)
  compares the empirical Schur trace to this transform on a typical event
  determined by the second view. It takes the Gaussian averaged estimate of
  Fan and Johnstone’s Theorem 3.5 as an explicit hypothesis. The companion
  supplies the second-view Gram limits and keeps the original covariance divisor.
* [`RidgeCCA.SphericalDesign.canonicalBulk_conditionalSchur_dyadic_count`](GaussianAveragedLocalLaw.lean)
  bounds the number of Schur eigenvalues in each window `[-CR, CR]` by
  `K N R^(3/2) + N^ε`. A single event covers all dyadic radii and both
  centering conventions. The smallest width must be at least `N^(-1+a)` for
  some fixed `a > 0`.
* [`RidgeCCA.SphericalDesign.canonicalBulk_localPencilCount`](GaussianLocalPencilCount.lean)
  gives the local pencil count assumed in Lemma C.1. With probability tending
  to one, the empirical edge lies within the bandwidth of the leading root
  and the count holds at every radius from the bandwidth to a fixed upper
  radius. This applies to both centerings on the same sample. The bandwidth
  tends to zero and dominates `N^(-2/3)`. The two external inputs are the
  Gaussian left-edge estimate and averaged local law of Fan and Johnstone.

In [the Gaussian truncation theorem](GaussianWeightedTruncation.lean),
these same two hypotheses give the weighted trace bound in equation (sm-tail).
For either centering and every ordered eigenbasis, the supremum over levels at
or above the largest noise root is at most
`64 K √τ + 3 N^(ε−1)/η`. The event is common to all cutoffs
`η ≤ τ < R₀/8`. The weights are the two fitted scores' empirical covariance
matrices, and the divisor is the original sample size for both centerings.
[The bandwidth lemmas](GaussianTruncationBandwidths.lean) check the quartic
and power examples along any sequence of sample sizes tending to infinity.

## The trace at a random level

[The Gaussian random-level theorem](GaussianRandomLevelTrace.lean) applies the count
and truncation estimates to the noise trace in Lemma C.3. It takes the global
matrix weak law as an explicit argument. For the ordinary sequence of positive
sample sizes the [manuscript proof](../ridge_cca_v20/RidgeCCA/GaussianCommonWeakLimitAtSize.lean)
supplies that argument for the same projected Gram matrices. The two packages
use [one definition of the weak law](../ridge_cca_v20/RidgeCCA/MatrixWeakLimitAtSize.lean).

The [assembled manuscript theorem](../ridge_cca_v20/RidgeCCA/GaussianRandomLevelFromGram.lean)
checks the local estimates, global weak law, and cutoff removal together on
Lean 4.35. It uses two Fan–Johnstone estimates and the standard Gaussian marginal
Gram limit. This companion proves the latter as `standardGaussianFeatureGramLimits`.
In the manuscript theorem the common measure is fixed before all choices of
bandwidth and random level.

The [boundary estimate](../ridge_cca_v20/RidgeCCA/RandomLevelBoundary.lean) bounds
the limiting trace mass of `[e−r,e]` by a constant times `r√r`. This makes the
inverse kernel integrable at `e`. The [cutoff removal proof](../ridge_cca_v20/RidgeCCA/RandomLevelTraceLimit.lean)
works for any given limiting measure, and the evaluation level may depend on
the data used to fit the pencil. Both packages check these two proofs from the
same source files.

The first two results are in [`GaussianSchurLimits.lean`](GaussianSchurLimits.lean).
For the confinement result, [`GaussianSchurCenter.lean`](GaussianSchurCenter.lean)
proves that with probability tending to one the empirical center is bounded
away from zero and the conditional shifted edge vanishes there.
[`SchurCenterConfinement.lean`](SchurCenterConfinement.lean) shows that if
the least Schur eigenvalue at that center has magnitude at most `λₓ h`, the
largest noise root is within `h` of the center, provided `e_N − h > 0`.
Applying the fixed-offset result at zero gives the stated rate.

The ordinary Marchenko–Pastur law and the largest non-spike eigenvalue limit are
from [Google DeepMind’s PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886).
The latter is applied to identity population covariance with no spikes. The
committed `lake-manifest.json` pins PaperLib, TauCeti, mathlib, and their dependencies.

Keep `paperlib_gram` and `ridge_cca_v20` next to each other. From
`paperlib_gram`, build the mathematical results and check their axioms.

```sh
lake build
lake build Audit
```

On a fresh checkout, fetch prebuilt dependencies first with
`lake exe FormalPapers/cache get`. PaperLib provides
[instructions for fetching prebuilt dependencies](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/CONTRIBUTING.md#step-3-scaffold-the-work-package-and-fetch-prebuilt-caches).

## Reproducing the manuscript proofs

Both projects use [the same definition of the one-view spectral limits](../ridge_cca_v20/RidgeCCA/GramLawInterface.lean).
The 4.36 build imports that interface and recompiles the required manuscript
definitions and proofs from [`ManuscriptSchur.lean`](ManuscriptSchur.lean).
The generated file identifies each original module. Its
[manifest](manuscript_schur.json) records source line ranges, checksums and
the source edits needed by Lean 4.36. To regenerate the file from the v20
manuscript sources, run the following command with Python 3.9 or later.

```sh
python generate_manuscript_schur.py --manifest manuscript_schur.json --source-root ../ridge_cca_v20 --output ManuscriptSchur.lean
python generate_manuscript_schur.py --manifest manuscript_count.json --source-root ../ridge_cca_v20 --output SchurCountInputs.lean
python generate_manuscript_schur.py --manifest manuscript_pencil_count.json --source-root ../ridge_cca_v20 --output PencilCountInputs.lean
python generate_manuscript_schur.py --manifest manuscript_mode_weights.json --source-root ../ridge_cca_v20 --output GaussianModeWeightInputs.lean
python generate_manuscript_schur.py --manifest manuscript_edge_truncation.json --source-root ../ridge_cca_v20 --output EdgeTruncationInputs.lean
python generate_manuscript_schur.py --manifest manuscript_random_center_trace.json --source-root ../ridge_cca_v20 --output RandomCenterTraceKernel.lean
python generate_manuscript_schur.py --manifest manuscript_random_center_support.json --source-root ../ridge_cca_v20 --output RandomCenterSupportInputs.lean
python generate_manuscript_schur.py --manifest ../ridge_cca_v20/companion_local_edge.json --source-root . --output ../ridge_cca_v20/RidgeCCA/GaussianLocalEdgeFromGram.lean
```

The second manifest selects the resolvent comparison used for counting Schur
eigenvalues. The third includes the multiplicity and comparison results that
transfer the count to the ridge pencil. Lake reads the proofs of the Stieltjes bound and the averaged law directly from
[`../ridge_cca_v20/RidgeCCA`](../ridge_cca_v20/RidgeCCA).
The files in [`manuscript_imports/RidgeCCA`](manuscript_imports/RidgeCCA)
provide the older imports used by those proofs from `ManuscriptSchur`.
