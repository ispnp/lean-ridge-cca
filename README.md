# Ridge Canonical Correlation Analysis in High Dimensions

Lean proofs for *Ridge Canonical Correlation Analysis in High Dimensions: Optimality and Tuning* by Pratik Patil ([arXiv:2612.50207](https://arxiv.org/abs/2612.50207)).

## Proofs

The links below point to the declarations for each result. Some proofs assume spectral results of Fan, Sun and Wang, Bao, Hu, Pan and Zhou, or Fan and Johnstone. The companion package proves the Gaussian Gram matrix limits using PaperLib.

<details>
<summary>Theorem 4.1 · Oracle optimality</summary>

The spherical Gaussian one-pair model has positive limiting aspect ratios and 0 &lt; ρ &lt; 1. The two oracle penalties use the finite-sample dimension ratios. The external spectral input is Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`RidgeCCA.spherical_oracle_optimality`](formalization/ridge_cca_v20/RidgeCCA/OracleOptimality.lean#L73)

</details>

<details>
<summary>Theorem 6.1 · Uniform consistency under a spectral gap</summary>

Independent Gaussian rows satisfy the stated dimension and covariance bounds. On a fixed nonempty compact set of positive penalties, the leading root is positive and the gap is uniformly bounded below with probability tending to one. The smoothed estimate uses a positive deterministic bandwidth tending to zero. No external spectral input is required.

- [`RidgeCCA.gaussian_compact_separated_consistency`](formalization/ridge_cca_v20/RidgeCCA/CompactScoreCorrelation.lean#L209)
- [`RidgeCCA.gaussian_centered_compact_separated_consistency`](formalization/ridge_cca_v20/RidgeCCA/CenteredCompactConsistency.lean#L324)

</details>

<details>
<summary>Corollary 6.2 · Correlation estimation after selection and tuning regret</summary>

The criterion is uniformly consistent on the search set. Any measurable selection is allowed. The regret bound also assumes approximate maximization with a nonnegative tolerance tending to zero in probability. Real-valued suprema in the formal statement require boundedness, automatic for the squared-correlation criteria. No external spectral input is required.

- [`RidgeCCA.selected_error_le`](formalization/ridge_cca_v20/RidgeCCA/Tuning.lean#L30)
- [`RidgeCCA.selected_error_tendsToZero`](formalization/ridge_cca_v20/RidgeCCA/Tuning.lean#L109)
- [`RidgeCCA.tuningRegret_bounds`](formalization/ridge_cca_v20/RidgeCCA/Tuning.lean#L36)
- [`RidgeCCA.approximate_maximizer_tendsToZero`](formalization/ridge_cca_v20/RidgeCCA/Tuning.lean#L118)
- [`RidgeCCA.finite_tuningRegret_bounds`](formalization/ridge_cca_v20/RidgeCCA/Tuning.lean#L58)

</details>

<details>
<summary>Theorem 7.1 · Uniform consistency in the one-pair model</summary>

The spherical Gaussian model has positive limiting aspect ratios, a fixed nonempty compact set of positive penalties, and a deterministic positive bandwidth satisfying ηₙ → 0, log(1/ηₙ) = O(log n), and nηₙ⁴/log n → ∞. The native proof takes the standard Gaussian feature Gram limit, proved in the companion package. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`RidgeCCA.SphericalDesign.gaussian_smoothedCovariance_uniform_to_fresh_of_gramLimits`](formalization/ridge_cca_v20/RidgeCCA/GaussianSmoothedFreshCovarianceFromGram.lean#L20)
- [`RidgeCCA.SphericalDesign.gaussian_smoothedCorrSq_uniform_to_fresh_of_gramLimits`](formalization/ridge_cca_v20/RidgeCCA/GaussianSmoothedFreshCorrelationFromGram.lean#L20)

</details>

<details>
<summary>Corollary 7.2 · Asymptotic optimality of data-dependent tuning</summary>

Theorem 7.1 applies with 0 &lt; ρ &lt; 1. The limiting oracle pair is interior to the search set, and the deterministic finite grids have mesh tending to zero. The paper allows the first exact maximizer or a rotation-equivariant approximate maximizer with vanishing error. The native proof takes the standard Gaussian feature Gram limit, proved in the companion package. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`RidgeCCA.SphericalDesign.gaussian_denseGrid_oracle_tuning_of_gramLimits`](formalization/ridge_cca_v20/RidgeCCA/GaussianDenseGridTuningFromGram.lean#L20)
- [`RidgeCCA.SphericalDesign.gaussian_denseGrid_bayes_minimax_of_gramLimits`](formalization/ridge_cca_v20/RidgeCCA/GaussianDenseGridDecisionFromGram.lean#L21)

</details>

<details>
<summary>Lemma A.1 · Conditional statistical consequence of a spectral gap</summary>

Fix the data and a positive gap c. The posterior directions have unit length in each view. Either the spectrum off a distinguished unit eigenvector with two nonzero blocks has absolute value at least c, or the whole spectrum does. No external spectral input is required.

- [`RidgeCCA.posterior_conditional_distinguished`](formalization/ridge_cca_v20/RidgeCCA/PosteriorConditional.lean#L69)
- [`RidgeCCA.posterior_conditional_full_gap`](formalization/ridge_cca_v20/RidgeCCA/PosteriorConditional.lean#L102)
- [`RidgeCCA.randomized_posteriorUtility_le_optimal`](formalization/ridge_cca_v20/RidgeCCA/PosteriorConditional.lean#L116)

</details>

<details>
<summary>Proposition A.2 · Population performance at arbitrary penalties</summary>

The spherical Gaussian one-pair model has positive limiting aspect ratios and 0 ≤ ρ &lt; 1. Penalties are positive, with uniform conclusions on fixed compact subsets. The external spectral input is Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`RidgeCCA.SphericalDesign.gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang`](formalization/ridge_cca_v20/RidgeCCA/GaussianUniformFullRoot.lean#L24)
- [`RidgeCCA.SphericalDesign.gaussian_paired_score_limits_uniform_on_compacts`](formalization/ridge_cca_v20/RidgeCCA/GaussianCompactScoreLimits.lean#L22)
- [`RidgeCCA.SphericalDesign.existsUnique_outlierCoordinate`](formalization/ridge_cca_v20/RidgeCCA/OutlierCoordinate.lean#L41)
- [`RidgeCCA.SphericalDesign.performanceCoordinate_eq_stationary`](formalization/ridge_cca_v20/RidgeCCA/PerformanceCoordinate.lean#L21)
- [`RidgeCCA.SphericalDesign.fullRootLimit_continuousAt`](formalization/ridge_cca_v20/RidgeCCA/ContinuousFullRootLimit.lean#L62)
- [`RidgeCCA.SphericalDesign.limitingScoreLimits_continuousOn`](formalization/ridge_cca_v20/RidgeCCA/ContinuousScoreLimits.lean#L58)
- [`RidgeCCA.SphericalDesign.exists_pos_le_limitingScoreVariances`](formalization/ridge_cca_v20/RidgeCCA/ContinuousScoreLimits.lean#L67)
- [`RidgeCCA.SphericalDesign.edge_variance_formula`](formalization/ridge_cca_v20/RidgeCCA/EdgeVarianceFormula.lean#L18)
- [`RidgeCCA.SphericalDesign.outlier_variance_formula`](formalization/ridge_cca_v20/RidgeCCA/OutlierVarianceFormula.lean#L19)
- [`RidgeCCA.SphericalDesign.limitingScoreCovariance_eq_formula`](formalization/ridge_cca_v20/RidgeCCA/ContinuousScoreCovariance.lean#L33)
- [`RidgeCCA.SphericalDesign.limitingScoreCovariance_of_le_critical`](formalization/ridge_cca_v20/RidgeCCA/ContinuousScoreCovariance.lean#L27)
- [`RidgeCCA.SphericalDesign.limitingScoreCorrSq_eq_zero_of_le_critical`](formalization/ridge_cca_v20/RidgeCCA/ContinuousScoreLimits.lean#L51)

</details>

<details>
<summary>Lemma A.3 · Analytic edge coordinates</summary>

Both aspect ratios are positive, the penalty set is compact in the positive quadrant, and the signal correlation in the Schur matrix satisfies 0 ≤ ρ &lt; 1. No external spectral input is required.

- [`RidgeCCA.SphericalDesign.analytic_edge_coordinates_on_compact`](formalization/ridge_cca_v20/RidgeCCA/AnalyticEdgeCoordinates.lean#L107)

</details>

<details>
<summary>Proposition B.1 · An informative penalty path</summary>

In the spherical Gaussian model, the aspect ratios are 1/5 and 3/5, the signal correlation is 4/5, and the penalties are (t/5, 3t/5) for 1/10 ≤ t ≤ 3. The finite-grid comparison uses a fixed nonempty grid on that path. The external spectral input is Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`RidgeCCA.SphericalPath.gaussian_uniform_separation_of_fanSunWang`](formalization/ridge_cca_v20/RidgeCCA/GaussianSphericalPathGap.lean#L29)
- [`RidgeCCA.SphericalPath.gaussian_uniform_consistency_of_fanSunWang`](formalization/ridge_cca_v20/RidgeCCA/GaussianSphericalPathConsistency.lean#L68)
- [`RidgeCCA.SphericalPath.gaussian_path_tuning_of_fanSunWang`](formalization/ridge_cca_v20/RidgeCCA/GaussianSphericalPathTuning.lean#L39)
- [`RidgeCCA.SphericalPath.gaussian_finite_grid_tuning_of_fanSunWang`](formalization/ridge_cca_v20/RidgeCCA/GaussianSphericalPathTuning.lean#L59)

</details>

<details>
<summary>Lemma B.2 · A population sufficient condition</summary>

On a nonempty compact set of positive penalties, each penalty pair admits a positive witness with positive definite stability matrix and critical squared correlation below ρ². The manuscript assumes a continuous choice of witnesses. The population conclusions are deterministic. The Gaussian sample separation also uses Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`RidgeCCA.SphericalDesign.informative_of_population_witness`](formalization/ridge_cca_v20/RidgeCCA/PopulationSeparationWitness.lean#L48)
- [`RidgeCCA.SphericalDesign.population_witness_minimum_gap`](formalization/ridge_cca_v20/RidgeCCA/PopulationSeparationWitness.lean#L71)
- [`RidgeCCA.SphericalDesign.gaussian_uniform_separation_of_population_witness`](formalization/ridge_cca_v20/RidgeCCA/GaussianWitnessSeparation.lean#L73)

</details>

<details>
<summary>Proposition B.3 · A nonspherical separated family</summary>

The Gaussian paired-coordinate model has marginal covariance eigenvalues 1 and 4, population canonical correlation 0.9, even dimensions, and limiting aspect ratios 1/10 and 3/10. The penalties are (t/10, 3t/10) for 1/50 ≤ t ≤ 1. The external spectral input is the ordinary CCA null upper-edge estimate of Bao et al. (Theorem 1.5, equation (1.9)).

- [`RidgeCCA.correlatedPair_uniform_separation`](formalization/ridge_cca_v20/RidgeCCA/CorrelatedPairSeparation.lean#L314)
- [`RidgeCCA.correlatedPair_uniform_consistency`](formalization/ridge_cca_v20/RidgeCCA/CorrelatedPairConsistency.lean#L88)
- [`RidgeCCA.correlatedPair_tuning`](formalization/ridge_cca_v20/RidgeCCA/CorrelatedPairConsistency.lean#L124)

</details>

<details>
<summary>Lemma B.4 · A strong-signal sufficient condition</summary>

Independent Gaussian observations have positive definite marginals and one nonzero population canonical correlation. The two population coefficient norms have finite limits, the positive aspect ratios sum to less than one, and the stated population lower bound exceeds the null edge on the capped penalty set. The external spectral input is the ordinary CCA null upper-edge estimate of Bao et al. (Theorem 1.5, equation (1.9)).

- [`RidgeCCA.gaussian_uniform_separation_of_null_edge`](formalization/ridge_cca_v20/RidgeCCA/StrongSignalSeparation.lean#L158)
- [`RidgeCCA.gaussian_null_edges_of_standard_upper_edge`](formalization/ridge_cca_v20/RidgeCCA/StandardGaussianNullEdge.lean#L254)
- [`RidgeCCA.standardGaussianCCAUpperEdge_of_bao`](formalization/ridge_cca_v20/RidgeCCA/BaoNullUpperEdge.lean#L171)

</details>

<details>
<summary>Lemma C.1 · Direct edge truncation</summary>

The bandwidth shrinks to zero and n^(ε−1)/ηₙ tends to zero. With probability tending to one, the leading root lies within ηₙ of a center whose local eigenvalue count obeys the stated bound on a grid of radii with bounded successive ratios. No external spectral input is required once this count is assumed.

- [`RidgeCCA.ridge_edge_truncation_of_local_count`](formalization/ridge_cca_v20/RidgeCCA/RidgeEdgeTruncation.lean#L21)

</details>

<details>
<summary>Proposition C.2 · Edge truncation for independent Gaussian views</summary>

Independent Gaussian views have positive limiting aspect ratios and deterministic penalties with positive limits. The bandwidth tends to zero above the n^(−2/3) edge scale and satisfies the remainder and polynomial bounds in the proposition. The native proof takes the standard Gaussian feature Gram limit, proved in the companion package. The two external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law.

- [`RidgeCCA.gaussian_edgeTruncation_highProbability`](formalization/ridge_cca_v20/RidgeCCA/GaussianEdgeTruncation.lean#L20)
- [`RidgeCCA.SphericalDesign.canonicalBulk_randomLevelEdgeEstimates_of_standardGram`](formalization/ridge_cca_v20/RidgeCCA/GaussianLocalEdgeFromGram.lean#L910)
- [`RidgeCCA.EdgeTruncationBandwidth.of_quartic`](formalization/ridge_cca_v20/RidgeCCA/QuarticEdgeBandwidth.lean#L59)
- [`RidgeCCA.EdgeTruncationBandwidth.power`](formalization/ridge_cca_v20/RidgeCCA/PowerEdgeBandwidth.lean#L56)

</details>

<details>
<summary>Lemma C.3 · Smoothed trace at a random center</summary>

Under the Gaussian hypotheses and bandwidth conditions of Proposition C.2, the random evaluation point is at least the leading noise root and converges in probability to a level at or above the limiting edge. The native proof takes the standard Gaussian feature Gram limit, proved in the companion package. The two external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law.

- [`RidgeCCA.SphericalDesign.canonicalBulk_smoothedRidgeTrace_randomLevel_successor`](formalization/ridge_cca_v20/RidgeCCA/GaussianRandomLevelFromGram.lean#L20)

</details>

<details>
<summary>Proposition C.4 · Fixed-bandwidth distortion</summary>

In the spherical Gaussian one-pair model, the positive penalties are fixed. The sample size tends to infinity at a sufficiently small fixed positive bandwidth before the bandwidth tends to zero. The native proof takes the standard Gaussian feature Gram limit, proved in the companion package. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`RidgeCCA.SphericalDesign.gaussian_fixedBandwidth_distortion_of_gramLimits`](formalization/ridge_cca_v20/RidgeCCA/FixedBandwidthDistortion.lean#L23)

</details>

<details>
<summary>Corollary C.5 · Correlation estimation for the spectral procedure</summary>

The spherical Gaussian one-pair model has 0 ≤ ρ &lt; 1, the product of the limiting aspect ratios is below one, and the bandwidth satisfies Theorem 7.1. The native proof takes the standard Gaussian feature Gram limit, proved in the companion package. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`RidgeCCA.spectralRidge_representation`](formalization/ridge_cca_v20/RidgeCCA/SpectralRidgeRepresentation.lean#L64)
- [`RidgeCCA.SphericalDesign.gaussian_paired_spectralPenalties_compact`](formalization/ridge_cca_v20/RidgeCCA/GaussianSpectralPenaltyCompact.lean#L28)
- [`RidgeCCA.SphericalDesign.gaussian_spectralCorrSq_consistent_of_gramLimits`](formalization/ridge_cca_v20/RidgeCCA/GaussianSpectralCorrelation.lean#L24)

</details>

## Build and check the proofs

Install Git, [elan](https://github.com/leanprover/elan) and Python 3. Use a case-sensitive filesystem, for example on Linux or in WSL. From the repository root run

```sh
cd formalization/ridge_cca_v20
lake exe cache get
lake build
python3 ../../checks/check-native-audit.py . ../../local-audit
cd ../paperlib_gram
lake exe FormalPapers/cache get
lake build
lake build Audit > ../../companion-audit.log 2>&1
python3 ../../checks/companion-check-axioms.py Audit.lean ../../companion-audit.log
```

The packages pin Lean 4.35.0 and 4.36.0 respectively. Keep them together because the second imports source files from the first. Capture the companion audit on the first build of its Audit target. The [companion instructions](formalization/paperlib_gram/README.md) explain how to regenerate the shared modules.

The audits check 2,316 and 45 declarations respectively. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The external spectral assumptions appear in the theorem statements.

## Citation

```bibtex
@misc{patil2026ridgecanonicalcorrelationanalysis,
  title         = {Ridge Canonical Correlation Analysis in High Dimensions: Optimality and Tuning},
  author        = {Pratik Patil},
  year          = {2026},
  eprint        = {2612.50207},
  archivePrefix = {arXiv},
  primaryClass  = {math.ST},
  url           = {https://arxiv.org/abs/2612.50207}
}
```

## Attribution

The Gaussian Gram proofs use [Google DeepMind's PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886), including its formalizations of the Marchenko–Pastur law and the isotropic sample covariance upper edge. Both packages depend on mathlib. Each package's manifest records the revisions of all external dependencies.

Four Gaussian rotation modules adapt work by Rémy Degenne from Maiti2026Power, revision `e1d921f9ac6d3fc66bdbdfc93fd2d5fab2825faa`. The modules retain their original attribution and [Apache 2.0 license](formalization/ridge_cca_v20/RidgeCCA/GaussianRotation-LICENSE.txt).

## License

The original Lean code, verification scripts and accompanying documentation are licensed under the [Apache License 2.0](LICENSE).
