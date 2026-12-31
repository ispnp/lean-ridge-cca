module

public import GaussianGramLimits
public import ManuscriptSchur

/-! # The Gaussian Gram limits and the fixed-offset estimate in Proposition C.2 -/

public section
namespace RidgeCCA

open Filter Matrix MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- For both centering conventions the observation Gram matrix has the companion
Marchenko–Pastur law and its largest eigenvalue converges to the upper edge.
The divisor is the original sample size `N` in both cases. -/
theorem canonicalGaussianGramLimits
    (N q : ℕ → ℕ) (hn : ∀ i, 0 < N i) (hN : Tendsto N atTop atTop) {k : ℝ} (hk : 0 < k)
    (hratio : Tendsto (fun i ↦ (q i : ℝ) / N i) atTop (𝓝 k)) (c : Bool) :
    let P := fun i ↦ gaussianDesignLaw (N i) (q i)
    let S := fun i (D : Matrix (Fin (N i)) (Fin (q i)) ℝ) ↦
      rowGramSpectrum (N i) (schurObservationProjection (N i) c * D)
    TendsToZeroInProbability P (fun i D ↦ (⨆ j, S i D j) - (1 + Real.sqrt k)^2) ∧
      ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun i D ↦
        (N i : ℝ)⁻¹ * ∑ j, f (S i D j) - ∫ s, f s ∂(companionMarchenkoPastur k)) :=
  canonicalGaussianGramLimits_of_standard standardGaussianFeatureGramLimits N q hn hN hk hratio c

namespace SphericalDesign

/-- At a fixed signed offset from the empirical center, the smallest Schur eigenvalue
differs from the shifted scalar edge by `O_P(N^(-2/3))`. The Fan–Johnstone estimate
is an explicit hypothesis. The two one-view Gram limits follow from PaperLib. -/
theorem canonicalBulk_schurMinEigenvalue_fixedOffset
    (hFJ : FanJohnstoneGaussianLeftEdgeEstimate) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) (z : ℝ) :
    let Y := fun n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let t := fun n D ↦ conditionalSchurOffset (p n) (hn n) (x n) (y n) (hy n) (Y n D) z
    IsBoundedInProbabilityAtRate (fun n ↦ canonicalBulkLaw (N n) (p n) (q n))
      (fun n ω ↦ signedSampleSchurMinEigenvalue (N n)
        (schurObservationProjection (N n) c * (pair n ω).2) (Y n (pair n ω).1)
        (x n) (y n) (hp n) (t n (pair n ω).1) -
        finiteShiftedEdge (p n) (x n)
          (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n (pair n ω).1))
          (t n (pair n ω).1)) (fun n ↦ (N n : ℝ)^(-(2/3 : ℝ))) :=
  canonicalBulk_schurMinEigenvalue_fixedOffset_of_standardGram
    standardGaussianFeatureGramLimits hFJ hn hN hp x y hx hy hg hk hx₀ hy₀
    hpRatio hqRatio hxlim hylim c z

end SphericalDesign
end RidgeCCA
