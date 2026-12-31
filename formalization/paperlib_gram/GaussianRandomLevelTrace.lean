module

public import GaussianWeightedTruncation
public import GaussianEdgeLimits
public import RidgeCCA.RandomLevelTraceLimit
import Mathlib.Tactic

/-! # The Gaussian trace at a data-dependent exterior level (Lemma C.3) -/

public section
namespace RidgeCCA.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

/-- The two Fan–Johnstone estimates supply every local input to the random-level
limit for both Gaussian centerings with the original divisor. -/
theorem canonicalBulk_randomLevelEdgeEstimates
    (hEdge : FanJohnstoneGaussianLeftEdgeEstimate) (hLaw : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n:ℝ)/N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n:ℝ)/N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀))
    (η : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < η n) (hη : Tendsto η atTop (𝓝 0))
    (hscale : Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ))/η n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hrem : Tendsto (fun n ↦ (N n:ℝ)^(ε-1)/η n) atTop (𝓝 0)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    let e := companionConditionalEdge g k x₀ y₀
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega)
    RandomLevelEdgeEstimates N P S x y η dim e := by
  intro pair X Y S P e dim
  let (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  refine ⟨?_,?_,?_⟩
  · exact canonicalBulk_leadingRoot_tendsTo hEdge hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim
  · exact canonicalBulk_fixedWindow_rootCount hEdge hLaw hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim
  · obtain ⟨R,hR,K,hK,h⟩ := canonicalBulk_weightedEdgeTruncation hEdge hLaw hn hN hp x y
      hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim
    refine ⟨R/8,by positivity,64*K,by positivity,?_⟩
    intro u hu huR b hb
    have hfail := (h η hpos hη hscale ε hε).2.2 hrem u hu huR b hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
      (fun _ ↦ measureReal_nonneg)
    intro n
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hbad hall
    apply hbad
    intro c
    exact (hasUniformEdgeTruncation_iff_sup (S c n ω) (x n) (y n) (dim n) u (η n) b).mpr (hall c)

/-- Given the global matrix weak law, the Gaussian local estimates yield the full
smoothed trace at every data-dependent exterior level, including the boundary. -/
theorem canonicalBulk_smoothedRidgeTrace_randomLevel
    (hEdge : FanJohnstoneGaussianLeftEdgeEstimate) (hLaw : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n:ℝ)/N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n:ℝ)/N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀))
    (η : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < η n) (hη : Tendsto η atTop (𝓝 0))
    (hscale : Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ))/η n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hrem : Tendsto (fun n ↦ (N n:ℝ)^(ε-1)/η n) atTop (𝓝 0)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    let e := companionConditionalEdge g k x₀ y₀
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega)
    HasCommonRidgeMatrixWeakLimitAtSize N P S x y →
    ∃ (μ : VectorMeasure ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ c, HasRidgeMatrixWeakLimitAtSize N P (S c) x y μ) ∧
      (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ ∀ t₀ ≥ e,
        μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧
        ∀ t : Bool → ∀ n, CanonicalBulkSample (N n) (p n) (q n) → ℝ,
        (∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) →
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c,
          selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω) ≤ t c n ω) →
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
          ‖smoothedRidgeTrace (N n) (S c n ω) (x n) (y n) (η n) (t c n ω) -
            (-(∫ᵛ z, (t₀-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  intro pair X Y S P e dim hw
  let (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  have hdim : ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/N n ≤ g+k+1 := by
    filter_upwards [(hpRatio.add hqRatio).eventually_lt_const (show g+k < g+k+1 by linarith)]
      with n hi
    simpa only [Nat.cast_add,add_div] using hi.le
  have psd (c : Bool) (n : ℕ) (ω : CanonicalBulkSample (N n) (p n) (q n)) :
      (S c n ω).PosSemidef := by
    simpa only [S,bulkGram,conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
        (inv_nonneg.mpr (Nat.cast_nonneg (N n)) : 0 ≤ (N n:ℝ)⁻¹)
  exact smoothedRidgeTrace_randomLevel_of_weakLimit N P S x y η hn hN dim
    (by positivity) hdim psd hx hy hη hw
    (canonicalBulk_randomLevelEdgeEstimates hEdge hLaw hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim η hpos hη hscale hε hrem)

end RidgeCCA.SphericalDesign
