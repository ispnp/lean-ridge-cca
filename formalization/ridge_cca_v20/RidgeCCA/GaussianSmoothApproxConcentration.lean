module

public import RidgeCCA.GaussianSmoothApprox
public import RidgeCCA.GaussianSmoothApproxTransfer
public import RidgeCCA.GaussianRotationConcentration
import Mathlib.Tactic

/-! # Gaussian concentration for arbitrary real Lipschitz functions -/

public section
namespace RidgeCCA
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The centered value of an arbitrary Lipschitz function of a standard Gaussian
vector has sub-Gaussian variance proxy `(π K / 2)²` in every finite dimension. -/
theorem hasSubgaussianMGF_centered_stdGaussian_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ z, f z ∂stdGaussian E)
      ((Real.toNNReal (Real.pi / 2))^2 * K^2) (stdGaussian E) := by
  have scale : (Real.toNNReal (Real.pi / 2))^2 = gaussianConcentrationConst := by
    apply NNReal.eq
    rw [NNReal.coe_pow, Real.coe_toNNReal _ (by positivity), coe_gaussianConcentrationConst]
    ring
  rw [scale]
  exact centered_subgaussian_of_smooth_approx IsGaussian.integrable_id
    (fun _ hC hL ↦ gaussianRotation_smooth_subgaussian hC hL) hf
    (fun _ hr ↦ exists_smooth_lipschitz_dist_le hf hr)

end RidgeCCA
