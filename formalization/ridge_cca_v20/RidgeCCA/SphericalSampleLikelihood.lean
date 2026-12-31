module

public import RidgeCCA.FiniteProductDensity
public import RidgeCCA.SphericalLikelihoodGram
public import RidgeCCA.SphericalRowLikelihood
import Mathlib.Tactic

/-! # The joint Gaussian likelihood of the observed sample -/

public section
namespace RidgeCCA
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped ENNReal

variable (n p q : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (p + 1) ⊕ Fin (q + 1))

/-- Relative to independent standard Gaussian rows, the sample density is an exponential
of the quadratic Gram interaction times a constant independent of the directions. -/
theorem sphericalSamplingKernel_withDensity (ρ : ℝ) (hρ : |ρ| < 1)
    (θ : SphericalParameters p q) :
    sphericalSamplingKernel n p q ρ θ =
      (Measure.pi (fun _ : Fin n ↦ stdGaussian E)).withDensity (fun d ↦ ENNReal.ofReal
        (((Real.sqrt (1 - ρ ^ 2))⁻¹) ^ n * Real.exp
          (posteriorLogTilt (empiricalGram (fun i ↦ (d i).ofLp)) ρ n (θ.1.val, θ.2.val)))) := by
  let c := (Real.sqrt (1 - ρ ^ 2))⁻¹
  let ℓ := sphericalRowLogTilt ρ θ
  let f := fun z ↦ ENNReal.ofReal (c * Real.exp (ℓ z))
  have hrow := spherical_row_likelihood ρ θ hρ
  have hmeas : Measurable ℓ := by
    unfold ℓ sphericalRowLogTilt dotProduct
    fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_const.mul hmeas.exp)
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hfinite : SigmaFinite ((stdGaussian E).withDensity f) := by
    rw [show (stdGaussian E).withDensity f = _ from hrow.symm]
    infer_instance
  let _ : ∀ _ : Fin n, SigmaFinite ((stdGaussian E).withDensity f) := fun _ ↦ hfinite
  rw [sphericalSamplingKernel_apply]
  simp_rw [hrow]
  change Measure.pi (fun _ : Fin n ↦ (stdGaussian E).withDensity f) = _
  rw [pi_withDensity_product (fun _ : Fin n ↦ stdGaussian E) (fun _ ↦ f) (fun _ ↦ hf)]
  congr 1
  funext d
  change (∏ i, ENNReal.ofReal (c * Real.exp (ℓ (d i)))) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg hc (Real.exp_pos (ℓ (d i))).le),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun a : ℝ ↦ c ^ n * Real.exp a)
  exact (posteriorLogTilt_empiricalGram (fun i ↦ (d i).ofLp) θ.1.val θ.2.val ρ).symm

end RidgeCCA
