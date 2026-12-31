module

public import RidgeCCA.GaussianLinearLikelihood
public import RidgeCCA.SphericalPrecision
public import RidgeCCA.SphericalPosteriorExperiment
import Mathlib.Tactic

/-! # Likelihood of a single Gaussian row given the two signal directions -/

public section
namespace RidgeCCA
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {p q : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (p + 1) ⊕ Fin (q + 1))

/-- The direction-dependent part of the log likelihood for one row. -/
@[expose] noncomputable def sphericalRowLogTilt (ρ : ℝ) (θ : SphericalParameters p q)
    (z : E) : ℝ :=
  let a := θ.1.val.ofLp ⬝ᵥ (fun j ↦ z (.inl j))
  let b := θ.2.val.ofLp ⬝ᵥ (fun j ↦ z (.inr j))
  (2 * ρ * a * b - ρ^2 * (a^2 + b^2)) / (2 * (1 - ρ^2))

/-- Relative to independent standard Gaussian coordinates, the row density depends
on the observed data only through its two signal projections. -/
theorem spherical_row_likelihood (ρ : ℝ) (θ : SphericalParameters p q) (hρ : |ρ| < 1) :
    multivariateGaussian 0 (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp) =
      (stdGaussian E).withDensity (fun z ↦ ENNReal.ofReal
        ((Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (sphericalRowLogTilt ρ θ z))) := by
  have hu : ‖θ.1.val‖ = 1 := by simp
  have hv : ‖θ.2.val‖ = 1 := by simp
  rw [gaussian_covariance_likelihood _ (spherical_covariance_posDef _ _ ρ hu hv hρ),
    spherical_covariance_det _ _ ρ hu hv]
  congr 1
  funext z
  rw [spherical_precision_quadratic _ _ ρ hu hv hρ z]
  unfold sphericalRowLogTilt
  congr 3
  rw [div_div, mul_comm (1 - ρ^2) 2]

end RidgeCCA
