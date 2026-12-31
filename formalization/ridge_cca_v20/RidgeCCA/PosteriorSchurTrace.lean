module

public import RidgeCCA.PlantedSchurMatrix
public import RidgeCCA.PosteriorRidgeIdentity
public import RidgeCCA.SphericalRestoredPencil
import Mathlib.Tactic

/-! # The sample-space trace matrix at zero in the posterior Dyson equations -/

public section
namespace RidgeCCA
open Matrix

/-- In Appendix A.1 the sample block of the inverse linearization is `-F`.
At zero the two marginal resolvent traces are `1 - θx` and `1 - θy`, so the
matrix to invert in the equation for `F` has diagonal `(-θx, -θy)`. -/
@[expose] noncomputable def oraclePosteriorTraceMatrix (ρ θx θy : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (!![-θx, -1 / ρ; -1 / ρ, -θy] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹

/-- Both matching-coordinate traces have the same limit. -/
theorem oraclePosteriorTraceMatrix_transpose (ρ θx θy : ℝ) :
    (oraclePosteriorTraceMatrix ρ θx θy)ᵀ = oraclePosteriorTraceMatrix ρ θx θy := by
  unfold oraclePosteriorTraceMatrix
  rw [transpose_nonsing_inv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The two marginal traces and the two matching-coordinate cross traces at zero. -/
theorem oraclePosteriorTraceMatrix_entries (ρ θx θy : ℝ) (hρ : ρ ≠ 0)
    (hΔ : 1 - ρ^2 * θx * θy ≠ 0) :
    let Δ := 1 - ρ^2 * θx * θy
    oraclePosteriorTraceMatrix ρ θx θy =
      !![ρ^2 * θy / Δ, -ρ / Δ; -ρ / Δ, ρ^2 * θx / Δ] := by
  intro Δ
  have hd : Δ ≠ 0 := hΔ
  unfold oraclePosteriorTraceMatrix
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hρ, hd] <;> dsimp [Δ] <;> ring

/-- The limiting diagonal signal penalty adds the aspect ratios, and the covariance
of the two restored columns multiplies the two off-diagonal traces by `ρ`. -/
theorem oraclePlantedSchur_eq_trace_mean (γx γy ρ θx θy : ℝ) (hρ : ρ ≠ 0)
    (hΔ : 1 - ρ^2 * θx * θy ≠ 0) (i j : Fin 2) :
    oraclePlantedSchur γx γy (ρ^2) θx θy i j =
      diagonal ![γx, γy] i j +
        (if i = j then 1 else ρ) * oraclePosteriorTraceMatrix ρ θx θy i j := by
  rw [oraclePosteriorTraceMatrix_entries ρ θx θy hρ hΔ]
  fin_cases i <;> fin_cases j <;> simp [oraclePlantedSchur, div_eq_mul_inv] <;> ring

/-- The sample penalty contributes the exact finite-sample aspect ratio on each
diagonal entry under the change from the shifted pencil to the posterior matrix. -/
theorem oracle_scaled_signalPenalty (γx γy ρ : ℝ) (hρ : ρ ≠ 0) (hr : 1 - ρ^2 ≠ 0)
    (i j : Fin 2) :
    (ρ / (1 - ρ^2)) * SphericalDesign.signalPenalty ρ
      (oracleRidgePenalty γx ρ) (oracleRidgePenalty γy ρ) i j = diagonal ![γx, γy] i j := by
  fin_cases i <;> fin_cases j <;> simp [SphericalDesign.signalPenalty, oracleRidgePenalty] <;>
    field_simp [hρ, hr]

end RidgeCCA
