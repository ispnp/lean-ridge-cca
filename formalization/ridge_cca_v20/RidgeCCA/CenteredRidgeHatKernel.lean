module

public import RidgeCCA.RidgeHatSpectrumContinuity
public import RidgeCCA.StrongSignalSeparation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The constant observation direction after sample centering -/

public section
namespace RidgeCCA
open Matrix
open scoped MatrixOrder

/-- The hat matrix formed from sample-centered rows annihilates the constant
observation vector. This algebraic identity holds for every penalty. -/
theorem centeredRidgeHatMatrix_mulVec_one {n q : ℕ} (hn : 0 < n)
    (Y : Matrix (Fin n) (Fin q) ℝ) (y : ℝ) :
    ridgeHatMatrix n (sampleCenter n * Y) y *ᵥ (fun _ ↦ 1) = 0 := by
  have hn' := (Nat.cast_pos (α := ℝ)).mpr hn
  have hc : (sampleCenter n * Y)ᵀ *ᵥ (fun _ ↦ 1) = 0 := by
    ext j
    simp [mulVec, dotProduct, sampleCenter_mul_apply, Finset.sum_sub_distrib, hn'.ne']
  unfold ridgeHatMatrix
  rw [← mulVec_mulVec, hc, mulVec_zero]

/-- With a positive penalty, the finite ridge hat spectrum of the sample-centered
data contains zero. Other zero eigenvalues are possible. -/
theorem centeredRidgeHatSpectrum_exists_zero {n q : ℕ} (hn : 0 < n) (y : ℝ) (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) :
    ∃ j, ridgeHatSpectrum hn y hy (sampleCenter n * Y) j = 0 := by
  have hdet : (ridgeHatMatrix n (sampleCenter n * Y) y).det = 0 := by
    apply exists_mulVec_eq_zero_iff.mp
    refine ⟨fun _ ↦ 1, ?_, centeredRidgeHatMatrix_mulVec_one hn Y y⟩
    intro h
    have hi := congrFun h ⟨0,hn⟩
    exact one_ne_zero (α := ℝ) hi
  have hH := (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n
    (sampleCenter n * Y) hn hy).1).isHermitian
  rw [hH.det_eq_prod_eigenvalues] at hdet
  simpa only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, RCLike.ofReal_eq_zero,
    ridgeHatSpectrum] using hdet

/-- The same conclusion in the data convention used by the covariance analysis. -/
theorem ccaAnalysisRows_centered_ridgeHatSpectrum_exists_zero {n q : ℕ} {Ω : Type*}
    (hn : 0 < n) (y : ℝ) (hy : 0 < y)
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin q)) (m : EuclideanSpace ℝ (Fin q)) (ω : Ω) :
    ∃ j, ridgeHatSpectrum hn y hy (ccaAnalysisRows R m true ω) j = 0 := by
  exact centeredRidgeHatSpectrum_exists_zero hn y hy (rowData R ω)

end RidgeCCA
