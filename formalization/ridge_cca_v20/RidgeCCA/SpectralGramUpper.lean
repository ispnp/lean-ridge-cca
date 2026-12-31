module

public import RidgeCCA.PencilPenaltyBounds
public import RidgeCCA.SpectralRidgeLevelOrder
import Mathlib.Tactic

/-! # An upper bound on the finite-sample spectral eigenvalue in Corollary C.5 -/

public section
namespace RidgeCCA

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "M" => Matrix J J ℝ

/-- If both aspect ratios are at least `m` and the joint Gram norm is at most `D`,
the leading spectral eigenvalue is at most `D/m` for every positive `κ`. -/
theorem spectralLeadingEigenvalue_le_of_gram_norm (Z : Matrix (Fin n) J ℝ)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) {κ m D : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (hD : 0 < D)
    (hx : m ≤ (p : ℝ)/n) (hy : m ≤ (q : ℝ)/n) (hS : ‖empiricalGram Z‖ ≤ D) :
    (spectralMatrix_isHermitian Z κ).eigenvalues₀ ⟨0, by simp; omega⟩ ≤ D/m := by
  let S := empiricalGram Z
  let c := D/m
  let x := ((p : ℝ)/n)*c/κ
  let y := ((q : ℝ)/n)*c/κ
  let first : Fin (Fintype.card J) := ⟨0, by simp; omega⟩
  have hc : 0 < c := div_pos hD hm
  have hpen {g : ℝ} (hg : m ≤ g) : D/κ ≤ g*c/κ := by
    apply div_le_div_of_nonneg_right _ hκ.le
    calc D = m*c := by dsimp only [c]; field_simp
         _ ≤ g*c := mul_le_mul_of_nonneg_right hg hc.le
  have hpsd : S.PosSemidef := empiricalGram_posSemidef Z
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    cases i <;> cases j <;> first | exact hpsd.isHermitian.apply _ _ | simp [ridgeCrossMatrix]
  have hI : ‖(1 : M)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  have hcross : ridgeCrossMatrix S ≤ D • (1 : M) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply le_algebraMap_of_spectrum_le (ha := hC)
    intro r hr
    exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_mul_of_mem hr).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hI).trans ((ridgeCrossMatrix_opNorm_le S).trans hS)))
  have hmetric : (D/κ) • (1 : M) ≤ ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y :=
    ridgeMatrix_lower_bound _ _ (hpsd.submatrix Sum.inl) (hpsd.submatrix Sum.inr)
      (hpen hx) (hpen hy)
  have hscaled := smul_le_smul_of_nonneg_left hmetric hκ.le
  rw [smul_smul, show κ*(D/κ) = D by field_simp] at hscaled
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hpsd
    ((div_pos hD hκ).trans_le (hpen hx)) ((div_pos hD hκ).trans_le (hpen hy))
  have hroot := (F.shift_posSemidef_iff_leading_le first.isLt κ).mp
    (Matrix.le_iff.mp (hcross.trans hscaled))
  rw [hr] at hroot
  exact le_of_not_gt fun h ↦ hroot.not_gt
    ((spectralMatrix_gt_iff_ridgeRoot_gt Z hn hp hq hκ hc).mp h)

end RidgeCCA
