module

public import RidgeCCA.SignedSampleSchurFormula
public import Mathlib.Analysis.Matrix.Order

/-! # The ridge hat matrix is a positive contraction -/

public section
namespace RidgeCCA
open Matrix
open scoped MatrixOrder

/-- The fitted-value matrix for ridge regression is between zero and the identity
in the Löwner order, including for a rank-deficient design. The number of rows
is independent of the divisor used to scale the penalty. -/
theorem ridgeHatMatrix_nonneg_le_one {r q : ℕ} (n : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ)
    {y : ℝ} (hn : 0 < n) (hy : 0 < y) :
    0 ≤ ridgeHatMatrix n Y y ∧ ridgeHatMatrix n Y y ≤ 1 := by
  let c := (n : ℝ)*y
  let D := Yᵀ*Y + c • (1 : Matrix (Fin q) (Fin q) ℝ)
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hn) hy
  have hC : (c • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef := PosDef.one.smul hc
  have hG : (Yᵀ*Y).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
  have hD : D.PosDef := PosDef.posSemidef_add hG hC
  constructor
  · change 0 ≤ Y*D⁻¹*Yᵀ
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hD.inv.posSemidef.mul_mul_conjTranspose_same Y).nonneg
  · let : Invertible D := hD.isUnit.invertible
    let : Invertible (1 : Matrix (Fin r) (Fin r) ℝ) := isUnit_one.invertible
    have hblock : (fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) Y Yᴴ D).PosSemidef := by
      rw [PosDef.fromBlocks₁₁ _ _ PosDef.one]
      simpa only [inv_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, D,
        add_sub_cancel_left] using hC.posSemidef
    have hschur := (PosDef.fromBlocks₂₂ (1 : Matrix (Fin r) (Fin r) ℝ) Y hD).mp hblock
    exact Matrix.le_iff.mpr (by simpa only [ridgeHatMatrix, D, c, conjTranspose_eq_transpose_of_trivial] using hschur)

end RidgeCCA
