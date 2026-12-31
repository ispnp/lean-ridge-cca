module

public import RidgeCCA.RidgeDataWhitenedSample
import Mathlib.Tactic

/-! # The symmetric trace weights of the whitened ridge pencil -/

public section
namespace RidgeCCA
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p q : ℕ}

/-- The X marginal trace weight, with zero Y block. A is the whitened X sample. -/
@[expose] noncomputable def whitenedWeightXX (A : Matrix (Fin n) (Fin p) ℝ) (q : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks (Aᵀ*A) 0 0 0

/-- The Y marginal trace weight, with zero X block. B is the whitened Y sample. -/
@[expose] noncomputable def whitenedWeightYY (p : ℕ) (B : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks 0 0 0 (Bᵀ*B)

/-- The two cross entries have the same symmetric trace weight, half the whitened pencil. -/
@[expose] noncomputable def whitenedWeightXY (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (1/2 : ℝ) • ridgeDataDilation (Aᵀ*B)

/-- Each off-diagonal block contributes the same squared Frobenius norm. -/
theorem ridgeDataDilation_frobenius_sub (U V : Matrix (Fin p) (Fin q) ℝ) :
    ‖ridgeDataDilation U - ridgeDataDilation V‖ = Real.sqrt 2 * ‖U-V‖ := by
  have h : ridgeDataDilation U - ridgeDataDilation V = ridgeDataDilation (U - V) := by
    ext (i|i) (j|j) <;> simp [ridgeDataDilation]
  rw [h,ridgeDataDilation_frobenius]

/-- A change in the X weight has exactly the Frobenius norm of the marginal Gram difference. -/
theorem whitenedWeightXX_frobenius_sub (A A' : Matrix (Fin n) (Fin p) ℝ) (q : ℕ) :
    ‖whitenedWeightXX A q - whitenedWeightXX A' q‖ = ‖Aᵀ*A - A'ᵀ*A'‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [frobenius_norm_sq_eq_sum_sq,whitenedWeightXX,Fintype.sum_sum_type]

/-- A change in the Y weight has exactly the Frobenius norm of the marginal Gram difference. -/
theorem whitenedWeightYY_frobenius_sub (p : ℕ) (B B' : Matrix (Fin n) (Fin q) ℝ) :
    ‖whitenedWeightYY p B - whitenedWeightYY p B'‖ = ‖Bᵀ*B - B'ᵀ*B'‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [frobenius_norm_sq_eq_sum_sq,whitenedWeightYY,Fintype.sum_sum_type]

/-- The cross weight has half the Frobenius sensitivity of the whitened pencil. -/
theorem whitenedWeightXY_frobenius_sub (A A' : Matrix (Fin n) (Fin p) ℝ)
    (B B' : Matrix (Fin n) (Fin q) ℝ) :
    ‖whitenedWeightXY A B - whitenedWeightXY A' B'‖ = (1/2 : ℝ) *
      ‖ridgeDataDilation (Aᵀ*B) - ridgeDataDilation (A'ᵀ*B')‖ := by
  rw [whitenedWeightXY,whitenedWeightXY, ← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]

end RidgeCCA
