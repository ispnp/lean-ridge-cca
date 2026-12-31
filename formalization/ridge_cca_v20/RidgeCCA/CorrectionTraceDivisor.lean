module

public import RidgeCCA.GaussianBulkTraceConvergence
public import RidgeCCA.SeparatedSmoothing
import Mathlib.Tactic

/-! # Trace normalization for known means and sample centering -/

public section
namespace RidgeCCA.SphericalDesign
open Matrix Filter
open scoped Topology

/-- Changing the trace divisor from the sample size to the number of independent
rows multiplies the trace by this factor. The empirical Gram keeps its divisor. -/
@[expose] noncomputable def correctionTraceWeight (c : Bool) (n : ℕ) : ℝ :=
  (n : ℝ) / (bulkRowCount c n : ℝ)

/-- The change of trace normalization tends to one for either centering. -/
theorem correctionTraceWeight_tendsto_one (c : Bool) :
    Tendsto (correctionTraceWeight c) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ (n : ℝ) / (bulkRowCount c n : ℝ)) atTop (𝓝 1)
  simpa only [inv_div, inv_one] using
    (bulkRowCount_div_tendsto_one c).inv₀ one_ne_zero

/-- Changing only the trace divisor gives the same scalar multiple for every
penalty pair and bandwidth, including at a tied leading root. -/
theorem smoothedRidgeTraceMatrix_eq_traceWeight {p q : ℕ} (c : Bool) (n : ℕ)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (x y η : ℝ) :
    smoothedRidgeTraceMatrix (bulkRowCount c n) S dim x y η =
      correctionTraceWeight c n • smoothedRidgeTraceMatrix n S dim x y η := by
  unfold smoothedRidgeTraceMatrix normalizedTraceMatrix correctionTraceWeight
  rw [smul_smul]
  by_cases hn : n = 0
  · subst n
    cases c <;> simp [bulkRowCount]
  · congr 1
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn', one_mul]

end RidgeCCA.SphericalDesign
