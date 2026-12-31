module

public import RidgeCCA.RidgeRoots
public import RidgeCCA.RidgeWhiteningBounds

/-! # The symmetric matrix associated with the ridge pencil -/

public section
namespace RidgeCCA
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The whitened matrix H in Appendix B.1, formed from the two marginal ridge
matrices and the off-diagonal blocks of the joint Gram matrix. -/
@[expose] noncomputable def whitenedRidgePencil (S : Matrix I I ℝ) (x y : ℝ) : Matrix I I ℝ :=
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  W * ridgeCrossMatrix S * W

end RidgeCCA
