module

public import RidgeCCA.ComplexPencilResolventBound

/-! # The normalized weighted resolvent trace -/

public section
namespace RidgeCCA

/-- The normalized trace of the resolvent at `s + η i` times a real matrix weight.
For `η > 0`, its real part is the smoothed inverse statistic. -/
@[expose] noncomputable def fittedWeightedResolventTrace {d : Type*} [Fintype d] [DecidableEq d]
    (n : ℕ) (H W : Matrix d d ℝ) (s η : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ((H.map Complex.ofReal - ((s : ℂ) + (η : ℂ)*Complex.I) • 1)⁻¹ *
    W.map Complex.ofReal).trace

end RidgeCCA
