module

public import RidgeCCA.FiniteGridLocalLaw
public import Mathlib.Analysis.Complex.Basic

/-! # The averaged local law with a varying sample size -/

public section
namespace RidgeCCA

open Filter MeasureTheory

/-- At sample size `N n`, the probability of an error exceeding
`(N n)^ε / (N n * w)`, restricted to the typical event, decays faster than
any inverse power. The cutoff is uniform over deterministic widths. -/
@[expose] def HasAveragedLocalLawAtSizeOn {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (N : ℕ → ℕ) (P : ∀ n, Measure (Ω n)) (G : ∀ n, Set (Ω n))
    (m m₀ : ∀ n, Ω n → ℝ → ℂ) (a W : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ w : ℝ,
    (N n : ℝ)^(-1+a) ≤ w → w ≤ W →
      (P n).real (G n ∩ {ω | (N n : ℝ)^ε / ((N n : ℝ)*w) <
        ‖m n ω w - m₀ n ω w‖}) ≤ (N n : ℝ)^(-D)

end RidgeCCA
