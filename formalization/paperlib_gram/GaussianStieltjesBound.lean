module

public import GaussianSchurLimits
public import RidgeCCA.ConditionalEdgeStieltjes
import Mathlib.Tactic

/-! # Square-root bound for the conditional Gaussian Schur transform in Proposition C.2 -/

public section

namespace RidgeCCA.SphericalDesign

open Filter MeasureTheory Matrix Set
open scoped Topology BoundedContinuousFunction

/-- On a single event of probability tending to one, the imaginary part of the
conditional deterministic Stieltjes transform at the fitted conditional center is at
most a constant times the square root of the height. The constants apply to both
centering conventions and the covariance divisor is the original sample size. -/
theorem canonicalBulk_conditionalStieltjes_sqrt {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n ω ↦ schurObservationProjection (N n) c *
      (canonicalBulkViewPair (N n) (p n) (q n) ω).1
    ∃ A > (0:ℝ), ∃ R₀ > (0:ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n))
      {ω | ¬ ∀ (c : Bool) (R : ℝ), (N n:ℝ)⁻¹ ≤ R → R ≤ R₀ →
        (ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c (Y c n ω)
          ((R:ℂ)*Complex.I)).im ≤ A*Real.sqrt R}) atTop (𝓝 0) := by
  intro Y
  let P := fun n ↦ gaussianDesignLaw (N n) (q n)
  have hgLaw := canonicalGaussianGramLimits N q hn hN hk hqRatio
  obtain ⟨A,hA,R₀,hR₀,h⟩ := ridgeHatConditionalEdge_stieltjes_sqrt hn hN hp P x y hx hy
    hg hk hx₀ hy₀ hpRatio hxlim hylim (fun c ↦ (hgLaw c).1) (fun c f ↦ (hgLaw c).2 f)
  refine ⟨A,hA,R₀,hR₀,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
  intro n
  let Z := fun ω ↦ (canonicalBulkViewPair (N n) (p n) (q n) ω).1
  have hZ : MeasurePreserving Z (canonicalBulkLaw (N n) (p n) (q n)) (P n) :=
    measurePreserving_fst.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
  let bad : Set (Matrix (Fin (N n)) (Fin (q n)) ℝ) := {D | ¬ ∀ (c : Bool) (R : ℝ),
    (N n:ℝ)⁻¹ ≤ R → R ≤ R₀ →
      (ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c
        (schurObservationProjection (N n) c * D) ((R:ℂ)*Complex.I)).im ≤ A*Real.sqrt R}
  exact hZ.measure_preimage_le bad

end RidgeCCA.SphericalDesign
