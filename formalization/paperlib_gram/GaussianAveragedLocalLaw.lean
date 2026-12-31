module

public import GaussianSchurLimits
public import RidgeCCA.ConditionalDyadicSchurCount
public import RidgeCCA.ConditionalSchurFiberTail
import Mathlib.Tactic

/-! # Conditional averaged local law and Schur counts for two Gaussian noise views -/

public section
namespace RidgeCCA.SphericalDesign
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

/-- The two Gaussian Gram limits discharge the second-view hypotheses. On a
common typical event depending only on that view, each centered or raw Schur
trace satisfies the averaged estimate at the empirical edge. -/
theorem canonicalBulk_conditionalAveragedLocalLaw (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let e := fun c n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
    ∃ G : ∀ n, Set (Matrix (Fin (N n)) (Fin (q n)) ℝ), (∀ n, MeasurableSet (G n)) ∧
      Tendsto (fun n ↦ (P n).real ((fun ω ↦ (pair n ω).1) ⁻¹' G n)ᶜ) atTop (𝓝 0) ∧
      ∀ (c : Bool) (a : ℝ), 0 < a → HasAveragedLocalLawAtSizeOn N P
        (fun n ↦ (fun ω ↦ (pair n ω).1) ⁻¹' G n)
        (fun n ω w ↦ signedSampleSchurNormalizedTrace (N n) (X c n ω) (Y c n ω)
          (x n) (y n) (e c n ω) w)
        (fun n ω w ↦ ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c
          (Y c n ω) ((w:ℂ)*Complex.I)) a 1 := by
  intro pair P X Y e
  have gram := canonicalGaussianGramLimits N q hn hN hk hqRatio
  obtain ⟨G,hm,hG,hlaw⟩ := ridgeHatConditionalEdge_averagedLocalLaw hFJ hn hN hp
    (fun n ↦ gaussianDesignLaw (N n) (q n)) x y hx hy hg hk hx₀ hy₀ hpRatio hxlim hylim
    (fun c ↦ (gram c).1) (fun c f ↦ (gram c).2 f)
  refine ⟨G,hm,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
      (fun _ ↦ measureReal_nonneg)
    intro n
    have hproj := measurePreserving_fst.comp (canonicalBulkViewPair_measurePreserving
      (N n) (p n) (q n))
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hproj.measure_preimage_le (G n)ᶜ)
  · intro c a ha d hd f hf
    filter_upwards [hlaw c a ha d hd f hf] with n hl w hw hr
    apply le_trans _ (hl w hw hr)
    let yy := fun D : Matrix (Fin (N n)) (Fin (q n)) ℝ ↦ schurObservationProjection (N n) c * D
    let xx := fun D : Matrix (Fin (N n)) (Fin (p n)) ℝ ↦ schurObservationProjection (N n) c * D
    let bad : Set (Matrix (Fin (N n)) (Fin (q n)) ℝ × Matrix (Fin (N n)) (Fin (p n)) ℝ) :=
      Prod.fst ⁻¹' G n ∩ {D | (N n:ℝ)^d / ((N n:ℝ)*w) <
        ‖signedSampleSchurNormalizedTrace (N n) (xx D.2) (yy D.1) (x n) (y n)
          (ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (yy D.1)) w -
          ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c (yy D.1) ((w:ℂ)*Complex.I)‖}
    exact ENNReal.toReal_mono (measure_ne_top _ bad) ((canonicalBulkViewPair_measurePreserving
      (N n) (p n) (q n)).measure_preimage_le bad)

/-- Under the independent Gaussian noise model, the dyadic eigenvalue count holds
simultaneously for both centerings. The only random matrix theorem supplied as a
hypothesis is Fan–Johnstone's Gaussian averaged estimate. -/
theorem canonicalBulk_conditionalSchur_dyadic_count (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (C : ℝ) (hC : 0<C) :
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hR : ∀ n, η n ≤ R₀)
      (a ε : ℝ), 0 < a → 0 < ε → (∀ᶠ n in atTop, (N n:ℝ)^(-1+a) ≤ C*η n) →
      let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR n)
      Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
        {ω | ¬ ∀ (c : Bool) (j : Fin ((grid n).steps+1)),
          let R := (grid n).radius j
          (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c
            (canonicalBulkViewPair (N n) (p n) (q n) ω) (C*R) : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
  have gram := canonicalGaussianGramLimits N q hn hN hk hqRatio
  obtain ⟨R₀,hR,K,hK,hh⟩ := ridgeHatConditionalEdge_dyadic_count hFJ hn hN hp
    (fun n ↦ gaussianDesignLaw (N n) (q n)) x y hx hy hg hk hx₀ hy₀ hpRatio hxlim hylim
    (fun c ↦ (gram c).1) (fun c f ↦ (gram c).2 f) C hC
  refine ⟨R₀,hR,K,hK,?_⟩
  intro η hη hRη a ε ha hε hscale grid
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hh η hη hRη a ε ha hε hscale) (fun _ ↦ measureReal_nonneg)
  intro n
  let bad : Set (Matrix (Fin (N n)) (Fin (q n)) ℝ × Matrix (Fin (N n)) (Fin (p n)) ℝ) :=
    {D | ¬ ∀ (c : Bool) (j : Fin ((grid n).steps+1)),
      let R := (grid n).radius j
      (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c D (C*R) : ℝ) ≤
        K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}
  exact ENNReal.toReal_mono (measure_ne_top _ bad) ((canonicalBulkViewPair_measurePreserving
    (N n) (p n) (q n)).measure_preimage_le bad)

/-- Conditional on each observed second view in a common typical set, the first-view
tail estimate holds for all admissible widths. Both views have independent standard
Gaussian entries before applying the centering projection. -/
theorem canonicalBulk_typical_conditionalTail (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    let X := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (p n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    let e := fun c n D ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n D)
    ∃ G : ∀ n, Set (Matrix (Fin (N n)) (Fin (q n)) ℝ), (∀ n, MeasurableSet (G n)) ∧
      Tendsto (fun n ↦ (gaussianDesignLaw (N n) (q n)).real (G n)ᶜ) atTop (𝓝 0) ∧
      ∀ (c : Bool) (a ε d : ℝ), 0 < a → 0 < ε → 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ D ∈ G n, ∀ w : ℝ, (N n : ℝ)^(-1+a) ≤ w → w ≤ 1 →
        (gaussianDesignLaw (N n) (p n)).real {Z | (N n : ℝ)^ε / ((N n : ℝ)*w) <
          ‖signedSampleSchurNormalizedTrace (N n) (X c n Z) (Y c n D)
              (x n) (y n) (e c n D) w -
            ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c
              (Y c n D) ((w : ℂ)*Complex.I)‖} ≤ (N n : ℝ)^(-d) := by
  have gram := canonicalGaussianGramLimits N q hn hN hk hqRatio
  exact ridgeHatConditionalEdge_typical_conditionalTail hFJ hn hN hp
    (fun n ↦ gaussianDesignLaw (N n) (q n)) x y hx hy hg hk hx₀ hy₀ hpRatio hxlim hylim
    (fun c ↦ (gram c).1) (fun c f ↦ (gram c).2 f)

end RidgeCCA.SphericalDesign

