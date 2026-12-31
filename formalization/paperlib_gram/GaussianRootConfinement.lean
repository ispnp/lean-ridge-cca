module

public import GaussianSchurCenter
public import SchurCenterConfinement
import Mathlib.Tactic

/-! # Confinement of the largest noise root in Proposition C.2 -/

public section
namespace RidgeCCA.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped Topology

/-- In the canonical Gaussian noise model, the leading ridge root differs from
the empirical conditional edge by `O_P(N^(-2/3))`. Both centering conventions use
the original divisor `N`. The signed Fan–Johnstone estimate is an explicit hypothesis. -/
theorem canonicalBulk_leadingRoot_confinement
    (hFJ : FanJohnstoneGaussianLeftEdgeEstimate) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let e := fun n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y n ω)
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let s := fun n ω ↦ selectedRidgeRoot (x n) (y n) ⟨0, dim n⟩
      (bulkGram (N n) (fromCols (X n ω) (Y n ω)))
    IsBoundedInProbabilityAtRate (fun n ↦ canonicalBulkLaw (N n) (p n) (q n))
      (fun n ω ↦ s n ω - e n ω) (fun n ↦ (N n : ℝ) ^ (-(2/3 : ℝ))) := by
  intro pair X Y e dim s
  let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
  let L := fun n ω ↦ finiteShiftedEdge (p n) (x n)
    (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω)) (e n ω)
  let d := fun n ↦ (N n : ℝ) ^ (-(2/3 : ℝ))
  let (n : ℕ) : IsFiniteMeasure (P n) := by
    dsimp only [P, canonicalBulkLaw]
    infer_instance
  obtain ⟨a, ha, hcenter⟩ := canonicalBulk_conditionalSchurCenter_regular
    hn hN hp x y hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim c
  let G := fun n ↦ {ω | a ≤ e n ω ∧ L n ω = 0}
  have hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) := hcenter
  have hres : IsBoundedInProbabilityAtRate P (fun n ω ↦
      signedSampleSchurMinEigenvalue (N n) (X n ω) (Y n ω) (x n) (y n) (hp n) (e n ω) -
        L n ω) d := by
    simpa only [conditionalSchurOffset, zero_mul, add_zero] using
      canonicalBulk_schurMinEigenvalue_fixedOffset hFJ hn hN hp x y hx hy hg hk hx₀ hy₀
        hpRatio hqRatio hxlim hylim c 0
  have hpen : ∀ᶠ n in atTop, x₀/2 ≤ x n ∧ 0 < y n :=
    (hxlim.eventually_const_lt (half_lt_self hx₀)).mono fun n h ↦ ⟨h.le, hy n⟩
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp hN)
  exact signedSampleSchur_leadingRoot_confinement_at_center P N hn X Y hp x y (half_pos hx₀)
    hpen e L G hG ha (.of_forall fun _ _ h ↦ h)
    (.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg (N n)) _) hd hres

end RidgeCCA.SphericalDesign
