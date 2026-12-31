module

public import GaussianSchurLimits
import Mathlib.Tactic

/-! # Positivity of the empirical Schur center in the Gaussian noise model -/

public section
namespace RidgeCCA.SphericalDesign

open Filter MeasureTheory Matrix Set WithLp
open scoped Topology BoundedContinuousFunction

/-- For either centering convention, the empirical center is bounded away from zero
and is an exact zero of the finite shifted edge, jointly with probability tending to one. -/
theorem canonicalBulk_conditionalSchurCenter_regular {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let Y := fun n ω ↦ schurObservationProjection (N n) c *
      (canonicalBulkViewPair (N n) (p n) (q n) ω).1
    let E := fun n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y n ω)
    ∃ a > (0 : ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
      {ω | ¬ (a ≤ E n ω ∧ finiteShiftedEdge (p n) (x n)
        (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω)) (E n ω) = 0)}) atTop (𝓝 0) := by
  classical
  intro Y E
  let P n := gaussianDesignLaw (N n) (q n)
  let obs (c' : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) :=
    schurObservationProjection (N n) c' * D
  let R := fun n (i : Fin (N n)) (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦ toLp 2 (D i)
  have hrows (c' : Bool) n D : ccaAnalysisRows (R n) 0 c' D = obs c' n D :=
    ccaAnalysisRows_zero_eq_schurProjection (R n) c' D
  have hgram := canonicalGaussianGramLimits N q hn hN hk hqRatio
  let e := companionConditionalEdge g k x₀ y₀
  have he : 0 < e := (companionConditionalEdge_spec hg hk hx₀ hy₀).1.1
  let edge n D := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (obs c n D)
  have hlimit : TendsToZeroInProbability P (fun n D ↦ edge n D - e) := by
    have lim := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge P hn R (fun _ ↦ 0)
      y hy hk hy₀ hylim p (.of_forall hp) x hg hpRatio hx₀ hxlim
      (fun c' ↦ by simpa only [hrows] using (hgram c').1)
      (fun c' f ↦ by simpa only [hrows] using (hgram c').2 f) c
    simpa only [hrows] using lim
  have ha : 0 < e / 2 := half_pos he
  refine ⟨e / 2, ha, ?_⟩
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ by
    unfold canonicalBulkLaw
    exact measure_ne_top _ _)).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlimit (e / 2) ha)
    (fun _ ↦ zero_le)
  intro n
  let Z := fun ω ↦ (canonicalBulkViewPair (N n) (p n) (q n) ω).1
  have hZ : MeasurePreserving Z (canonicalBulkLaw (N n) (p n) (q n)) (P n) :=
    measurePreserving_fst.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
  let bad := {D | e / 2 ≤ |edge n D - e|}
  refine (measure_mono (t := Z ⁻¹' bad) ?_).trans (hZ.measure_preimage_le bad)
  intro ω hbad
  change e / 2 ≤ |E n ω - e|
  by_contra! hclose
  have hlo : e / 2 ≤ E n ω := by linarith [(abs_lt.mp hclose).1]
  let h := ridgeHatSpectrum (hn n) (y n) (hy n) (Y n ω)
  have htop : 0 < ⨆ j, h j := by
    by_contra! hz
    have hz' : E n ω = 0 := finiteConditionalEdge_eq_zero_of_nonpos (p n) (x n) h hz
    exact (ha.trans_le hlo).ne' hz'
  exact hbad ⟨hlo, (finiteConditionalEdge_spec (hn n) (hp n) (x n) (hx n) h
    (ridgeHatSpectrum_nonneg (hn n) (y n) (hy n) (Y n ω)) htop).2.1⟩

end RidgeCCA.SphericalDesign
