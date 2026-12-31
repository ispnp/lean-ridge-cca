module

public import GaussianLocalPencilCount
public import GaussianTruncationBandwidths
import Mathlib.Tactic

/-! # The empirical center and the leading noise root in Lemma C.3 -/

public section
namespace RidgeCCA.SphericalDesign

open Filter MeasureTheory Matrix Set WithLp
open scoped Topology

/-- The empirical Schur center for either centering convention converges to the same
deterministic edge along every convergent sequence of positive penalties. -/
theorem canonicalBulk_conditionalEdge_tendsTo {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let Y := fun n ω ↦ schurObservationProjection (N n) c *
      (canonicalBulkViewPair (N n) (p n) (q n) ω).1
    TendsToZeroInProbability (fun n ↦ canonicalBulkLaw (N n) (p n) (q n)) (fun n ω ↦
      ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y n ω) -
        companionConditionalEdge g k x₀ y₀) := by
  intro Y
  let P n := gaussianDesignLaw (N n) (q n)
  let obs (c' : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) :=
    schurObservationProjection (N n) c' * D
  let R := fun n (i : Fin (N n)) (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦ toLp 2 (D i)
  have hrows (c' : Bool) n D : ccaAnalysisRows (R n) 0 c' D = obs c' n D :=
    ccaAnalysisRows_zero_eq_schurProjection (R n) c' D
  have hgram := canonicalGaussianGramLimits N q hn hN hk hqRatio
  let edge n D := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (obs c n D)
  have hlim : TendsToZeroInProbability P (fun n D ↦ edge n D-companionConditionalEdge g k x₀ y₀) := by
    have h := ridgeHatConditionalEdge_tendsTo_companionConditionalEdge P hn R (fun _ ↦ 0)
      y hy hk hy₀ hylim p (.of_forall hp) x hg hpRatio hx₀ hxlim
      (fun c' ↦ by simpa only [hrows] using (hgram c').1)
      (fun c' f ↦ by simpa only [hrows] using (hgram c').2 f) c
    simpa only [hrows] using h
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim δ hδ) (fun _ ↦ zero_le)
  intro n
  let Z := fun ω ↦ (canonicalBulkViewPair (N n) (p n) (q n) ω).1
  have hZ : MeasurePreserving Z (canonicalBulkLaw (N n) (p n) (q n)) (P n) :=
    measurePreserving_fst.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
  exact hZ.measure_preimage_le {D | δ ≤ |edge n D - companionConditionalEdge g k x₀ y₀|}

/-- The leading noise root converges to the deterministic edge. The conditional edge
uses only the marginal Gaussian Gram limits, and the signed left-edge estimate gives
the vanishing distance from the root to that conditional edge. -/
theorem canonicalBulk_leadingRoot_tendsTo (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let roots := fun c n ω j ↦ selectedRidgeRoot (x n) (y n) j
      (bulkGram (N n) (fromCols (X c n ω) (Y c n ω)))
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    TendsToZeroInProbability (fun n ↦ canonicalBulkLaw (N n) (p n) (q n)) (fun n ω ↦
      roots c n ω ⟨0,dim n⟩ - companionConditionalEdge g k x₀ y₀) := by
  intro pair X Y roots dim δ hδ
  let P n := canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  let E n ω := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
  let s n ω := roots c n ω ⟨0,dim n⟩
  let e := companionConditionalEdge g k x₀ y₀
  let d n := (N n : ℝ)^(-(2/3:ℝ))
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp (tendsto_natCast_atTop_atTop.comp hN)
  have he : TendsToZeroInProbability P (fun n ω ↦ E n ω-e) :=
    canonicalBulk_conditionalEdge_tendsTo hn hN hp x y hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim c
  have hr := canonicalBulk_leadingRoot_confinement hEdge hn hN hp x y hx hy hg hk hx₀ hy₀
    hpRatio hqRatio hxlim hylim c
  let A := fun n ↦ {ω | δ/2 < |s n ω-E n ω|}
  let B := fun n ↦ {ω | δ/2 ≤ |E n ω-e|}
  have hA : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (A n))).mp
      (hr.bandwidth (η := fun _ ↦ δ/2) (.of_forall fun _ ↦ half_pos hδ)
        (by simpa only [zero_div] using hd.div_const (δ/2))).1
  have hsum := hA.add (he (δ/2) (half_pos hδ))
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := A n ∪ B n) ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra h
  have ha : |s n ω-E n ω| ≤ δ/2 := le_of_not_gt fun h' ↦ h (Or.inl h')
  have hb : |E n ω-e| < δ/2 := lt_of_not_ge fun h' ↦ h (Or.inr h')
  change δ ≤ |s n ω-e| at hω
  linarith only [hω.trans (abs_sub_le (s n ω) (E n ω) e),ha,hb]

/-- In any fixed sufficiently small window about the limiting edge, the number of
ordered roots, with multiplicity, is bounded for both centerings on one event. -/
theorem canonicalBulk_fixedWindow_rootCount (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let roots := fun c n ω j ↦ selectedRidgeRoot (x n) (y n) j
      (bulkGram (N n) (fromCols (X c n ω) (Y c n ω)))
    let e := companionConditionalEdge g k x₀ y₀
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ r > (0:ℝ), 2*r ≤ R₀ →
      let good := fun n ↦ {ω | ∀ c : Bool,
        ((Finset.univ.filter fun j ↦ |roots c n ω j-e| ≤ r).card : ℝ) ≤
          K*(N n)*(2*r*Real.sqrt (2*r)) + (N n:ℝ)^(1/2:ℝ)}
      Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real (good n)ᶜ) atTop (𝓝 0) := by
  classical
  intro pair X Y roots e
  let P n := canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsFiniteMeasure (P n) := by dsimp only [P,canonicalBulkLaw]; infer_instance
  let E c n ω := ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
  obtain ⟨R₀,hR,K,hK,hcount⟩ := canonicalBulk_localPencilCount hEdge hLaw hn hN hp x y
    hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim
  refine ⟨R₀,hR,K,hK,?_⟩
  intro r hr hcap good
  let η := fun n ↦ 1 * (N n : ℝ)^(-(1/3:ℝ))
  have hη (n : ℕ) : 0 < η n := by
    dsimp only [η]
    exact mul_pos zero_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hn n) _)
  have bw := powerEdgeBandwidth_along (c := 1) (κ := 1/3) (ε := 1/2) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN
  have counted := (hcount η hη bw.2.1 bw.2.2.1 (1/2) (by norm_num)).1
  let far := fun c n ↦ {ω | r ≤ |E c n ω-e|}
  have hfar (c : Bool) : Tendsto (fun n ↦ (P n).real (far c n)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (far c n))).mpr
    exact canonicalBulk_conditionalEdge_tendsTo hn hN hp x y hy hg hk hx₀ hy₀ hpRatio hqRatio
      hxlim hylim c r hr
  have hall := (counted.add (hfar false)).add (hfar true)
  simp only [add_zero] at hall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [bw.2.1.eventually_lt_const (show 0 < 2*r by positivity)] with n hsmall
  apply (measureReal_mono (s₂ := (_ ∪ far false n) ∪ far true n) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  intro ω hbad
  by_contra hout
  apply hbad
  intro c
  have hcounts := (not_not.mp (fun h ↦ hout (Or.inl (Or.inl h))) c).2.1
  have hnear : |E c n ω-e| < r := by
    apply lt_of_not_ge
    intro h
    cases c
    · exact hout (Or.inl (Or.inr h))
    · exact hout (Or.inr h)
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hcounts (2*r) hsmall.le hcap)
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have hj' : |roots c n ω j-e| ≤ r := (Finset.mem_filter.mp hj).2
  have htri := abs_sub_le (roots c n ω j) e (E c n ω)
  rw [abs_sub_comm e] at htri
  linarith

end RidgeCCA.SphericalDesign
