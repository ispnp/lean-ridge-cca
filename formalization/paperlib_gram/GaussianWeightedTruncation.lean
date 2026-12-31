module

public import GaussianLocalPencilCount
public import GaussianTruncationBandwidths
public import RidgeCCA.EdgeTruncationSupremum
import Mathlib.Tactic

/-! # Truncation of the Gaussian weighted trace at the leading noise root -/

public section
namespace RidgeCCA.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

/-- Equation (sm-tail) for the canonical Gaussian bulk. On one event, both choices of
centering, every ordered pencil basis, and every admissible cutoff satisfy the bound.
The last assertion gives the fixed-cutoff consequence when the bandwidth remainder vanishes. -/
theorem canonicalBulk_weightedEdgeTruncation
    (hEdge : FanJohnstoneGaussianLeftEdgeEstimate) (hLaw : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let bounded := fun n ω (τ η b : ℝ) ↦ ∀ (c : Bool),
      let T := S c n ω
      ∀ F : OrderedPencilBasis (ridgeCrossMatrix T) (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ (x n) (y n)),
        let s := F.root ⟨0,dim n⟩
        let values := smoothedEdgeTailNorms (N n) F.root (fun j ↦ edgeModeWeight T (F.basis j)) s τ η
        BddAbove values ∧ sSup values ≤ b
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ), (∀ᶠ n in atTop, 0 < η n) →
      Tendsto η atTop (𝓝 0) → Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) →
      ∀ ε > (0:ℝ),
        let rem := fun n ↦ (N n:ℝ)^(ε-1) / η n
        let good := fun n ↦ {ω | ∀ τ : ℝ, η n ≤ τ → τ < R₀/8 →
          bounded n ω τ (η n) (64*K*Real.sqrt τ + 3*rem n)}
        Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) ∧
          (Tendsto rem atTop (𝓝 0) → ∀ τ > (0:ℝ), τ < R₀/8 → ∀ b > 64*K*Real.sqrt τ,
            Tendsto (fun n ↦ (P n).real {ω | ¬ bounded n ω τ (η n) b}) atTop (𝓝 0)) := by
  classical
  intro pair X Y S dim bounded P
  let (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp only [P,canonicalBulkLaw]
    infer_instance
  obtain ⟨R₀,hR,K,hK,hcount⟩ := canonicalBulk_localPencilCount hEdge hLaw hn hN hp x y
    hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim
  refine ⟨R₀,hR,K,hK,?_⟩
  intro η hpos hlim hscale ε hε rem good
  let η' n := if 0 < η n then η n else 1
  have hpos' (n : ℕ) : 0 < η' n := by
    dsimp only [η']
    split_ifs with h
    · exact h
    · exact zero_lt_one
  have heq : η' =ᶠ[atTop] η := hpos.mono fun n h ↦ ite_eq_left h
  have hs : Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η' n) atTop (𝓝 0) := by
    apply hscale.congr'
    filter_upwards [heq] with n he
    rw [he]
  have hcountFail := (hcount η' hpos' (hlim.congr' heq.symm) hs ε hε).1
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcountFail
      (.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [heq,hpos] with n he hη
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hbad horig
    apply hbad
    intro τ hlo hhi c
    have count := (horig c).2.2
    change HasLocalEdgeCount (N n) (fun j ↦ selectedRidgeRoot (x n) (y n) j (S c n ω))
      (selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω)) (η' n) R₀ 2 K ((N n:ℝ)^ε) at count
    rw [he] at count
    have hS : (S c n ω).PosSemidef := by
      simpa only [S,bulkGram,conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
          (inv_nonneg.mpr (Nat.cast_nonneg (N n)) : 0 ≤ (N n:ℝ)⁻¹)
    apply (hasUniformEdgeTruncation_iff_sup _ _ _ _ _ _ _).mp
    exact uniformEdgeTruncation_of_selectedLocalEdgeCount (N n) (S c n ω) (x n) (y n)
      (dim n) (hn n) hS (hx n) (hy n) hη hlo hhi hK.le count
  refine ⟨hfail,probReal_tendsto_one_of_failure P good hfail,?_⟩
  intro hr τ hτ hhi b hb
  have hbound : Tendsto (fun n ↦ 64*K*Real.sqrt τ + 3*rem n) atTop (𝓝 (64*K*Real.sqrt τ)) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := 64*K*Real.sqrt τ)).add ((tendsto_const_nhds (x := (3:ℝ))).mul hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfail
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [hlim.eventually_lt_const hτ,hbound.eventually_lt_const hb] with n hsmall hslack
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hbad hgood
  apply hbad
  intro c T F
  obtain ⟨hfinite,hub⟩ := hgood τ hsmall.le hhi c F
  exact ⟨hfinite,hub.trans hslack.le⟩

end RidgeCCA.SphericalDesign

