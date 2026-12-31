module

public import ManuscriptSchur
import Mathlib.Tactic

/-! # Confinement of the leading ridge root from the Schur estimate at the center -/

public section
namespace RidgeCCA
open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology

/-- If the smallest Schur eigenvalue at e has absolute value at most x h,
the leading ridge root lies within h of e, provided the lower endpoint is positive. -/
theorem signedSampleSchur_leadingRoot_abs_le_of_center {n r p q : ℕ}
    (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
    (hp : 0 < p) (dim : 0 < Fintype.card (Fin p ⊕ Fin q)) (hn : 0 < n)
    {x y e h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (he : 0 < e-h)
    (hres : |signedSampleSchurMinEigenvalue n X Y x y hp e| ≤ x*h) :
    |selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y)) - e| ≤ h := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hres
  obtain ⟨ble, bre⟩ := signedSampleSchurMinEigenvalue_bracket_from_inner n X Y hp dim hn hx hy
    (show 0 ≤ (0:ℝ) by rfl) hh he (by simpa only [sub_zero] using hhi)
    (by simpa only [add_zero,sub_zero] using hlo)
  exact abs_le.mpr ⟨by linarith only [ble], by linarith only [bre]⟩

/-- Tightness of the Schur residual at a random center implies confinement of the
selected leading root at the same scale. The scalar shift vanishes at the center on a
high-probability event on which the center is bounded away from zero. The number of
rows and the divisor N are separate, so the reduction also applies to contrast rows. -/
theorem signedSampleSchur_leadingRoot_confinement_at_center
    {p q r : ℕ → ℕ} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (P i)] (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
    (X : ∀ i, Ω i → Matrix (Fin (r i)) (Fin (p i)) ℝ)
    (Y : ∀ i, Ω i → Matrix (Fin (r i)) (Fin (q i)) ℝ)
    (hp : ∀ i, 0 < p i) (x y : ℕ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hpen : ∀ᶠ i in atTop, ℓ ≤ x i ∧ 0 < y i)
    (e L : ∀ i, Ω i → ℝ) (G : ∀ i, Set (Ω i))
    (hG : Tendsto (fun i ↦ (P i).real (G i)ᶜ) atTop (𝓝 0)) {a : ℝ} (ha : 0 < a)
    (hshape : ∀ᶠ i in atTop, ∀ ω ∈ G i, a ≤ e i ω ∧ L i ω = 0)
    {d : ℕ → ℝ} (hd : ∀ᶠ i in atTop, 0 ≤ d i) (hdlim : Tendsto d atTop (𝓝 0))
    (hErr : IsBoundedInProbabilityAtRate P (fun i ω ↦
      signedSampleSchurMinEigenvalue (N i) (X i ω) (Y i ω) (x i) (y i) (hp i) (e i ω) -
        L i ω) d) :
    let dim := fun i ↦ (show 0 < Fintype.card (Fin (p i) ⊕ Fin (q i)) by
      have := hp i
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    IsBoundedInProbabilityAtRate P (fun i ω ↦
      selectedRidgeRoot (x i) (y i) ⟨0,dim i⟩ (bulkGram (N i) (fromCols (X i ω) (Y i ω))) -
        e i ω) d := by
  intro dim ε hε
  obtain ⟨K,hK,hprob⟩ := hErr (ε/2) (half_pos hε)
  let M := K/ℓ
  have hM : 0 < M := div_pos hK hℓ
  have hwidth : Tendsto (fun i ↦ M*d i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdlim.const_mul M
  refine ⟨M,hM,?_⟩
  filter_upwards [hpen,hd,hshape,hwidth.eventually_lt_const ha,hprob,
    hG.eventually_lt_const (half_pos hε)] with i hpeni hdi hGi hwi hprob hbad
  let H (ω : Ω i) := signedSampleSchurMinEigenvalue (N i) (X i ω) (Y i ω) (x i) (y i)
    (hp i) (e i ω)
  let s (ω : Ω i) := selectedRidgeRoot (x i) (y i) ⟨0,dim i⟩
    (bulkGram (N i) (fromCols (X i ω) (Y i ω)))
  have hroom : K*d i ≤ x i*(M*d i) := by
    calc K*d i = ℓ*(M*d i) := by dsimp [M]; field_simp [hℓ.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_right hpeni.1 (mul_nonneg hM.le hdi)
  have cover : {ω | M*d i < |s ω-e i ω|} ⊆ (G i)ᶜ ∪ {ω | K*d i < |H ω-L i ω|} := by
    intro ω hω
    by_cases hm : ω ∈ G i
    · right
      by_contra hsmall
      have hs := hGi ω hm
      change ¬ K*d i < |H ω-L i ω| at hsmall
      rw [hs.2,sub_zero] at hsmall
      have hbound := signedSampleSchur_leadingRoot_abs_le_of_center (X i ω) (Y i ω)
        (hp i) (dim i) (hN i) (hℓ.trans_le hpeni.1) hpeni.2 (mul_nonneg hM.le hdi)
        (sub_pos.mpr (hwi.trans_le hs.1)) ((le_of_not_gt hsmall).trans hroom)
      exact (not_lt_of_ge hbound) hω
    · exact Or.inl hm
  exact ((measureReal_mono (μ := P i) cover).trans (measureReal_union_le _ _)).trans
    ((add_le_add hbad.le hprob).trans_eq (add_halves ε))

end RidgeCCA
