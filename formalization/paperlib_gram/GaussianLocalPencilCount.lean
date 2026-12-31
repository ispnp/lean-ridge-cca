module

public import GaussianRootConfinement
public import GaussianPencilIncrements
public import GaussianSchurWindows
public import PencilCountInputs
import all RidgeCCA.ConditionalDyadicSchurCount
import Mathlib.Tactic

/-! # Local counts of the Gaussian ridge pencil at its empirical edge -/

public section
namespace RidgeCCA.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped MatrixOrder Topology

private abbrev Typical {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (A : ∀ n, Ω n → Prop) :=
  Tendsto (fun n ↦ (P n).real {ω | ¬ A n ω}) atTop (𝓝 0)

private theorem Typical.mono_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A B : ∀ n, Ω n → Prop}
    (hA : Typical P A) (h : ∀ᶠ n in atTop, ∀ ω, A n ω → B n ω) : Typical P B := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [h] with n hi
  exact measureReal_mono (μ := P n) (fun ω hω ha ↦ hω (hi ω ha))

private theorem Typical.both {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A B : ∀ n, Ω n → Prop}
    (hA : Typical P A) (hB : Typical P B) : Typical P (fun n ω ↦ A n ω ∧ B n ω) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n ↦ (P n).real {ω | ¬ A n ω} + (P n).real {ω | ¬ B n ω}) atTop (𝓝 0)
      by simpa only [add_zero] using hA.add hB) (fun _ ↦ measureReal_nonneg)
  intro n
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases ha : A n ω
  · exact Or.inr fun hb ↦ hω ⟨ha,hb⟩
  · exact Or.inl ha

/-- With probability tending to one, the actual conditional edge confines the largest
ridge root and bounds the number of pencil roots in every closed window of radius
between the bandwidth and a fixed upper radius. One event works for both centerings.
The last conjunct supplies the local count hypothesis of Lemma C.1. -/
theorem canonicalBulk_localPencilCount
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
    let e := fun c n ω ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
    let roots := fun c n ω j ↦ selectedRidgeRoot (x n) (y n) j
      (bulkGram (N n) (fromCols (X c n ω) (Y c n ω)))
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ), (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) → ∀ ε > (0:ℝ),
      let good := fun n ↦ {ω | ∀ c : Bool,
        let d := roots c n ω
        let s := d ⟨0,dim n⟩
        |s-e c n ω| ≤ η n ∧
        (∀ R : ℝ, η n ≤ R → R ≤ R₀ →
          ((Finset.univ.filter fun j ↦ |d j-e c n ω| ≤ R).card : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε) ∧
        HasLocalEdgeCount (N n) d s (η n) R₀ 2 K ((N n:ℝ)^ε)}
      Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real (good n)ᶜ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real (good n)) atTop (𝓝 1) := by
  classical
  intro pair X Y e roots dim
  let P n := canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp only [P,canonicalBulkLaw]
    infer_instance
  choose floor hfloor hcenter using fun c ↦ canonicalBulk_conditionalSchurCenter_regular
    hn hN hp x y hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim c
  let a := min (floor false) (floor true) / 2
  have ha : 0 < a := half_pos (lt_min (hfloor false) (hfloor true))
  have lower (c : Bool) : a+a ≤ floor c := by
    dsimp only [a]
    rw [add_halves]
    cases c
    · exact min_le_left ..
    · exact min_le_right ..
  obtain ⟨C,hC,hinc⟩ := canonicalBulk_schur_increment (q := q) hn hN hp x y hy
    hg hx₀ hpRatio hxlim ha
  obtain ⟨W,hW,K,hK,hschur⟩ := canonicalBulk_schurCount_uniformRadii hLaw hn hN hp x y
    hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim C hC
  let R₀ := min a W
  have hR₀ : 0 < R₀ := lt_min ha hW
  refine ⟨R₀,hR₀,K,hK,?_⟩
  intro η hη hlim hband ε hε good
  have hrad := hschur η hη hlim hband ε hε
  let schur := fun n (ω : CanonicalBulkSample (N n) (p n) (q n)) ↦
    ∀ (c : Bool) (R : ℝ), η n ≤ R → R ≤ W →
      (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c (pair n ω) (C*R) : ℝ) ≤
        K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε
  let inc := fun n (ω : CanonicalBulkSample (N n) (p n) (q n)) ↦
    ∀ (c : Bool) (Y' : Matrix (Fin (N n)) (Fin (q n)) ℝ) (u v : ℝ), a ≤ u → u ≤ v →
      let H := signedSampleSchur (N n) (X c n ω) Y' (x n) (y n)
      (x n*(v-u)) • 1 ≤ H v-H u ∧ H v-H u ≤ (C*(v-u)) • 1
  have hi : Typical P inc := hinc
  have hc : Typical P schur := hrad
  let room := fun c n ω ↦ a+a ≤ e c n ω
  let near := fun c n ω ↦ |roots c n ω ⟨0,dim n⟩ - e c n ω| ≤ η n
  have hr (c : Bool) : Typical P (room c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcenter c)
      (fun _ ↦ measureReal_nonneg)
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω hcent
    exact hω ((lower c).trans hcent.1)
  have hnear (c : Bool) : Typical P (near c) := by
    have h := canonicalBulk_leadingRoot_confinement hEdge hn hN hp x y hx hy hg hk hx₀ hy₀
      hpRatio hqRatio hxlim hylim c
    have hprob := (h.bandwidth (.of_forall hη) hband).1
    simpa only [Typical,near, not_le] using hprob
  have both (c : Bool) := Typical.both (hr c) (hnear c)
  have hall := Typical.both (Typical.both hi hc) (Typical.both (both false) (both true))
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    change Typical P (fun n ω ↦ ω ∈ good n)
    apply Typical.mono_eventually hall
    filter_upwards [hlim.eventually_lt_const hR₀] with n hsmall
    intro ω hω c
    obtain ⟨hroom,hnr⟩ : room c n ω ∧ near c n ω := by
      cases c
      · exact hω.2.1
      · exact hω.2.2
    have count (R : ℝ) (hlo : η n ≤ R) (hhi : R ≤ R₀) :
        ((Finset.univ.filter fun j ↦ |roots c n ω j-e c n ω| ≤ R).card : ℝ) ≤
          K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε := by
      have margin : a ≤ e c n ω - R := by
        have small := hhi.trans (min_le_left a W)
        change a+a ≤ e c n ω at hroom
        linarith only [small,hroom]
      have cmp := signedSampleSchur_rootCount_le (N n) (X c n ω) (Y c n ω)
        (hn n) (hx n) (hy n) ha hC.le (hω.1.1 c (Y c n ω)) ((hη n).le.trans hlo) margin
      exact (Nat.cast_le.mpr cmp).trans (hω.1.2 c R hlo (hhi.trans (min_le_right ..)))
    refine ⟨hnr,count,e c n ω,EdgeRadiusGrid.dyadic (hη n) hsmall.le,hnr,?_⟩
    intro j
    obtain ⟨lo,hi'⟩ := (EdgeRadiusGrid.dyadic (hη n) hsmall.le).radius_bounds j
    exact count _ lo hi'
  exact ⟨hfail,probReal_tendsto_one_of_failure P good hfail⟩

end RidgeCCA.SphericalDesign
