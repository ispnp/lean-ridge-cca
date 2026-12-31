module

public import GaussianAveragedLocalLaw
public import RidgeCCA.LocalCountRadiusRestriction
import all RidgeCCA.ConditionalDyadicSchurCount
import Mathlib.Tactic

/-! # The Gaussian Schur eigenvalue count between consecutive dyadic radii -/

public section
namespace RidgeCCA.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology

/-- The Schur count at the empirical center holds at every radius between the
bandwidth and a fixed upper radius. The bandwidth may exceed that radius for
finitely many sample sizes. -/
theorem canonicalBulk_schurCount_uniformRadii (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ) / N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (C : ℝ) (hC : 0<C) :
    ∃ R₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ (η : ℕ → ℝ), (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0) →
      ∀ ε > (0:ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
        {ω | ¬ ∀ (c : Bool) (R : ℝ), η n ≤ R → R ≤ R₀ →
          (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c
            (canonicalBulkViewPair (N n) (p n) (q n) ω) (C*R) : ℝ) ≤
            K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
  classical
  let (n : ℕ) : IsFiniteMeasure (canonicalBulkLaw (N n) (p n) (q n)) := by
    unfold canonicalBulkLaw
    infer_instance
  obtain ⟨R₀,hR₀,K,hK,hgrid⟩ := canonicalBulk_conditionalSchur_dyadic_count hFJ
    hn hN hp x y hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim C hC
  refine ⟨R₀,hR₀,4*K,by positivity,?_⟩
  intro η hη hlim hband ε hε
  let η' n := min (η n) R₀
  have hpos n : 0 < η' n := lt_min (hη n) hR₀
  have hle n : η' n ≤ R₀ := min_le_right ..
  have heq : ∀ᶠ n in atTop, η' n = η n :=
    (hlim.eventually_lt_const hR₀).mono fun _ h ↦ min_eq_left h.le
  have hscale : ∀ᶠ n in atTop, (N n:ℝ)^(-1+(1/3:ℝ)) ≤ C*η' n := by
    filter_upwards [heq,hband.eventually_lt_const hC] with n he hh
    rw [he,show (-1:ℝ)+1/3 = -(2/3) by norm_num]
    exact (div_le_iff₀ (hη n)).mp hh.le
  have hfail := hgrid η' hpos hle (1/3) ε (by norm_num) hε hscale
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
    (fun _ ↦ measureReal_nonneg)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hbad
  let grid := EdgeRadiusGrid.dyadic (hpos n) (hle n)
  have hcounts : ∀ (c : Bool) (j : Fin (grid.steps+1)),
      let R := grid.radius j
      (ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c
        (canonicalBulkViewPair (N n) (p n) (q n) ω) (C*R) : ℝ) ≤
        K*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε := not_not.mp hbad
  apply hω
  intro c R hlow hupp
  let pair := canonicalBulkViewPair (N n) (p n) (q n) ω
  let f (r : ℝ) : ℝ := ridgeHatConditionalSchurCount (hn n) (x n) (y n) (hy n) c pair (C*r)
  have hf : Monotone f := by
    intro u v huv
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans
      (mul_le_mul_of_nonneg_left huv hC.le)⟩
  exact EdgeRadiusGrid.count_le_of_dyadic (EdgeRadiusGrid.dyadic (hpos n) (hle n))
    (N n) f hf (hpos n).le hK.le (hcounts c) ((min_le_left ..).trans hlow) hupp

end RidgeCCA.SphericalDesign
