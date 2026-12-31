module

public import RidgeCCA.PowerEdgeBandwidth
public import RidgeCCA.QuarticEdgeBandwidth

/-! # Edge truncation bandwidths along a sequence of sample sizes -/

public section
namespace RidgeCCA

open Filter Asymptotics
open scoped Topology

/-- Every bandwidth condition in Lemma C.1 holds along any sample sizes tending to infinity. -/
theorem EdgeTruncationBandwidth.along {η : ℕ → ℝ} {ε : ℝ} {N : ℕ → ℕ}
    (h : EdgeTruncationBandwidth η ε) (hN : Tendsto N atTop atTop) :
    (∀ᶠ n in atTop, 0 < η (N n)) ∧
    Tendsto (fun n ↦ η (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ (-(2/3) : ℝ) / η (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ (ε-1) / η (N n)) atTop (𝓝 0) :=
  ⟨hN.eventually h.eventually_pos, h.tendsto_zero.comp hN, h.confinement.comp hN,
    h.remainder.comp hN⟩

/-- Under the quartic condition, the count exponent is `1/8` and the local-law
cutoff uses `a = 1/2`, also along varying sample sizes. -/
theorem quarticEdgeBandwidth_along {η : ℕ → ℝ} {N : ℕ → ℕ}
    (hpos : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n : ℝ) * (η n)^4 / Real.log n) atTop atTop)
    (hN : Tendsto N atTop atTop) :
    (∀ᶠ n in atTop, 0 < η (N n)) ∧
    Tendsto (fun n ↦ η (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ (-(2/3) : ℝ) / η (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ (1/8-1 : ℝ) / η (N n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (N n : ℝ) ^ (-1+1/2 : ℝ) ≤ η (N n)) ∧
    (fun n ↦ Real.log (1 / η (N n))) =O[atTop] (fun n ↦ Real.log (N n : ℝ)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (EdgeTruncationBandwidth.of_quartic hpos hzero hquartic).along hN
  obtain ⟨_, _, hscale, hlog⟩ := quarticEdgeBandwidth hpos hzero hquartic
  exact ⟨h₁, h₂, h₃, h₄, hN.eventually hscale, hlog.comp_tendsto hN⟩

/-- Power bandwidths also allow exponents above the range of the quartic condition. -/
theorem powerEdgeBandwidth_along {c κ ε : ℝ} {N : ℕ → ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hκ₂ : κ < 2/3) (hε : 0 < ε) (hεκ : ε < 1-κ)
    (hN : Tendsto N atTop atTop) :
    let η := fun n : ℕ ↦ c * (N n : ℝ) ^ (-κ)
    (∀ᶠ n in atTop, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (N n : ℝ) ^ (-(2/3) : ℝ) / η n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (N n : ℝ) ^ (ε-1) / η n) atTop (𝓝 0) :=
  (EdgeTruncationBandwidth.power hc hκ hκ₂ hε hεκ).along hN

end RidgeCCA
