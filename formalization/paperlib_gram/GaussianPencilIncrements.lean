module

public import GaussianSchurLimits
import Mathlib.Tactic

/-! # Uniform increments of the Schur matrix for Gaussian noise views -/

public section
namespace RidgeCCA.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- A bound on the largest eigenvalue of the observation Gram matrix also
bounds the feature Gram matrix with the original divisor. -/
private theorem featureGram_le_of_rowGramMax {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (d : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) {M : ℝ}
    (hm : (⨆ i, rowGramSpectrum d X i) ≤ M) :
    (d : ℝ)⁻¹ • (Xᵀ * X) ≤ M • 1 := by
  let A := (d : ℝ)⁻¹ • (Xᵀ * Xᵀᵀ)
  have hA : A.IsHermitian := (rowGram_posSemidef d Xᵀ).isHermitian
  have hupper : A ≤ algebraMap ℝ _ M := by
    apply le_algebraMap_of_spectrum_le _ hA
    intro z hz
    obtain ⟨i,rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hz
    change rowGramSpectrum d Xᵀ i ≤ M
    rw [rowGramSpectrum_iSup_transpose hr hp d X] at hm
    exact (le_ciSup (finite_range _).bddAbove i).trans hm
  simpa only [A, transpose_transpose, Algebra.algebraMap_eq_smul_one] using hupper

/-- With probability tending to one, all Schur increments above a fixed
positive cutoff obey common lower and upper bounds. The same event works
for both centerings and every second-view matrix. -/
theorem canonicalBulk_schur_increment {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hy : ∀ n, 0 < y n) {g x₀ a : ℝ} (hg : 0 < g) (hx₀ : 0 < x₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (ha : 0 < a) :
    ∃ C > (0 : ℝ), Tendsto (fun n ↦ (canonicalBulkLaw (N n) (p n) (q n)).real
      {ω | ∀ (c : Bool) (Y : Matrix (Fin (N n)) (Fin (q n)) ℝ) (u v : ℝ),
        a ≤ u → u ≤ v →
        let X := schurObservationProjection (N n) c * (canonicalBulkViewPair (N n) (p n) (q n) ω).2
        let H := signedSampleSchur (N n) X Y (x n) (y n)
        (x n*(v-u)) • 1 ≤ H v-H u ∧ H v-H u ≤ (C*(v-u)) • 1}ᶜ) atTop (𝓝 0) := by
  let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
  let (n : ℕ) : IsFiniteMeasure (P n) := by
    dsimp only [P, canonicalBulkLaw]
    infer_instance
  let M := (1 + Real.sqrt g)^2 + 1
  let C := x₀ + 1 + (1+(a^2)⁻¹)*M
  let Z := fun n (ω : CanonicalBulkSample (N n) (p n) (q n)) ↦
    (canonicalBulkViewPair (N n) (p n) (q n) ω).2
  let X := fun n c ω ↦ schurObservationProjection (N n) c * Z n ω
  let bad := fun n c ↦ {ω | M < ⨆ j, rowGramSpectrum (N n) (X n c ω) j}
  have hb (c : Bool) : Tendsto (fun n ↦ (P n).real (bad n c)) atTop (𝓝 0) := by
    let S := fun n (D : Matrix (Fin (N n)) (Fin (p n)) ℝ) ↦
      ⨆ j, rowGramSpectrum (N n) (schurObservationProjection (N n) c * D) j
    let T := fun n ↦ {D | 1 ≤ |S n D - (1 + Real.sqrt g)^2|}
    have ht : Tendsto (fun n ↦ gaussianDesignLaw (N n) (p n) (T n)) atTop (𝓝 0) :=
      (canonicalGaussianGramLimits N p hn hN hg hpRatio c).1 1 zero_lt_one
    have ht' := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ (T n))).mpr ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ ↦ measureReal_nonneg)
    intro n
    have hZ : MeasurePreserving (Z n) (P n) (gaussianDesignLaw (N n) (p n)) :=
      measurePreserving_snd.comp (canonicalBulkViewPair_measurePreserving (N n) (p n) (q n))
    have sub : bad n c ⊆ Z n ⁻¹' T n := by
      intro ω hω
      change 1 ≤ |S n (Z n ω) - (1 + Real.sqrt g)^2|
      change (1 + Real.sqrt g)^2 + 1 < S n (Z n ω) at hω
      exact (by linarith : 1 ≤ S n (Z n ω) - (1 + Real.sqrt g)^2).trans (le_abs_self _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono sub).trans
      (hZ.measure_preimage_le (T n)))
  refine ⟨C, by dsimp only [C,M]; positivity, ?_⟩
  have hsum := (hb false).add (hb true)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [hxlim.eventually_lt_const (lt_add_one x₀)] with n hx
  apply (measureReal_mono (μ := P n) (s₂ := bad n false ∪ bad n true) ?_).trans
    (measureReal_union_le _ _)
  intro ω hω
  by_contra hout
  apply hω
  intro c Y u v hu huv
  have hmax : (⨆ j, rowGramSpectrum (N n) (X n c ω) j) ≤ M := by
    apply le_of_not_gt
    intro h
    cases c with
    | false => exact hout (Or.inl h)
    | true => exact hout (Or.inr h)
  have bounds := signedSampleSchur_increment_order (N n) (X n c ω) Y (x n) (hn n)
    (hy n) ha (featureGram_le_of_rowGramMax (hn n) (hp n) (N n) _ hmax) hu huv
  refine ⟨bounds.1, bounds.2.trans ?_⟩
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  exact mul_le_mul_of_nonneg_right (add_le_add_left hx.le _) (sub_nonneg.mpr huv)

end RidgeCCA.SphericalDesign
