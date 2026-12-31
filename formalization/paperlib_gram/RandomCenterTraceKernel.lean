module

public import EdgeTruncationInputs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Tactic
import all ManuscriptSchur
import all GaussianModeWeightInputs
import all EdgeTruncationInputs

set_option maxHeartbeats 1800000

-- From RidgeCCA.SeparatedSmoothing
section
public section
namespace RidgeCCA
open Matrix WithLp Real
open scoped Matrix.Norms.L2Operator
theorem abs_smoothedInverseWeight_sub_inv (η : ℝ) {u : ℝ} (hu : u ≠ 0) :
    |smoothedInverseWeight η u - u⁻¹| = η^2 / (|u| * (u^2 + η^2)) := by
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg η)
  have he : smoothedInverseWeight η u - u⁻¹ = -(η^2 / (u * (u^2 + η^2))) := by
    unfold smoothedInverseWeight
    field_simp [hu, hd.ne']
    ring
  rw [he, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_pos hd]

/-- Away from the leading root the error is quadratic in the bandwidth. -/
theorem abs_smoothedInverseWeight_sub_inv_le (η : ℝ) {g u : ℝ} (hg : 0 < g)
    (hgap : g ≤ |u|) : |smoothedInverseWeight η u - u⁻¹| ≤ η^2/g^3 := by
  rw [abs_smoothedInverseWeight_sub_inv η (abs_pos.mp (hg.trans_le hgap))]
  apply div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
  have hsq := pow_le_pow_left₀ hg.le hgap 2
  rw [sq_abs] at hsq
  calc
    g^3 = g*g^2 := by ring
    _ ≤ |u| * (u^2 + η^2) := mul_le_mul hgap (by linarith only [hsq, sq_nonneg η])
      (sq_nonneg g) (abs_nonneg u)
end RidgeCCA
end
end

-- From RidgeCCA.FixedEdgeCutoffKernel
section
public section
namespace RidgeCCA

open scoped BoundedContinuousFunction

private def boundedOfRange (g : C(ℝ, ℝ)) (M : ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound g M (fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [(hg x).1, (hg y).2], by linarith only [(hg x).2, (hg y).1]⟩)

/-- The piecewise linear cutoff equals one to the left of e−2τ and zero to the right of e−τ. -/
noncomputable def fixedEdgeCutoff (e τ : ℝ) : ℝ →ᵇ ℝ :=
  boundedOfRange ⟨fun x ↦ max 0 (min 1 ((e-τ-x)/τ)), by fun_prop⟩ 1
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fixedEdgeCutoff_spec (e : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∀ x, 0 ≤ fixedEdgeCutoff e τ x ∧ fixedEdgeCutoff e τ x ≤ 1) ∧
    (∀ x, x ≤ e-2*τ → fixedEdgeCutoff e τ x = 1) ∧
    (∀ x, e-τ ≤ x → fixedEdgeCutoff e τ x = 0) := by
  refine ⟨fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_⟩
  · intro x hx
    change max 0 (min 1 ((e-τ-x)/τ)) = 1
    rw [min_eq_left ((le_div_iff₀ hτ).mpr (by linarith)), max_eq_right zero_le_one]
  · intro x hx
    change max 0 (min 1 ((e-τ-x)/τ)) = 0
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hτ.le))

private noncomputable def clampedInverse (t₀ τ : ℝ) (hτ : 0 < τ) : ℝ →ᵇ ℝ :=
  boundedOfRange ⟨fun x ↦ (max τ (t₀-x))⁻¹,
    ((continuous_const.max (continuous_const.sub continuous_id)).inv₀
      (fun x ↦ (hτ.trans_le (le_max_left τ (t₀-x))).ne'))⟩ τ⁻¹
    (fun _ ↦ ⟨inv_nonneg.mpr (hτ.le.trans (le_max_left _ _)), inv_anti₀ hτ (le_max_left _ _)⟩)

/-- The denominator is clamped at τ, giving a bounded continuous test on the whole line. -/
noncomputable def cutoffInverseTest (χ : ℝ →ᵇ ℝ) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) : ℝ →ᵇ ℝ :=
  χ * clampedInverse t₀ τ hτ

theorem cutoffInverseTest_apply (χ : ℝ →ᵇ ℝ) {t₀ e τ : ℝ} (hτ : 0 < τ) (he : e ≤ t₀)
    (hzero : ∀ x, e-τ ≤ x → χ x = 0) (x : ℝ) :
    cutoffInverseTest χ t₀ hτ x = χ x * (t₀-x)⁻¹ := by
  change χ x * (max τ (t₀-x))⁻¹ = χ x * (t₀-x)⁻¹
  by_cases hx : e-τ ≤ x
  · simp [hzero x hx]
  · rw [max_eq_right (by linarith : τ ≤ t₀-x)]

/-- Perturbing t and smoothing the inverse give separate errors on the cutoff support. -/
theorem abs_smoothed_sub_cutoffInverseTest_le (χ : ℝ →ᵇ ℝ) {η t t₀ e τ : ℝ}
    (hτ : 0 < τ) (he : e ≤ t₀) (hunit : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hzero : ∀ x, e-τ ≤ x → χ x = 0) (ht : |t-t₀| ≤ τ/2) (x : ℝ) :
    |χ x * smoothedInverseWeight η (t-x) - cutoffInverseTest χ t₀ hτ x| ≤
      η^2/(τ/2)^3 + |t-t₀|/(τ/2)^2 := by
  rw [cutoffInverseTest_apply χ hτ he hzero]
  by_cases hx : e-τ ≤ x
  · simp only [hzero x hx, zero_mul, sub_zero, abs_zero]
    positivity
  have hg : 0 < τ/2 := half_pos hτ
  have h₁ : τ/2 ≤ t-x := by linarith only [hx, he, (abs_le.mp ht).1]
  have h₂ : τ/2 ≤ t₀-x := by linarith only [hx, he, hτ]
  have hp₁ := hg.trans_le h₁
  have hp₂ := hg.trans_le h₂
  have hshift : |(t-x)⁻¹ - (t₀-x)⁻¹| ≤ |t-t₀|/(τ/2)^2 := by
    have id : (t-x)⁻¹ - (t₀-x)⁻¹ = -(t-t₀)/((t-x)*(t₀-x)) := by
      field_simp [hp₁.ne', hp₂.ne']
      ring
    rw [id, abs_div, abs_neg, abs_of_pos (mul_pos hp₁ hp₂)]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hg)
    rw [sq]
    exact mul_le_mul h₁ h₂ hg.le hp₁.le
  rw [← mul_sub, abs_mul, abs_of_nonneg (hunit x).1]
  calc χ x * _ ≤ |smoothedInverseWeight η (t-x) - (t₀-x)⁻¹| :=
         mul_le_of_le_one_left (abs_nonneg _) (hunit x).2
       _ ≤ |smoothedInverseWeight η (t-x) - (t-x)⁻¹| + |(t-x)⁻¹ - (t₀-x)⁻¹| := abs_sub_le _ _ _
       _ ≤ _ := add_le_add (abs_smoothedInverseWeight_sub_inv_le η hg (h₁.trans (le_abs_self _)))
         hshift

end RidgeCCA
end
end

-- From RidgeCCA.LimitingRidgeEdgeMass
section
public section
namespace RidgeCCA

open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction

/-- Integral of a test function against the trace of the empirical weighted spectral
measure. Each ordered root carries its score covariance trace divided by n. -/
@[expose] noncomputable def ridgeEdgeTraceTest {p q : ℕ} (n : ℕ)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (f : ℝ →ᵇ ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i,
    (edgeModeWeight S (selectedRidgeDirection x y i S)).trace * f (selectedRidgeRoot x y i S)
end RidgeCCA
end
end

-- From RidgeCCA.RidgeMatrixTraceTest
section
public section
namespace RidgeCCA
open Matrix SphericalDesign
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Evaluate a scalar test function at each selected ridge root and sum the corresponding
score covariance matrices, with the test values as weights and divisor `n`. -/
@[expose] noncomputable def ridgeMatrixTraceTest (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (f : ℝ → ℝ) : Two :=
  (n:ℝ)⁻¹ • ∑ i, f (selectedRidgeRoot x y i S) • edgeModeWeight S (selectedRidgeDirection x y i S)

/-- The trace of the matrix test is the scalar test against the empirical trace measure. -/
theorem trace_ridgeMatrixTraceTest (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ) (f : ℝ →ᵇ ℝ) :
    (ridgeMatrixTraceTest n S x y f).trace = ridgeEdgeTraceTest n S x y f := by
  simp only [ridgeMatrixTraceTest,ridgeEdgeTraceTest,trace_smul,trace_sum,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Changing the test by at most `b` on the selected roots changes the matrix test by at most
`(p+q)b/n` in operator norm. Repeated roots are counted with multiplicity. -/
theorem ridgeMatrixTraceTest_norm_sub_le (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y) (f g : ℝ → ℝ) (b : ℝ)
    (hfg : ∀ i, |f (selectedRidgeRoot x y i S) - g (selectedRidgeRoot x y i S)| ≤ b) :
    ‖ridgeMatrixTraceTest n S x y f - ridgeMatrixTraceTest n S x y g‖ ≤
      ((p+q:ℕ):ℝ) / n * b := by
  classical
  obtain ⟨F,_,hF⟩ := selectedRidgeBasis_spec S hS hx hy
  let V := fun i ↦ edgeModeWeight S (selectedRidgeDirection x y i S)
  let w := fun i ↦ f (selectedRidgeRoot x y i S) - g (selectedRidgeRoot x y i S)
  have hV (i) : ‖V i‖ ≤ 1 := by
    have h := ordered_edgeModeWeight_bounds hS hx.le hy.le F i
    simp only [hF] at h
    simpa [V] using norm_weighted_modes_le ({i} : Finset _) V (fun _ ↦ 1)
      (by simpa [V] using h.1) (by simpa [V] using h.2) (by simp)
  have hsum : ‖∑ i, w i • V i‖ ≤ ((p+q:ℕ):ℝ) * b := calc
    _ ≤ ∑ i, ‖w i • V i‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fin (Fintype.card I), b := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hV i)).trans (hfg i)
    _ = _ := by simp
  unfold ridgeMatrixTraceTest
  rw [← smul_sub,← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end RidgeCCA
end
end

-- From RidgeCCA.RandomLevelPerturbation
section
public section
namespace RidgeCCA

open Filter MeasureTheory
open scoped Topology

/-- A local perturbation bound transfers the fixed-level limit to a random level.
The displacement and the fixed-level error may be computed from the same observations. -/
theorem randomLevelPerturbation_tendsToZero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {E E₀ Z : ∀ n, Ω n → ℝ} {η : ℕ → ℝ} {g M : ℝ}
    (hg : 0 < g) (hM : 0 ≤ M) (hη : Tendsto η atTop (𝓝 0))
    (hfixed : TendsToZeroInProbability P E₀) (hZ : TendsToZeroInProbability P Z)
    (hcompare : ∀ᶠ n in atTop, ∀ ω, |Z n ω| ≤ g →
      |E n ω| ≤ |E₀ n ω| + M * (η n ^ 2 / g ^ 3 + |Z n ω| / g ^ 2)) :
    TendsToZeroInProbability P E := by
  intro ε hε
  let L := M / g^2
  have hL : 0 ≤ L := div_nonneg hM (sq_nonneg g)
  let δ := min g (ε / (3*(1+L)))
  have hden : 0 < 3*(1+L) := by linarith
  have hδ : 0 < δ := lt_min hg (div_pos hε hden)
  have hscale : Tendsto (fun n ↦ M*(η n^2/g^3)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul ((hη.pow 2).div_const (g^3))
  have hthird : 0 < ε/3 := by linarith
  have htail := (hfixed (ε/3) hthird).add (hZ δ hδ)
  rw [zero_add] at htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hcompare, hscale.eventually_lt_const hthird] with n hc hs
  apply (measure_mono (t := {ω : Ω n | ε/3 ≤ |E₀ n ω|} ∪ {ω : Ω n | δ ≤ |Z n ω|}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  change ε ≤ |E n ω| at hω
  change ε/3 ≤ |E₀ n ω| ∨ δ ≤ |Z n ω|
  by_contra! h
  have hgω := h.2.trans_le (min_le_left _ _)
  have hδω := (lt_div_iff₀ hden).mp (h.2.trans_le (min_le_right _ _))
  have hZω : |Z n ω| * L < ε/3 := by nlinarith only [hδω, abs_nonneg (Z n ω)]
  have hsplit : M*(η n^2/g^3 + |Z n ω| / g^2) = M*(η n^2/g^3) + |Z n ω| * L := by
    dsimp [L]; ring
  have hE := hc ω hgω.le
  rw [hsplit] at hE
  linarith only [hω, hE, hs, hZω, h.1]

end RidgeCCA
end
end

-- From RidgeCCA.CutoffSmoothedTrace
section
public section
namespace RidgeCCA

open Filter Matrix MeasureTheory SphericalDesign
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The part of the smoothed trace retained by the cutoff χ, with the sign of (sm-trace). -/
@[expose] noncomputable def cutoffSmoothedRidgeTrace {p q : ℕ} (n : ℕ)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (χ : ℝ →ᵇ ℝ) (η t : ℝ) : Two :=
  -ridgeMatrixTraceTest n S x y (fun z ↦ χ z * smoothedInverseWeight η (t-z))

end RidgeCCA
end
end

-- From RidgeCCA.TwoSchurOrderNorm
section
public section
namespace RidgeCCA.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

-- The Löwner bounds and the norm bound describe the same interval of eigenvalues.
private theorem hermitian_norm_iff_scalar_bounds {H : Two} (hH : H.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖H‖ ≤ r ↔ (-r) • (1 : Two) ≤ H ∧ H ≤ r • (1 : Two) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    algebraMap_le_iff_le_spectrum (R := ℝ) (a := H) hH.isSelfAdjoint,
    le_algebraMap_iff_spectrum_le (R := ℝ) (a := H) hH.isSelfAdjoint]
  constructor
  · intro hn
    have bounded {s : ℝ} (hs : s ∈ spectrum ℝ H) : |s| ≤ r :=
      (spectrum.norm_le_norm_of_mem hs).trans hn
    exact ⟨fun _ hs ↦ (abs_le.mp (bounded hs)).1, fun _ hs ↦ (abs_le.mp (bounded hs)).2⟩
  · rintro ⟨lo,hi⟩
    calc
      ‖H‖ = ‖diagonal hH.eigenvalues‖ := by
        conv_lhs => rw [hH.spectral_theorem]
        simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
          ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      _ ≤ r := by
        rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
        intro i
        have hs := hH.eigenvalues_mem_spectrum_real i
        exact abs_le.mpr ⟨lo _ hs,hi _ hs⟩

/-- An operator norm error of at most r gives a lower bound in the Löwner order. -/
theorem two_sub_smul_one_le_of_norm {X M : Two} {r : ℝ}
    (hX : X.IsHermitian) (hM : M.IsHermitian) (h : ‖X-M‖ ≤ r) : M - r • 1 ≤ X := by
  have lo := ((hermitian_norm_iff_scalar_bounds (hX.sub hM) ((norm_nonneg _).trans h)).mp h).1
  calc
    M - r • 1 = (-r) • (1 : Two) + M := by rw [neg_smul]; abel
    _ ≤ (X-M) + M := add_le_add_left lo M
    _ = X := sub_add_cancel ..

/-- If both endpoints of a Löwner bracket are within operator norm distance r
of the target, every symmetric matrix between them has the same error bound. -/
theorem two_norm_sub_le_of_bracket {A X B M : Two} {r : ℝ}
    (hA : A.IsHermitian) (hX : X.IsHermitian) (hB : B.IsHermitian) (hM : M.IsHermitian)
    (hAX : A ≤ X) (hXB : X ≤ B) (ha : ‖A-M‖ ≤ r) (hb : ‖B-M‖ ≤ r) : ‖X-M‖ ≤ r := by
  have hr := (norm_nonneg _).trans ha
  have lo := ((hermitian_norm_iff_scalar_bounds (hA.sub hM) hr).mp ha).1
  have hi := ((hermitian_norm_iff_scalar_bounds (hB.sub hM) hr).mp hb).2
  exact (hermitian_norm_iff_scalar_bounds (hX.sub hM) hr).mpr
    ⟨lo.trans (sub_le_sub_right hAX M),(sub_le_sub_right hXB M).trans hi⟩

end RidgeCCA.SphericalDesign
end
end

-- From RidgeCCA.EmpiricalCutoffTail
section
public section
namespace RidgeCCA
open Matrix SphericalDesign
open scoped MatrixOrder Matrix.Norms.L2Operator BoundedContinuousFunction

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The full smoothed trace with the negative sign in (sm-trace). -/
@[expose] noncomputable def smoothedRidgeTrace (n : ℕ) (S : Matrix I I ℝ) (x y η t : ℝ) : Two :=
  -ridgeMatrixTraceTest n S x y (fun z ↦ smoothedInverseWeight η (t-z))

set_option maxHeartbeats 1000000 in
/-- If the leading root lies below `e+τ`, the modes removed by the cutoff are within
`3*τ` of that root. At every exterior level, their positive semidefinite contribution is
bounded above in the Löwner order by the corresponding edge tail, including at ties. -/
theorem smoothedRidgeTrace_sub_cutoff_le (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    {e τ η t B : ℝ} (hτ : 0 < τ) (hse : selectedRidgeRoot x y ⟨0,dim⟩ S ≤ e+τ)
    (ht : selectedRidgeRoot x y ⟨0,dim⟩ S ≤ t)
    (htail : HasUniformEdgeTruncation n S x y dim (3*τ) η B) :
    ‖smoothedRidgeTrace n S x y η t -
      cutoffSmoothedRidgeTrace n S x y (fixedEdgeCutoff e τ) η t‖ ≤ B := by
  classical
  obtain ⟨F,hd,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  let d := fun i ↦ selectedRidgeRoot x y i S
  let s := d ⟨0,dim⟩
  let V := fun i ↦ edgeModeWeight S (selectedRidgeDirection x y i S)
  let k := fun i ↦ smoothedInverseWeight η (t-d i)
  let χ := fixedEdgeCutoff e τ
  let a := fun i ↦ (1 - χ (d i)) * k i
  let c := fun i ↦ if s-d i ≤ 3*τ then k i else 0
  let Z := fun (v : Fin (Fintype.card I) → ℝ) ↦ (n:ℝ)⁻¹ • ∑ i, v i • V i
  have hV (i) : 0 ≤ V i := by
    simpa only [V,hw] using (ordered_edgeModeWeight_bounds hS hx.le hy.le F i).1.nonneg
  have hmono {v v' : Fin (Fintype.card I) → ℝ} (h : ∀ i, v i ≤ v' i) : Z v ≤ Z v' := by
    apply smul_le_smul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ)⁻¹)
    exact Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_right (h i) (hV i)
  have hk (i) : 0 ≤ k i := by
    have his := F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ i from Nat.zero_le _)
    simp only [hd] at his
    exact div_nonneg (sub_nonneg.mpr (his.trans ht)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨hχ,hleft,_⟩ := fixedEdgeCutoff_spec e hτ
  have ha : 0 ≤ Z a := by
    have h := hmono (v := fun _ ↦ 0) (v' := a)
      (fun i ↦ mul_nonneg (sub_nonneg.mpr (hχ _).2) (hk i))
    simpa [Z] using h
  have hac : Z a ≤ Z c := by
    apply hmono
    intro i
    by_cases hi : s-d i ≤ 3*τ
    · simpa only [a,c,ite_eq_left hi,one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 (hχ (d i)).1) (hk i)
    · have hs : s ≤ e+τ := hse
      have hχi : χ (d i) = 1 := hleft _ (by linarith)
      simp only [a,c,ite_eq_right hi,hχi,sub_self,zero_mul,le_refl]
  have hZc : Z c = smoothedEdgeTail n d V s (3*τ) η t := by
    unfold Z smoothedEdgeTail
    rw [Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s-d i ≤ 3*τ
    · simp only [c,k,ite_eq_left hi]
    · simp only [c,ite_eq_right hi,zero_smul]
  have hB : ‖Z c‖ ≤ B := by
    rw [hZc]
    have hroot : F.root = d := funext hd
    simpa only [hroot,hw,s,V] using htail F t (by simpa only [hd] using ht)
  have hnorm : ‖Z a‖ ≤ B := by
    have hzero : ‖(0:Two)-0‖ ≤ B := by
      simpa only [sub_zero,norm_zero] using (norm_nonneg (Z c)).trans hB
    have h := two_norm_sub_le_of_bracket (A := 0) (M := 0) isHermitian_zero
      ha.posSemidef.isHermitian (ha.trans hac).posSemidef.isHermitian isHermitian_zero
      ha hac hzero (by simpa only [sub_zero] using hB)
    simpa only [sub_zero] using h
  have heq : -(smoothedRidgeTrace n S x y η t -
      cutoffSmoothedRidgeTrace n S x y χ η t) = Z a := by
    let v := fun i ↦ χ (d i) * k i
    change -(-Z k - -(Z v)) = Z a
    rw [neg_sub_neg,neg_sub]
    simp only [Z,← smul_sub,← Finset.sum_sub_distrib]
    apply congrArg ((n:ℝ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_smul]
    apply congrArg (· • V i)
    dsimp only [a,v]
    ring
  rwa [← norm_neg,heq]

end RidgeCCA
end
end

