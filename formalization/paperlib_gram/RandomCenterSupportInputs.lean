module

public import ManuscriptSchur
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Tactic
import all ManuscriptSchur

set_option maxHeartbeats 1800000

-- From RidgeCCA.WeakBulkScalarCompact
section

public section
namespace RidgeCCA
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private theorem asymptoticEventFilter_neBot (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] : (asymptoticEventFilter P).NeBot := by
  rw [neBot_iff]
  intro hbot
  have he : ∅ ∈ asymptoticEventFilter P := empty_mem_iff_bot.mpr hbot
  change Tendsto (fun n ↦ P n {ω | (⟨n,ω⟩ : Σ n, Ω n) ∉ (∅ : Set (Σ n, Ω n))}) atTop (𝓝 0) at he
  simp at he
end RidgeCCA
end
end

-- From RidgeCCA.WeakBulkScalarSupport
section
public section
namespace RidgeCCA
open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A weak limit has no mass above the edge when all tests supported strictly above
that edge vanish with probability tending to one. -/
theorem weakBulkScalar_ae_le_of_vanishing_tests (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (Z : ∀ n, Ω n → (ℝ →ᵇ ℝ) → ℝ) {e : ℝ}
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P
      (fun n ω ↦ Z n ω f - ∫ t, f t ∂ν))
    (hzero : ∀ b : ℝ, e < b → ∀ f : ℝ →ᵇ ℝ, (∀ t ≤ b, f t = 0) →
      TendsToZeroInProbability P (fun n ω ↦ Z n ω f)) :
    ∀ᵐ t ∂ν, t ≤ e := by
  have hU (b : ℝ) (hb : e < b) : ∀ᵐ t ∂ν, t ≤ b := by
    let g : C(ℝ, ℝ) := ⟨fun t ↦ max 0 (min 1 (t-b)), by fun_prop⟩
    have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 1 :=
      ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    let f := BoundedContinuousFunction.mkOfBound g 1 (fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [(hg x).1, (hg x).2, (hg y).1, (hg y).2])
    have hz (t : ℝ) (ht : t ≤ b) : f t = 0 := by
      change max 0 (min 1 (t-b)) = 0
      exact max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr ht))
    have hl := tendsto_asymptoticEventFilter P (fun n ω ↦ Z n ω f)
    have _ := asymptoticEventFilter_neBot P
    have hI : (∫ t, f t ∂ν) = 0 := tendsto_nhds_unique ((hl _).mpr (hweak f))
      ((hl 0).mpr (by simpa only [sub_zero] using hzero b hb f hz))
    have hvan := (integral_eq_zero_iff_of_nonneg (fun t ↦ (hg t).1)
      (BoundedContinuousFunction.integrable ν f)).mp hI
    filter_upwards [hvan] with t ht
    change max 0 (min 1 (t-b)) = 0 at ht
    by_contra! h
    exact (lt_of_lt_of_le (lt_min zero_lt_one (sub_pos.mpr h)) (le_max_right ..)).ne' ht
  have hQ (q : ℚ) : ∀ᵐ t ∂ν, e < (q : ℝ) → t ≤ (q : ℝ) := by
    by_cases h : e < (q : ℝ)
    · exact (hU q h).mono fun _ h' _ ↦ h'
    · exact .of_forall fun _ h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr hQ] with t ht
  by_contra! h
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn h
  exact hqt.not_ge (ht q hq)
end RidgeCCA
end
end

-- From RidgeCCA.MatrixTraceVariation
section
public section
namespace RidgeCCA

open Matrix MeasureTheory ContinuousLinearMap
open scoped Matrix.Norms.L2Operator ENNReal

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The operator norm of a positive semidefinite real matrix is at most its trace. -/
theorem matrixPosSemidef_opNorm_le_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  let h := hA.isHermitian
  calc
    ‖A‖ = ‖diagonal h.eigenvalues‖ := by
      conv_lhs => rw [h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ ≤ A.trace := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hA.trace_nonneg]
      intro i
      rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i), h.trace_eq_sum_eigenvalues]
      exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The trace measure dominates the operator-norm variation on every set. -/
theorem matrixTrace_variation_le (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ s, MeasurableSet s → (μ s).PosSemidef)
    (htrace : ∀ s, MeasurableSet s → (μ s).trace = ν.real s) : μ.variation ≤ ν := by
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro s hs
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top ν s)).mp
  simpa only [toReal_eNorm, ← measureReal_def, ← htrace s hs] using
    matrixPosSemidef_opNorm_le_trace (hpos s hs)

private theorem scalar_integral_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (T : F →L[ℝ] ℝ) (μ : VectorMeasure ℝ F) (ν : Measure ℝ)
    (hdom : μ.variation ≤ ν) (htrace : ∀ s, MeasurableSet s → T (μ s) = ν.real s)
    {f : ℝ → ℝ} (hf : Integrable f ν) : T (∫ᵛ z, f z ∂•μ) = ∫ z, f z ∂ν := by
  let B : ℝ →L[ℝ] F →L[ℝ] ℝ := (compL ℝ F F ℝ T) ∘L (lsmul ℝ ℝ)
  have hμ := dominatedFinMeasAdditive_cbmApplyMeasure μ B
  have hν := hμ.of_measure_le hdom B.opNorm_nonneg
  have hcomm : T (∫ᵛ z, f z ∂•μ) = ∫ᵛ z, f z ∂[B; μ] := by
    apply (hf.mono_measure hdom).induction
      (P := fun v ↦ T (∫ᵛ z, v z ∂•μ) = ∫ᵛ z, v z ∂[B; μ])
    · intro a s hs hμs
      simp only [VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _ hs hμs.ne]
      rfl
    · intro v w _ hv hw hv' hw'
      simp only [Pi.add_apply, VectorMeasure.integral_fun_add hv hw, map_add, hv', hw']
    · exact isClosed_eq (T.continuous.comp VectorMeasure.continuous_integral)
        VectorMeasure.continuous_integral
    · intro v w hvw _ hv
      simpa only [← VectorMeasure.integral_congr_ae hvw] using hv
  change T (∫ᵛ z, f z ∂•μ) = _
  rw [hcomm]
  rw [VectorMeasure.integral_eq_setToFun, MeasureTheory.integral_eq_setToFun]
  calc
    _ = setToFun ν (μ.transpose B) hν f :=
      (setToFun_congr_measure_of_integrable 1 (by simp) (by simpa using hdom) hν hμ f hf).symm
    _ = _ := by
      apply setToFun_congr_left' _ _ (fun s hs _ ↦ ?_)
      apply ContinuousLinearMap.ext
      intro a
      rw [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply,
        weightedSMul_apply]
      change T (a • μ s) = ν.real s • a
      rw [map_smul, htrace s hs, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Integration against the trace measure commutes with the matrix trace for every
scalar function integrable with respect to the trace measure. -/
theorem matrixTrace_integral_eq (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ s, MeasurableSet s → (μ s).PosSemidef)
    (htrace : ∀ s, MeasurableSet s → (μ s).trace = ν.real s)
    {f : ℝ → ℝ} (hf : Integrable f ν) : (∫ᵛ z, f z ∂•μ).trace = ∫ z, f z ∂ν :=
  scalar_integral_apply (traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap μ ν
    (matrixTrace_variation_le μ ν hpos htrace) htrace hf

end RidgeCCA
end
end

