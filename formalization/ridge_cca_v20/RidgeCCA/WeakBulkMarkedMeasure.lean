module

public import RidgeCCA.MatrixTraceVariation
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all RidgeCCA.MatrixTraceVariation
import Mathlib.Tactic

/-! # Matrix measures obtained by weighting a distribution of spectral modes -/

public section
namespace RidgeCCA
open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator MatrixOrder BoundedContinuousFunction

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
/-- A root together with its positive semidefinite score weight. -/
abbrev BulkMarkedMode := Set.Icc (-1 : ℝ) 1 × {A : Two // A.PosSemidef ∧ ‖A‖ ≤ 1}

instance : CompactSpace {A : Two // A.PosSemidef ∧ ‖A‖ ≤ 1} := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_closedBall (0 : Two) 1).of_isClosed_subset
    (Matrix.posSemidef_is_closed.inter (isClosed_le continuous_norm continuous_const))
    (fun A h ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using h.2)

instance : MeasurableSpace BulkMarkedMode := borel _
instance : BorelSpace BulkMarkedMode := ⟨rfl⟩

private abbrev loc (a : BulkMarkedMode) : ℝ := a.1.val
private abbrev wt (a : BulkMarkedMode) : Two := a.2.val

private theorem loc_cont : Continuous loc := continuous_subtype_val.comp continuous_fst
private theorem wt_cont : Continuous wt := continuous_subtype_val.comp continuous_snd

private theorem wt_int (π : Measure BulkMarkedMode) [IsFiniteMeasure π] : Integrable wt π :=
  Integrable.of_bound wt_cont.aestronglyMeasurable 1 (.of_forall fun a ↦ a.2.property.2)

/-- Weight each atom by its score matrix and project onto the root coordinate. -/
noncomputable def bulkMarkedMatrixMeasure (π : Measure BulkMarkedMode) :
    VectorMeasure ℝ Two := (π.withDensityᵥ wt).map loc

private theorem marked_apply (π : Measure BulkMarkedMode) [IsFiniteMeasure π]
    (s : Set ℝ) (hs : MeasurableSet s) :
    bulkMarkedMatrixMeasure π s = ∫ a in loc ⁻¹' s, wt a ∂π := by
  rw [bulkMarkedMatrixMeasure, VectorMeasure.map_apply _ loc_cont.measurable hs,
    withDensityᵥ_apply (wt_int π) (loc_cont.measurable hs)]

private noncomputable abbrev trL := (traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap

private noncomputable def weightedLaw (π : Measure BulkMarkedMode) (T : Two →L[ℝ] ℝ) :
    Measure ℝ := (π.withDensity (fun a ↦ ENNReal.ofReal (T (wt a)))).map loc

private theorem weighted_finite (π : Measure BulkMarkedMode) [IsFiniteMeasure π]
    (T : Two →L[ℝ] ℝ) : IsFiniteMeasure (weightedLaw π T) := by
  have : IsFiniteMeasure (π.withDensity (fun a ↦ ENNReal.ofReal (T (wt a)))) :=
    isFiniteMeasure_withDensity_ofReal (T.integrable_comp (wt_int π)).2
  unfold weightedLaw
  infer_instance

private theorem weighted_apply (π : Measure BulkMarkedMode) [IsFiniteMeasure π]
    (T : Two →L[ℝ] ℝ) (hp : ∀ a, 0 ≤ T (wt a)) (s : Set ℝ) (hs : MeasurableSet s) :
    (weightedLaw π T).real s = T (bulkMarkedMatrixMeasure π s) := by
  rw [marked_apply π s hs, ← T.integral_comp_comm (wt_int π).integrableOn]
  rw [weightedLaw, measureReal_def, Measure.map_apply loc_cont.measurable hs,
    withDensity_apply _ (loc_cont.measurable hs),
    ← ofReal_integral_eq_lintegral_ofReal (T.integrable_comp (wt_int π)).integrableOn
      (.of_forall hp), ENNReal.toReal_ofReal (integral_nonneg hp)]

private theorem weighted_integral (π : Measure BulkMarkedMode) (T : Two →L[ℝ] ℝ)
    (hp : ∀ a, 0 ≤ T (wt a)) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(weightedLaw π T) = ∫ a, f (loc a) * T (wt a) ∂π := by
  rw [weightedLaw, integral_map loc_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hm : Measurable (fun a ↦ ENNReal.ofReal (T (wt a))) :=
    (T.continuous.comp wt_cont).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (fun a ↦ f (loc a))]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_comm]

/-- The scalar trace measure of the weighted matrix distribution. -/
noncomputable def bulkMarkedTraceMeasure (π : Measure BulkMarkedMode) : Measure ℝ :=
  weightedLaw π trL

instance (π : Measure BulkMarkedMode) [IsFiniteMeasure π] :
    IsFiniteMeasure (bulkMarkedTraceMeasure π) := weighted_finite π trL

theorem bulkMarkedMatrixMeasure_posSemidef (π : Measure BulkMarkedMode) [IsFiniteMeasure π]
    (s : Set ℝ) (hs : MeasurableSet s) : (bulkMarkedMatrixMeasure π s).PosSemidef := by
  rw [marked_apply π s hs, ← Matrix.nonneg_iff_posSemidef]
  exact integral_nonneg fun a ↦ Matrix.nonneg_iff_posSemidef.mpr a.2.property.1

theorem bulkMarkedMatrixMeasure_trace (π : Measure BulkMarkedMode) [IsFiniteMeasure π]
    (s : Set ℝ) (hs : MeasurableSet s) :
    (bulkMarkedMatrixMeasure π s).trace = (bulkMarkedTraceMeasure π).real s :=
  (weighted_apply π trL (fun a ↦ a.2.property.1.trace_nonneg) s hs).symm

/-- Each matrix entry of the vector integral is the ordinary integral of the
corresponding marked test. The off-diagonal entries may have either sign. -/
theorem bulkMarkedMatrixMeasure_integral_entry (π : Measure BulkMarkedMode) [IsFiniteMeasure π]
    (f : ℝ →ᵇ ℝ) (i j : Fin 2) :
    (∫ᵛ x, f x ∂•(bulkMarkedMatrixMeasure π)) i j =
      ∫ a, f (a.1 : ℝ) * a.2.val i j ∂π := by
  let E := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  let T : Two →L[ℝ] ℝ := E + (1 + ‖E‖) • trL
  let μ := bulkMarkedMatrixMeasure π
  let ν := bulkMarkedTraceMeasure π
  have lower (A : Two) (hA : A.PosSemidef) : A.trace ≤ T A := by
    have hn := (E.le_opNorm A).trans
      (mul_le_mul_of_nonneg_left (matrixPosSemidef_opNorm_le_trace hA) (norm_nonneg E))
    change |E A| ≤ _ at hn
    change A.trace ≤ E A + (1+‖E‖)*A.trace
    linarith only [(abs_le.mp hn).1]
  have pos (a : BulkMarkedMode) : 0 ≤ T (wt a) :=
    a.2.property.1.trace_nonneg.trans (lower _ a.2.property.1)
  have := weighted_finite π T
  have leν : ν ≤ weightedLaw π T := by
    apply Measure.le_iff.mpr
    intro s hs
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ν.real s ≤ (weightedLaw π T).real s
    rw [weighted_apply π T pos s hs, ← bulkMarkedMatrixMeasure_trace π s hs]
    exact lower _ (bulkMarkedMatrixMeasure_posSemidef π s hs)
  have hd := matrixTrace_variation_le μ ν (bulkMarkedMatrixMeasure_posSemidef π)
    (bulkMarkedMatrixMeasure_trace π)
  have heq := scalar_integral_apply T μ (weightedLaw π T) (hd.trans leν)
    (fun s hs ↦ (weighted_apply π T pos s hs).symm) (f.integrable (weightedLaw π T))
  have htr := matrixTrace_integral_eq μ ν (bulkMarkedMatrixMeasure_posSemidef π)
    (bulkMarkedMatrixMeasure_trace π) (f.integrable ν)
  rw [weighted_integral π T pos f] at heq
  change _ = ∫ x, f x ∂weightedLaw π trL at htr
  rw [weighted_integral π trL (fun a ↦ a.2.property.1.trace_nonneg) f] at htr
  let F := fun a : BulkMarkedMode ↦ f (loc a) * E (wt a)
  let G := fun a : BulkMarkedMode ↦ f (loc a) * trL (wt a)
  have integr (L : Two →L[ℝ] ℝ) :
      Integrable (fun a ↦ f (loc a) * L (wt a)) π :=
    ((f.continuous.comp loc_cont).mul (L.continuous.comp wt_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun a ↦ f (loc a) * T (wt a)) = fun a ↦ F a + (1+‖E‖)*G a := by
    funext a
    rw [show T (wt a) = E (wt a) + (1+‖E‖)*trL (wt a) from rfl]
    dsimp only [F,G]
    ring
  rw [he, integral_add (integr E) ((integr trL).const_mul _), integral_const_mul] at heq
  change E (∫ᵛ x, f x ∂•μ) + (1+‖E‖)*(∫ᵛ x, f x ∂•μ).trace = _ at heq
  change (∫ᵛ x, f x ∂•μ).trace = ∫ a, G a ∂π at htr
  rw [htr] at heq
  exact add_right_cancel heq

end RidgeCCA
