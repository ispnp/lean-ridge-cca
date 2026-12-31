module

public import Mathlib.Probability.Kernel.Disintegration.Unique

/-! # Conditional laws under a reconstructible change of observations -/

public section
namespace RidgeCCA

open MeasureTheory ProbabilityTheory

variable {D Z Θ : Type*} [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace Θ]

/-- Changing the observed coordinate pushes forward its marginal by the same map. -/
theorem fst_map_observation (J : Measure (D × Θ)) {f : D → Z} (hf : Measurable f) :
    (J.map (Prod.map f id)).fst = J.fst.map f := by
  simp only [Measure.fst, Measure.map_map measurable_fst (hf.prodMap measurable_id),
    Measure.map_map hf measurable_fst]
  rfl

/-- If the old observation can be recovered from the new observation, its conditional
law, evaluated at that recovery, disintegrates the transformed joint law. -/
theorem posterior_disintegration_of_leftInverse [StandardBorelSpace Θ] [Nonempty Θ]
    (J : Measure (D × Θ)) [IsFiniteMeasure J] {f : D → Z} {g : Z → D}
    (hf : Measurable f) (hg : Measurable g) (hgf : Function.LeftInverse g f) :
    let L := J.map (Prod.map f id)
    L.fst ⊗ₘ (J.condKernel.comap g hg) = L := by
  dsimp only
  rw [fst_map_observation J hf]
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf,
    Measure.map_apply (hf.prodMap measurable_id) hs]
  conv_rhs => rw [← J.disintegrate J.condKernel]
  rw [Measure.compProd_apply ((hf.prodMap measurable_id) hs)]
  congr with d
  rw [Kernel.comap_apply, hgf d]
  rfl

end RidgeCCA
