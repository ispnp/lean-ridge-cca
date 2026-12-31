module

public import RidgeCCA.SphericalCoordinates
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real

/-! # Normalized surface measure on the Euclidean sphere -/

public section

namespace RidgeCCA

open MeasureTheory Set Metric Real
open scoped Pointwise

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Surface measure divided by the surface area of the whole unit sphere. -/
noncomputable def uniformSphereMeasure (n : ℕ) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  (σ univ)⁻¹ • σ

instance [NeZero n] : IsProbabilityMeasure (uniformSphereMeasure n) where
  measure_univ := by
    have h : (volume : Measure E).toSphere univ ≠ 0 := by
      rw [Ne, Measure.measure_univ_eq_zero]
      exact Measure.toSphere_ne_zero _
    rw [uniformSphereMeasure, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- The uniform sphere law viewed in Euclidean space is invariant under linear isometries. -/
theorem sphereLaw_map_isometry (O : E ≃ₗᵢ[ℝ] E) :
    ((uniformSphereMeasure n).map Subtype.val).map O = (uniformSphereMeasure n).map Subtype.val := by
  rw [Measure.map_map O.continuous.measurable measurable_subtype_coe]
  ext s hs
  rw [Measure.map_apply (O.continuous.measurable.comp measurable_subtype_coe) hs,
    Measure.map_apply measurable_subtype_coe hs]
  simp only [uniformSphereMeasure, Measure.smul_apply, smul_eq_mul]
  rw [Measure.toSphere_apply' _ ((O.continuous.measurable.comp measurable_subtype_coe) hs),
    Measure.toSphere_apply' _ (measurable_subtype_coe hs)]
  congr 2
  let cone (s : Set E) := Ioo (0:ℝ) 1 • (Subtype.val '' ((Subtype.val : sphere (0:E) 1 → E) ⁻¹' s))
  have hc : cone (O ⁻¹' s) = O ⁻¹' cone s := by
    ext z
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      have hnorm : ‖O u‖ = 1 := (O.norm_map u).trans (mem_sphere_zero_iff_norm.mp u.property)
      exact ⟨r, hr, O u, ⟨⟨O u, mem_sphere_zero_iff_norm.mpr hnorm⟩, hu, rfl⟩,
        (O.map_smul r u).symm⟩
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, hz⟩
      have hnorm : ‖O.symm u‖ = 1 :=
        (O.symm.norm_map u).trans (mem_sphere_zero_iff_norm.mp u.property)
      refine ⟨r, hr, O.symm u, ⟨⟨O.symm u, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_, rfl⟩, ?_⟩
      · change O (O.symm u) ∈ s
        simpa only [O.apply_symm_apply] using (show (u : E) ∈ s from hu)
      · apply O.injective
        simpa only [map_smul, O.apply_symm_apply] using hz
  change volume (cone (O ⁻¹' s)) = volume (cone s)
  rw [hc]
  exact O.measurePreserving.measure_preimage_emb O.toHomeomorph.measurableEmbedding _

/-- Tail probability for the largest absolute coordinate under normalized surface measure. -/
theorem uniformSphere_maxCoordinate_tail [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure n).real {x | ∃ i, t ≤ √n * |(x : E) i|} ≤ 2*n*exp (-t^2/2) := by
  let μ := (uniformSphereMeasure n).map (Subtype.val : sphere (0:E) 1 → E)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hb : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
    apply (ae_map_iff measurable_subtype_coe.aemeasurable (by measurability)).mpr
    exact ae_of_all _ fun x ↦ (mem_sphere_zero_iff_norm.mp x.property).le
  have h := spherical_maxCoordinate_tail μ sphereLaw_map_isometry hb ht
  rwa [show μ = (uniformSphereMeasure n).map Subtype.val from rfl,
    map_measureReal_apply measurable_subtype_coe (by measurability)] at h

end RidgeCCA
