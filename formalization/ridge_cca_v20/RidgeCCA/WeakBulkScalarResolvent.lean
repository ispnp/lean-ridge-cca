module

public import RidgeCCA.WeakBulkScalarCompact
public import RidgeCCA.WeakBulkResolventDensity

/-! # Weak convergence of scalar bulk measures from exterior resolvents -/

public section
namespace RidgeCCA
open MeasureTheory Set
open scoped NNReal

local notation "I" => Set.Icc (-1 : ℝ) 1

/-- Bounded positive measures on the ridge-root interval have a common deterministic
weak limit as soon as their exterior resolvents have common limits in probability. -/
theorem weakBulkScalar_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (M : ℝ≥0) (m : Bool → ∀ n, Ω n → FiniteMeasure I) (hm : ∀ c n ω, (m c n ω).mass ≤ M)
    (L : ℝ → ℝ) (hL : ∀ c t, 1 < t → TendsToZeroInProbability P
      (fun n ω ↦ (∫ x, (t-(x:ℝ))⁻¹ ∂(m c n ω : Measure I)) - L t)) :
    ∃ μ : FiniteMeasure I, μ.mass ≤ M ∧ (∀ t : ℝ, 1 < t →
      (∫ x, (t-(x:ℝ))⁻¹ ∂(μ : Measure I)) = L t) ∧ ∀ c (f : C(I, ℝ)),
      TendsToZeroInProbability P
        (fun n ω ↦ (∫ x, f x ∂(m c n ω : Measure I)) - ∫ x, f x ∂(μ : Measure I)) := by
  obtain ⟨μ,hM,hμ,hf⟩ := finiteMeasure_limit_of_determining_tests P M m hm bulkResolventKernel
    (fun μ ν hh ↦ bulkFiniteMeasure_ext_resolvent μ ν (fun t ht ↦ hh ⟨t,ht⟩))
    (fun t ↦ L t.val) (fun c t ↦ hL c t.val t.property)
  exact ⟨μ,hM,fun t ht ↦ hμ ⟨t,ht⟩,hf⟩

end RidgeCCA
