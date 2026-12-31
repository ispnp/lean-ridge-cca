module

public import RidgeCCA.OrderedPencil
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # A variational upper bound for the second root of a definite pencil -/

public section
namespace RidgeCCA

open Matrix Module Submodule

variable {d : Type*} [Fintype d] {C B : Matrix d d ℝ}

/-- An upper bound for the generalized Rayleigh quotient on the orthogonal complement
of one direction also bounds the second largest signed root. -/
theorem OrderedPencilBasis.second_root_le_of_orthogonal (F : OrderedPencilBasis C B)
    (dim : 2 ≤ Fintype.card d) (u : d → ℝ) {t : ℝ}
    (h : ∀ v : d → ℝ, v ≠ 0 → u ⬝ᵥ v = 0 → generalizedRayleighQuotient C B v ≤ t) :
    F.root ((1 : Fin 2).castLE dim) ≤ t := by
  classical
  let k := (1 : Fin 2).castLE dim
  let V := span ℝ (Set.range (F.leading k))
  let L : V →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ u).comp V.subtype
  have hV : finrank ℝ V = 2 := F.leading_finrank k
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [hV, finrank_self] at hle
    omega
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv₀ : (v : d → ℝ) ≠ 0 := fun e ↦ hne (Subtype.ext e)
  have horth : u ⬝ᵥ (v : d → ℝ) = 0 := hv
  exact ((F.courantFischer k).1 v v.property hv₀).trans (h v hv₀ horth)

end RidgeCCA
