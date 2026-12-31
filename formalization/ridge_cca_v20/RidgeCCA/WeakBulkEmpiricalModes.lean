module

public import RidgeCCA.WeakBulkMarkedMeasure
public import RidgeCCA.RidgeMatrixTraceTest
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Representing the empirical matrix trace by a finite measure of marked roots -/

public section
namespace RidgeCCA
open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology Matrix.Norms.L2Operator NNReal ENNReal

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I

private theorem mode_bounds (S : Matrix I I ℝ) {x y : ℝ} (hS : S.PosSemidef)
    (hx : 0 < x) (hy : 0 < y) (i : Fin N) :
    selectedRidgeRoot x y i S ∈ Icc (-1) 1 ∧
    (edgeModeWeight S (selectedRidgeDirection x y i S)).PosSemidef ∧
    ‖edgeModeWeight S (selectedRidgeDirection x y i S)‖ ≤ 1 := by
  obtain ⟨F,hr,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  have h := ordered_edgeModeWeight_bounds hS hx.le hy.le F i
  have hd := ridgeRoot_mem_Icc S hS hx hy ⟨F.basis i,F.basis.ne_zero i,F.eigen i⟩
  simp only [hr,hw] at h hd
  exact ⟨hd,h.1,(matrixPosSemidef_opNorm_le_trace h.1).trans h.2⟩

private noncomputable def modeAt (S : Matrix I I ℝ) {x y : ℝ} (h : S.PosSemidef ∧ 0<x ∧ 0<y)
    (i : Fin N) : BulkMarkedMode :=
  let b := mode_bounds S h.1 h.2.1 h.2.2 i
  (⟨_,b.1⟩,⟨_,b.2⟩)

private noncomputable def atoms (n : ℕ) (point : Fin N → BulkMarkedMode) :
    FiniteMeasure BulkMarkedMode :=
  ⟨((n : ℝ≥0)⁻¹) • ∑ i, Measure.dirac (point i), inferInstance⟩

private theorem atoms_mass (n : ℕ) (point : Fin N → BulkMarkedMode) :
    ((atoms n point).mass : ℝ) = ((p+q : ℕ) : ℝ)/n := by
  rw [FiniteMeasure.mass]
  change ((((((n : ℝ≥0)⁻¹) • ∑ i, Measure.dirac (point i)) univ).toNNReal : ℝ≥0) : ℝ) = _
  simp [Measure.coe_finsetSum, Finset.sum_apply, div_eq_mul_inv]
  rw [← smul_add]
  change (↑(ENNReal.toNNReal ((↑((n : ℝ≥0)⁻¹) : ℝ≥0∞) * ((p : ℝ≥0∞) + q))) : ℝ) = _
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_add (by simp) (by simp)]
  simp [mul_comm]

private theorem atoms_integral (n : ℕ) (point : Fin N → BulkMarkedMode)
    (f : BulkMarkedMode → ℝ) (hf : Continuous f) :
    ∫ a, f a ∂(atoms n point : Measure BulkMarkedMode) = (n : ℝ)⁻¹ * ∑ i, f (point i) := by
  change ∫ a, f a ∂(((n : ℝ≥0)⁻¹) • ∑ i, Measure.dirac (point i)) = _
  rw [integral_smul_nnreal_measure,integral_finsetSum_measure
    (fun i _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable,NNReal.smul_def,smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_natCast]

/-- A bounded finite measure of the sample modes. Outside the supplied dimension bound or
positive-penalty regime its value is zero. Those indices disappear in the limiting proof. -/
noncomputable def bulkEmpiricalModes (M : ℝ≥0) (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ) :
    {π : FiniteMeasure BulkMarkedMode // π.mass ≤ M} := by
  classical
  by_cases h : S.PosSemidef ∧ 0 < x ∧ 0 < y
  · by_cases hm : ((p+q : ℕ) : ℝ)/n ≤ M
    · exact ⟨atoms n (modeAt S h), by exact_mod_cast (atoms_mass n (modeAt S h)).trans_le hm⟩
    · exact ⟨0,by simp [FiniteMeasure.mass]⟩
  · exact ⟨0,by simp [FiniteMeasure.mass]⟩

/-- Integrating a scalar root test times one matrix entry recovers precisely the normalized
weighted trace used in Appendix C. -/
theorem bulkEmpiricalModes_integral (M : ℝ≥0) (n : ℕ) (S : Matrix I I ℝ) {x y : ℝ}
    (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y) (hm : ((p+q : ℕ) : ℝ)/n ≤ M)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (g : ℝ → ℝ) (hfg : ∀ z, f z = g (z : ℝ))
    (i j : Fin 2) :
    ∫ a : BulkMarkedMode, f a.1 * a.2.val i j
        ∂((bulkEmpiricalModes M n S x y).val : Measure BulkMarkedMode) =
      ridgeMatrixTraceTest n S x y g i j := by
  have h : S.PosSemidef ∧ 0<x ∧ 0<y := ⟨hS,hx,hy⟩
  simp only [bulkEmpiricalModes,dite_eq_left h,dite_eq_left hm]
  have hc : Continuous (fun a : BulkMarkedMode ↦ f a.1 * a.2.val i j) :=
    (f.continuous.comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem i j)
  rw [atoms_integral _ _ _ hc]
  simp only [ridgeMatrixTraceTest, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, modeAt, hfg]

end RidgeCCA
