module

public import ManuscriptSchur
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic
import all ManuscriptSchur

set_option maxHeartbeats 1800000

-- From RidgeCCA.HermitianComplexification
section
/-! # Ordered eigenvalues of the complexification of a real symmetric matrix -/

public section
namespace RidgeCCA
open Matrix

variable {d : Type*} {H : Matrix d d ℝ}

/-- Entrywise inclusion into the complex numbers takes a real symmetric matrix
to a Hermitian matrix. -/
theorem realMatrix_complex_isHermitian (hH : H.IsHermitian) :
    (H.map Complex.ofReal).IsHermitian :=
  hH.map _ (fun x ↦ by simp)

/-- The ordered eigenvalues are unchanged by complexification, including multiplicities. -/
theorem realMatrix_complex_orderedEigenvalues [Fintype d] [DecidableEq d] (hH : H.IsHermitian) :
    (realMatrix_complex_isHermitian hH).eigenvalues₀ = hH.eigenvalues₀ := by
  have hroots : (H.map Complex.ofReal).charpoly.roots = H.charpoly.roots.map Complex.ofReal := by
    change (H.map Complex.ofRealHom).charpoly.roots = H.charpoly.roots.map Complex.ofRealHom
    rw [Matrix.charpoly_map, hH.splits_charpoly.roots_map_of_injective Complex.ofReal_injective]
  rw [← List.ofFn_inj, ← (realMatrix_complex_isHermitian hH).sort_roots_charpoly_eq_eigenvalues₀,
    ← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
  rfl

end RidgeCCA
end
end

-- From RidgeCCA.HermitianResolventTrace
section
/-! # Trace of the resolvent of a Hermitian matrix -/

public section
namespace RidgeCCA
open Matrix

/-- At a positive imaginary argument, the ordinary resolvent trace sums the scalar
resolvents of all eigenvalues in an orthonormal eigenbasis, including repetitions. -/
theorem hermitian_resolvent_trace {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    ((H - ((w : ℂ) * Complex.I) • 1)⁻¹).trace =
      ∑ j, ((hH.eigenvalues j : ℂ) - (w : ℂ) * Complex.I)⁻¹ := by
  classical
  let z : ℂ := (w : ℂ) * Complex.I
  let v := fun j ↦ (hH.eigenvalues j : ℂ) - z
  let U := Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
  have hv (j) : v j ≠ 0 := by
    intro hz
    have he := congrArg Complex.im (sub_eq_zero.mp hz)
    simp [z, Complex.mul_im] at he
    exact hw.ne' he.symm
  have hd : diagonal v = diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ) - z • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [v]
    · simp [v, hij]
  have hshift : H - z • 1 = U (diagonal v) := by
    rw [hd, map_sub, map_smul, map_one]
    exact congrArg (fun M ↦ M - z • 1) hH.spectral_theorem
  have hinv : (H - z • 1)⁻¹ = U (diagonal fun j ↦ (v j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hshift, ← map_mul U, diagonal_mul_diagonal]
    simp [hv]
  change ((H - z • 1)⁻¹).trace = ∑ j, (v j)⁻¹
  rw [hinv, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, one_mul, trace_diagonal]

end RidgeCCA
end
end

-- From RidgeCCA.ResolventWindowCount
section
/-! # Counting eigenvalues in a closed interval by the imaginary part of the resolvent trace -/

public section
namespace RidgeCCA
open Matrix

private theorem shifted_inv_im (x w : ℝ) :
    (((x : ℂ) - (w : ℂ)*Complex.I)⁻¹).im = w/(x^2+w^2) := by
  simp [Complex.inv_im, Complex.normSq_apply, pow_two]

/-- Each endpoint of the closed interval contributes exactly one to the upper bound. -/
theorem resolvent_window_endpoint {x w : ℝ} (hw : 0 < w) (hx : |x| = w) :
    2*w*((((x : ℂ) - (w : ℂ)*Complex.I)⁻¹).im) = 1 := by
  have hs : x^2 = w^2 := by rw [← sq_abs x, hx]
  rw [shifted_inv_im, hs]
  field_simp
  nlinarith [sq_pos_of_pos hw]

private theorem window_count_le_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) {w : ℝ} (hw : 0 < w) :
    ((Finset.univ.filter (fun j ↦ |f j| ≤ w)).card : ℝ) ≤ 2*w*∑ j, w/((f j)^2+w^2) := by
  classical
  let S := Finset.univ.filter (fun j ↦ |f j| ≤ w)
  have nonnegTerm (j : ι) : 0 ≤ 2*w*(w/((f j)^2+w^2)) := by positivity
  calc
    (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ S, 2*w*(w/((f j)^2+w^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      have habs : |f j| ≤ w := (Finset.mem_filter.mp hj).2
      have hs : (f j)^2 ≤ w^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f j)) habs 2
      rw [← mul_div_assoc, le_div_iff₀ (show 0 < (f j)^2+w^2 by positivity)]
      linarith only [hs, sq_nonneg w]
    _ ≤ ∑ j, 2*w*(w/((f j)^2+w^2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ ↦ nonnegTerm j)
    _ = _ := (Finset.mul_sum ..).symm

/-- The imaginary part of the unnormalized trace is a sum over the ordered spectrum,
with one term for each eigenvalue index. -/
theorem hermitian_resolvent_trace_im {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    (((H - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im =
      ∑ j, w/((hH.eigenvalues₀ j)^2+w^2) := by
  rw [hermitian_resolvent_trace hH hw, Complex.im_sum]
  simp only [shifted_inv_im]
  exact (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp
    (fun j ↦ w/((hH.eigenvalues₀ j)^2+w^2))

/-- The imaginary part of the resolvent trace at iw bounds the number of eigenvalues
in [−w,w], including both endpoints and each occurrence of a repeated eigenvalue. -/
theorem hermitian_eigenvalue_count_le_resolvent_trace {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    ((Finset.univ.filter (fun j ↦ |hH.eigenvalues₀ j| ≤ w)).card : ℝ) ≤
      2*w*(((H - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  rw [hermitian_resolvent_trace_im hH hw]
  exact window_count_le_sum hH.eigenvalues₀ hw

end RidgeCCA
end
end

-- From RidgeCCA.SchurResolventWindowCount
section
/-! # Resolvent trace bounds for the Schur and pencil counts in Proposition C.2 -/

public section
namespace RidgeCCA
open Matrix SphericalDesign
open scoped MatrixOrder

/-- For a real symmetric matrix the eigenvalues may be counted in its real ordered spectrum,
while the resolvent is evaluated after embedding the entries into the complex numbers. -/
theorem real_eigenvalue_count_le_resolvent_trace {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    ((Finset.univ.filter (fun j ↦ |hH.eigenvalues₀ j| ≤ w)).card : ℝ) ≤
      2*w*(((H.map Complex.ofReal - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  simpa only [realMatrix_complex_orderedEigenvalues hH] using
    hermitian_eigenvalue_count_le_resolvent_trace (realMatrix_complex_isHermitian hH) hw

variable {p q r : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)

/-- The Schur count in Proposition C.2 uses the actual indices of the real Schur eigenvalues. -/
theorem signedSampleSchur_eigenvalue_count_le_resolvent_trace (x y e : ℝ) {w : ℝ} (hw : 0 < w) :
    let H := signedSampleSchur n X Y x y e
    ((Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ w)).card : ℝ) ≤
      2*w*(((H.map Complex.ofReal - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  intro H
  let hH := signedSampleSchur_isHermitian n X Y x y e
  have hc : (Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ w)).card =
      (Finset.univ.filter (fun j ↦ |hH.eigenvalues₀ j| ≤ w)).card := by
    apply Finset.card_equiv (finCongr (Fintype.card_fin p).symm)
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hc]
  exact real_eigenvalue_count_le_resolvent_trace hH hw
end RidgeCCA
end
end

