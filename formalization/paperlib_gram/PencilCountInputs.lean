module

public import ManuscriptSchur
public import RidgeCCA.EdgeTruncationGrid
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic
import all ManuscriptSchur

set_option maxHeartbeats 1800000

-- From RidgeCCA.EdgeConfinementRate
section
public section
namespace RidgeCCA

open Filter MeasureTheory Set
open scoped Topology

/-- A bandwidth larger than the stochastic scale contains the deviation with probability
tending to one. -/
theorem IsBoundedInProbabilityAtRate.bandwidth {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} {d η : ℕ → ℝ} (hZ : IsBoundedInProbabilityAtRate P Z d)
    (hη : ∀ᶠ n in atTop, 0 < η n) (hr : Tendsto (fun n ↦ d n / η n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | η n < |Z n ω|}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real {ω | |Z n ω| ≤ η n}) atTop (𝓝 1) := by
  let bad := fun n ↦ {ω | η n < |Z n ω|}
  have hbad : Tendsto (fun n ↦ (P n).real (bad n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ hb ↦ .of_forall fun _ ↦ hb.trans_le measureReal_nonneg, ?_⟩
    intro ε hε
    obtain ⟨M, _, hM⟩ := hZ (ε/2) (half_pos hε)
    have hlim := hr.const_mul M
    rw [mul_zero] at hlim
    filter_upwards [hη, hlim.eventually_lt_const zero_lt_one, hM] with n hpos hsmall hbound
    change M * (d n / η n) < 1 at hsmall
    rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at hsmall
    have hsub : bad n ⊆ {ω | M * d n < |Z n ω|} := fun _ h ↦ hsmall.trans h
    exact ((measureReal_mono hsub).trans hbound).trans_lt (half_lt_self hε)
  refine ⟨hbad, ?_⟩
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub hbad
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have hcover := measureReal_union_le (μ := P n) (bad n) (bad n)ᶜ
  rw [union_compl_self, probReal_univ] at hcover
  have hc : (bad n)ᶜ = {ω | |Z n ω| ≤ η n} := by ext; simp [bad]
  rw [hc] at hcover
  change 1 - (P n).real (bad n) ≤ _
  linarith only [hcover]

end RidgeCCA
end
end

-- From RidgeCCA.LocalPencilCount
section
public section
namespace RidgeCCA

open Filter Matrix MeasureTheory Set SphericalDesign
open scoped MatrixOrder Topology

/-- A vanishing failure probability implies that the success probability tends to one,
including for events described by a supremum over a continuum. -/
theorem probReal_tendsto_one_of_failure {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (E : ∀ n, Set (Ω n))
    (h : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := by
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have cover := measureReal_union_le (μ := P n) (E n) (E n)ᶜ
  rw [union_compl_self, probReal_univ] at cover
  change 1 - _ ≤ (P n).real (E n)
  linarith only [cover]

end RidgeCCA
end
end

-- From RidgeCCA.EdgeTruncation
section
public section
namespace RidgeCCA
open Matrix Set SphericalDesign
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι]
/-- The local count in Lemma C.1. The center and the grid may depend on the sample.
Each occurrence of a repeated eigenvalue contributes one to the count. -/
@[expose] def HasLocalEdgeCount (n : ℕ) (d : ι → ℝ) (s η R₀ b C E : ℝ) : Prop :=
  ∃ (e : ℝ) (G : EdgeRadiusGrid η R₀ b), |s-e| ≤ η ∧
    ∀ j, ((Finset.univ.filter fun i ↦ |d i-e| ≤ G.radius j).card : ℝ) ≤
      C*n*(G.radius j * Real.sqrt (G.radius j)) + E
end RidgeCCA
end
end

-- From RidgeCCA.BranchZeroCount
section
public section
namespace RidgeCCA

open Finset

/-- Count roots in a closed window by branches small at its center. A repeated root
uses one branch per unit of multiplicity, and distinct roots use disjoint sets of branches. -/
theorem branchZeroCount_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (b : κ → ℝ → ℝ) (e R C : ℝ)
    (hfiber : ∀ t : ℝ, |t-e| ≤ R →
      (univ.filter (fun i ↦ f i = t)).card = (univ.filter (fun j ↦ b j t = 0)).card)
    (hunique : ∀ (j : κ) (u v : ℝ), |u-e| ≤ R → |v-e| ≤ R →
      b j u = 0 → b j v = 0 → u = v)
    (hcenter : ∀ (j : κ) (t : ℝ), |t-e| ≤ R → b j t = 0 → |b j e| ≤ C*R) :
    (univ.filter (fun i ↦ |f i-e| ≤ R)).card ≤
      (univ.filter (fun j ↦ |b j e| ≤ C*R)).card := by
  classical
  let roots := univ.filter (fun i ↦ |f i-e| ≤ R)
  let zeros := fun t : ℝ ↦ univ.filter (fun j ↦ b j t = 0)
  have inWindow {t : ℝ} (ht : t ∈ roots.image f) : |t-e| ≤ R := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2
  have disjointZeros : (↑(roots.image f) : Set ℝ).PairwiseDisjoint zeros := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro j hju hjv
    exact huv (hunique j u v (inWindow hu) (inWindow hv) (mem_filter.mp hju).2 (mem_filter.mp hjv).2)
  calc
    roots.card = ∑ t ∈ roots.image f, (roots.filter (fun i ↦ f i = t)).card :=
      card_eq_sum_card_image f roots
    _ = ∑ t ∈ roots.image f, (zeros t).card := by
      apply sum_congr rfl
      intro t ht
      rw [← show (univ.filter (fun i ↦ f i = t)).card = (zeros t).card from hfiber t (inWindow ht)]
      congr 1
      ext i
      simp only [roots, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hi ↦ ⟨hi.symm ▸ inWindow ht, hi⟩⟩
    _ = ((roots.image f).biUnion zeros).card := (card_biUnion disjointZeros).symm
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨t, ht, hjt⟩ := mem_biUnion.mp hj
      exact mem_filter.mpr ⟨mem_univ _, hcenter j t (inWindow ht) (mem_filter.mp hjt).2⟩

end RidgeCCA
end
end

-- From RidgeCCA.PencilDetMultiplicity
section
public section
namespace RidgeCCA
open Matrix Polynomial

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The determinant of the matrix polynomial zB − C. -/
noncomputable def pencilDetPolynomial (C B : Matrix d d ℝ) : Polynomial ℝ :=
  (Matrix.of fun i j ↦ Polynomial.X * Polynomial.C (B i j) - Polynomial.C (C i j)).det

/-- The algebraic multiplicity of a pencil root counts its occurrences in an ordered eigenbasis. -/
theorem OrderedPencilBasis.detPolynomial_rootMultiplicity {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (t : ℝ) :
    (pencilDetPolynomial C B).rootMultiplicity t =
      (Finset.univ.filter (fun k ↦ F.root k = t)).card := by
  classical
  have factor : pencilDetPolynomial C B =
      Polynomial.C B.det * ∏ k, (Polynomial.X - Polynomial.C (F.root k)) := by
    apply Polynomial.funext
    intro z
    have evalDet : (pencilDetPolynomial C B).eval z = (z • B - C).det := by
      rw [pencilDetPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [RingHom.mapMatrix_apply, smul_eq_mul]
      exact mul_comm _ _
    rw [evalDet, F.det_shift_eq_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp
  rw [factor, ← Polynomial.count_roots, Polynomial.roots_C_mul _ F.metric_pos.det_pos.ne']
  let roots := Finset.univ.val.map F.root
  have hp : (∏ k, (Polynomial.X - Polynomial.C (F.root k))) =
      (roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod := by
    simp only [roots, Multiset.map_map, Finset.prod, Function.comp_def]
  rw [hp, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_map]
  simp only [Finset.card, Finset.filter_val, eq_comm (a := t)]

end RidgeCCA
end
end

-- From RidgeCCA.PencilRootNullity
section
public section
namespace RidgeCCA

open Matrix Module

/-- The multiplicity of a root of a symmetric definite pencil is the nullity
of its shift, including when the shift is invertible. -/
theorem OrderedPencilBasis.root_count_eq_shift_nullity {d : Type*} [Fintype d] [DecidableEq d]
    {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B) (t : ℝ) :
    (Finset.univ.filter (fun j ↦ F.root j = t)).card =
      finrank ℝ (LinearMap.ker (t • B - C).mulVecLin) := by
  classical
  let K := t • B - C
  let T := B⁻¹ * K
  have hu := B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit
  have hvec (j) : T *ᵥ F.basis j = (t - F.root j) • F.basis j := by
    simp only [T, K, ← mulVec_mulVec, sub_mulVec, smul_mulVec, F.eigen, ← sub_smul, mulVec_smul]
    rw [mulVec_mulVec, nonsing_inv_mul B hu, one_mulVec]
  have hdiag : LinearMap.toMatrix F.basis F.basis T.mulVecLin =
      diagonal (fun j ↦ t - F.root j) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change F.basis.repr (T *ᵥ F.basis j) i = _
    rw [hvec, map_smul, F.basis.repr_self, diagonal_apply]
    by_cases h : i = j <;> simp [h]
  have hr : K.rank = (Finset.univ.filter (fun j ↦ F.root j ≠ t)).card := calc
    K.rank = T.rank := (rank_mul_eq_right_of_isUnit_det B⁻¹ K
      (B⁻¹.isUnit_iff_isUnit_det.mp F.metric_pos.inv.isUnit)).symm
    _ = (LinearMap.toMatrix F.basis F.basis T.mulVecLin).rank := by
      rw [Matrix.rank_eq_finrank_range_toLin _ F.basis F.basis, Matrix.toLin_toMatrix]
      rfl
    _ = _ := by
      rw [hdiag, rank_diagonal, Fintype.card_subtype]
      simp only [sub_ne_zero, @ne_comm _ t]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j ↦ F.root j = t)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have dim := K.mulVecLin.finrank_range_add_finrank_ker
  change K.rank + finrank ℝ (LinearMap.ker K.mulVecLin) = _ at dim
  rw [hr, finrank_fintype_fun_eq_card] at dim
  change _ = finrank ℝ (LinearMap.ker K.mulVecLin)
  exact Nat.add_right_cancel (hsplit.trans ((Nat.add_comm _ _).trans dim).symm)

/-- The number of zero ordered Schur eigenvalues is the dimension of the Schur kernel. -/
theorem signedSampleSchurEigenvalue_zero_count_eq_nullity {r p q : ℕ} (n : ℕ)
    (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ) (x y t : ℝ) :
    (Finset.univ.filter (fun j : Fin p ↦ signedSampleSchurEigenvalue n X Y x y t j = 0)).card =
      finrank ℝ (LinearMap.ker (signedSampleSchur n X Y x y t).mulVecLin) := by
  classical
  let H := signedSampleSchur n X Y x y t
  let hH := signedSampleSchur_isHermitian n X Y x y t
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    (β := Fin p)
  let f := (finCongr (Fintype.card_fin p).symm).trans e
  have hr : (Finset.univ.filter (fun j : Fin p ↦ signedSampleSchurEigenvalue n X Y x y t j ≠ 0)).card =
      H.rank := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    change _ = (Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0)).card
    apply Finset.card_equiv f
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ hH.eigenvalues₀ (e.symm (e (j.cast (Fintype.card_fin p).symm))) ≠ 0
    rw [e.symm_apply_apply]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin p ↦ signedSampleSchurEigenvalue n X Y x y t j = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have dim := H.mulVecLin.finrank_range_add_finrank_ker
  change H.rank + finrank ℝ (LinearMap.ker H.mulVecLin) = _ at dim
  rw [← hr, finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
  change _ = finrank ℝ (LinearMap.ker H.mulVecLin)
  exact Nat.add_right_cancel (hsplit.trans ((Nat.add_comm _ _).trans dim).symm)

end RidgeCCA
end
end

-- From RidgeCCA.SignedSchurNullity
section
public section
namespace RidgeCCA

open Matrix SphericalDesign Module

variable {p q r : ℕ}

/-- Projection to the first block identifies the two kernels when the second pivot is invertible. -/
private theorem nullity_fromBlocks (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) (hD : IsUnit D) :
    finrank ℝ (LinearMap.ker (fromBlocks A B C D).mulVecLin) =
      finrank ℝ (LinearMap.ker (A - B * D⁻¹ * C).mulVecLin) := by
  let K := fromBlocks A B C D
  let H := A - B * D⁻¹ * C
  let solve := fun x : Fin p → ℝ ↦ -(D⁻¹ *ᵥ (C *ᵥ x))
  have hdet := D.isUnit_iff_isUnit_det.mp hD
  have hk (z : (Fin p ⊕ Fin q) → ℝ) :
      K *ᵥ z = 0 ↔ H *ᵥ (z ∘ Sum.inl) = 0 ∧ z ∘ Sum.inr = solve (z ∘ Sum.inl) := by
    rw [show K = fromBlocks A B C D from rfl, fromBlocks_mulVec]
    constructor
    · intro hz
      have h₁ : A *ᵥ (z ∘ Sum.inl) + B *ᵥ (z ∘ Sum.inr) = 0 :=
        funext fun i ↦ congrFun hz (.inl i)
      have h₂ : C *ᵥ (z ∘ Sum.inl) + D *ᵥ (z ∘ Sum.inr) = 0 :=
        funext fun j ↦ congrFun hz (.inr j)
      have hsol : z ∘ Sum.inr = solve (z ∘ Sum.inl) := by
        have hd : D *ᵥ (z ∘ Sum.inr) = -(C *ᵥ (z ∘ Sum.inl)) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact h₂
        simpa only [solve, mulVec_neg, mulVec_mulVec, D.nonsing_inv_mul hdet, one_mulVec] using
          congrArg (D⁻¹ *ᵥ ·) hd
      refine ⟨?_, hsol⟩
      rw [hsol] at h₁
      simpa only [H, solve, sub_eq_add_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_neg]
        using h₁
    · rintro ⟨hh, hs⟩
      rw [hs]
      have hu : A *ᵥ (z ∘ Sum.inl) + B *ᵥ solve (z ∘ Sum.inl) = 0 := by
        simpa only [H, solve, sub_eq_add_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_neg]
          using hh
      have hv : C *ᵥ (z ∘ Sum.inl) + D *ᵥ solve (z ∘ Sum.inl) = 0 := by
        simp only [solve, mulVec_neg, mulVec_mulVec, D.mul_nonsing_inv_cancel_left C hdet,
          add_neg_cancel]
      funext i
      cases i with
      | inl i => exact congrFun hu i
      | inr j => exact congrFun hv j
  let proj : LinearMap.ker K.mulVecLin →ₗ[ℝ] LinearMap.ker H.mulVecLin :=
    { toFun := fun z ↦ ⟨z.1 ∘ Sum.inl, ((hk z.1).mp z.2).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply (LinearEquiv.ofBijective proj ?_).finrank_eq
  constructor
  · intro z w heq
    have he : z.1 ∘ Sum.inl = w.1 ∘ Sum.inl := congrArg Subtype.val heq
    have hf := ((hk z.1).mp z.2).2.trans ((congrArg solve he).trans ((hk w.1).mp w.2).2.symm)
    apply Subtype.ext
    exact funext fun i ↦ Sum.rec (fun j ↦ congrFun he j) (fun j ↦ congrFun hf j) i
  · intro x
    let z : (Fin p ⊕ Fin q) → ℝ := Sum.elim x.1 (solve x.1)
    exact ⟨⟨z, (hk z).mpr ⟨x.2, rfl⟩⟩, rfl⟩

/-- At every positive level, including a repeated root, the full shifted pencil and the
sample Schur complement have the same nullity. The Gram divisor may differ from the row count. -/
theorem signedSampleSchur_shift_nullity (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (hn : 0 < n) :
    finrank ℝ (LinearMap.ker (bulkShiftedPencil n (fromCols X Y) x y t).mulVecLin) =
      finrank ℝ (LinearMap.ker (signedSampleSchur n X Y x y t).mulVecLin) := by
  let W := fromCols X Y
  let S := bulkGram n W
  let K := bulkShiftedPencil n W x y t
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  have hD : K.toBlocks₂₂.PosDef := (ridgeSchurOrder S hS x hy ht).1
  have h := nullity_fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ hD.isUnit
  rw [fromBlocks_toBlocks] at h
  have hformula : K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁ =
      signedSampleSchur n X Y x y t := samplePencil_schurComplement_eq_signedSampleSchur n X Y x hy ht hn
  exact h.trans (congrArg (fun A : Matrix (Fin p) (Fin p) ℝ ↦ finrank ℝ (LinearMap.ker A.mulVecLin))
    hformula)

end RidgeCCA
end
end

-- From RidgeCCA.SignedSchurEigenvalue
section
public section
namespace RidgeCCA

open Matrix
open scoped MatrixOrder

variable {r p q : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
    (x y : ℝ)

/-- On the matrix increment event a zero within distance R of e gives an eigenvalue
in [−CR, CR] at e. Both e and the zero may be at the lower endpoint. -/
theorem signedSampleSchurEigenvalue_abs_le_of_zero {a C e t R : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    (he : a ≤ e) (ht : a ≤ t) (hR : |t-e| ≤ R) (j : Fin p)
    (hz : signedSampleSchurEigenvalue n X Y x y t j = 0) :
    |signedSampleSchurEigenvalue n X Y x y e j| ≤ C*R := by
  rcases le_total t e with h | h
  · obtain ⟨lo, hi⟩ := hmat t e ht h
    obtain ⟨lower, upper⟩ := signedSampleSchurEigenvalue_increment n X Y x y lo hi j
    rw [hz, sub_zero] at lower upper
    rw [abs_of_nonneg ((mul_nonneg hx (sub_nonneg.mpr h)).trans lower)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hR
    exact upper.trans (mul_le_mul_of_nonneg_left hR hC)
  · obtain ⟨lo, hi⟩ := hmat e t he h
    obtain ⟨lower, upper⟩ := signedSampleSchurEigenvalue_increment n X Y x y lo hi j
    rw [hz, zero_sub] at lower upper
    rw [abs_of_nonpos (neg_nonneg.mp ((mul_nonneg hx (sub_nonneg.mpr h)).trans lower))]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hR
    exact upper.trans (mul_le_mul_of_nonneg_left hR hC)

end RidgeCCA
end
end

-- From RidgeCCA.SignedSchurRootCount
section
public section
namespace RidgeCCA
open Matrix SphericalDesign
open scoped MatrixOrder

variable {p q r : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
    {x y : ℝ}

/-- At each positive level, the multiplicity in the ordered root list and the algebraic
multiplicity in the determinant polynomial both equal the nullity of the sample Schur matrix. -/
theorem signedSampleSchur_root_multiplicity (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    {t : ℝ} (ht : 0 < t) :
    let S := bulkGram n (fromCols X Y)
    let m := (Finset.univ.filter (fun j ↦ selectedRidgeRoot x y j S = t)).card
    let k := Module.finrank ℝ (LinearMap.ker (signedSampleSchur n X Y x y t).mulVecLin)
    m = k ∧ (pencilDetPolynomial (ridgeCrossMatrix S)
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)).rootMultiplicity t = k := by
  intro S m k
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (fromCols X Y)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hnull : (Finset.univ.filter (fun j ↦ F.root j = t)).card = k :=
    (F.root_count_eq_shift_nullity t).trans (signedSampleSchur_shift_nullity n X Y x hy ht hn)
  exact ⟨by simpa only [m, hr] using hnull, (F.detPolynomial_rootMultiplicity t).trans hnull⟩

/-- In a closed window above a positive cutoff, each pencil root can be counted against
a distinct ordered Schur eigenvalue at the center. Repetitions count on both sides. -/
theorem signedSampleSchur_rootCount_le (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    {e R : ℝ} (hR : 0 ≤ R) (hwindow : a ≤ e-R) :
    let S := bulkGram n (fromCols X Y)
    (Finset.univ.filter (fun k ↦ |selectedRidgeRoot x y k S - e| ≤ R)).card ≤
      (Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ C*R)).card := by
  intro S
  let f := signedSampleSchurEigenvalue n X Y x y
  have inside (t : ℝ) (ht : |t-e| ≤ R) : a ≤ t := by linarith [(abs_le.mp ht).1]
  apply branchZeroCount_le (fun k ↦ selectedRidgeRoot x y k S) (fun j t ↦ f t j) e R C
  · intro t ht
    exact (signedSampleSchur_root_multiplicity n X Y hn hx hy (ha.trans_le (inside t ht))).1.trans
      (signedSampleSchurEigenvalue_zero_count_eq_nullity n X Y x y t).symm
  · intro j u v hu hv hzu hzv
    have strict : StrictMonoOn (fun t ↦ f t j) (Set.Ici a) := by
      intro s hs t _ hst
      obtain ⟨lower, upper⟩ := hmat s t hs hst.le
      have bound := (signedSampleSchurEigenvalue_increment n X Y x y lower upper j).1
      exact sub_pos.mp ((mul_pos hx (sub_pos.mpr hst)).trans_le bound)
    exact strict.injOn (inside u hu) (inside v hv) (hzu.trans hzv.symm)
  · intro j t ht hz
    exact signedSampleSchurEigenvalue_abs_le_of_zero n X Y x y hx.le hC hmat
      (by linarith) (inside t ht) ht j hz

/-- The local Schur count on a radius grid gives the local pencil count of Lemma C.1,
with the same center, grid, rate constant and additive error. -/
theorem hasLocalEdgeCount_of_schurCount (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    {s e η R₀ b K E : ℝ} (G : EdgeRadiusGrid η R₀ b) (hse : |s-e| ≤ η) (hwindow : a ≤ e-R₀)
    (hcount : ∀ j, ((Finset.univ.filter (fun i ↦
      |signedSampleSchurEigenvalue n X Y x y e i| ≤ C*G.radius j)).card : ℝ) ≤
        K*n*(G.radius j * Real.sqrt (G.radius j)) + E) :
    HasLocalEdgeCount n (fun i ↦ selectedRidgeRoot x y i (bulkGram n (fromCols X Y))) s η R₀ b K E := by
  refine ⟨e, G, hse, fun j ↦ ?_⟩
  have hr := G.monotone (Fin.zero_le j)
  rw [G.first_eq] at hr
  have hlast := G.monotone (Fin.le_last j)
  rw [G.last_eq] at hlast
  have hcomp := signedSampleSchur_rootCount_le n X Y hn hx hy ha hC hmat
    (((abs_nonneg _).trans hse).trans hr) (show a ≤ e-G.radius j by linarith)
  exact (Nat.cast_le.mpr hcomp).trans (hcount j)

end RidgeCCA
end
end

