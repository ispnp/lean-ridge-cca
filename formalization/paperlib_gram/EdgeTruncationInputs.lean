module

public import GaussianModeWeightInputs
public import PencilCountInputs
public import Mathlib.Tactic

set_option maxHeartbeats 1800000

-- From RidgeCCA.EdgeTruncationSum
section
public section
namespace RidgeCCA
open scoped BigOperators

/-- Suppose the number of modes within radius `R` is bounded by
`A n R √R + E` for `h ≤ R ≤ τ`. A weight bounded by both `1/h` and the inverse
positive gap has normalized sum at most `8 A √τ + 3 E/(n h)` on this interval
and all smaller gaps. Modes of gap zero are included. -/
theorem edgeTruncationSum_le {ι : Type*} (s : Finset ι) (d f : ι → ℝ)
    {n : ℕ} (hn : 0 < n) {A E h τ : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hh : 0 < h) (hhτ : h ≤ τ) (hcap : ∀ i ∈ s, f i ≤ 1/h)
    (hinv : ∀ i ∈ s, 0 < d i → f i ≤ 1/d i)
    (hcount : ∀ R, h ≤ R → R ≤ τ →
      ((s.filter (fun i ↦ d i ≤ R)).card : ℝ) ≤ A*n*(R*Real.sqrt R)+E) :
    (∑ i ∈ s.filter (fun i ↦ d i ≤ τ), f i)/n ≤ 8*A*Real.sqrt τ + 3*E/(n*h) := by
  classical
  let S (r : ℝ) := s.filter (fun i ↦ d i ≤ r)
  let L (r : ℝ) := ∑ i ∈ S r, f i
  let a := A*(n : ℝ)
  have ha : 0 ≤ a := mul_nonneg hA (Nat.cast_nonneg _)
  have base (r : ℝ) (hr : h ≤ r) (hrτ : r ≤ τ) (hr₄ : r ≤ 4*h) :
      L r + 2*E/r ≤ 8*a*Real.sqrt r + 3*E/h := by
    have hsum : L r ≤ (a*(r*Real.sqrt r)+E)/h := calc
      L r ≤ ∑ _i ∈ S r, (1/h) :=
        Finset.sum_le_sum fun i hi ↦ hcap i (Finset.mem_filter.mp hi).1
      _ = ((S r).card : ℝ)/h := by rw [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (hcount r hr hrτ) hh.le
    have hmain : a*(r*Real.sqrt r)/h ≤ 4*a*Real.sqrt r := by
      apply (div_le_iff₀ hh).mpr
      linarith only [mul_le_mul_of_nonneg_right hr₄ (mul_nonneg ha (Real.sqrt_nonneg r))]
    have herr := div_le_div_of_nonneg_left hE hh hr
    rw [add_div] at hsum
    simp only [div_eq_mul_inv] at hsum hmain herr ⊢
    linarith only [hsum,hmain,herr,mul_nonneg ha (Real.sqrt_nonneg r)]
  -- On the shell r/4 < d ≤ r each weight is at most 4/r.
  have shell (r : ℝ) (hr : h ≤ r) (hrτ : r ≤ τ) :
      L r ≤ L (r/4) + 4*a*Real.sqrt r + 4*E/r := by
    have hr₀ := hh.trans_le hr
    have inner : (S r).filter (fun i ↦ d i ≤ r/4) = S (r/4) := by
      ext i
      simp only [S,Finset.mem_filter]
      exact ⟨fun m ↦ ⟨m.1.1,m.2⟩, fun m ↦ ⟨⟨m.1,m.2.trans (by linarith)⟩,m.2⟩⟩
    calc
      L r ≤ ∑ i ∈ S r, ((if d i ≤ r/4 then f i else 0) + 4/r) := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs with hlow
        · exact le_add_of_nonneg_right (by positivity)
        · rw [zero_add]
          have hdi : r/4 < d i := lt_of_not_ge hlow
          have hpos : 0 < d i := (div_pos hr₀ (by norm_num : (0:ℝ)<4)).trans hdi
          apply (hinv i (Finset.mem_filter.mp hi).1 hpos).trans
          apply (div_le_div_iff₀ hpos hr₀).mpr
          linarith only [hdi]
      _ = L (r/4) + ((S r).card : ℝ)*(4/r) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,inner,Finset.sum_const,nsmul_eq_mul]
      _ ≤ L (r/4) + (a*(r*Real.sqrt r)+E)*(4/r) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcount r hr hrτ) (by positivity))
      _ = _ := by field_simp [hr₀.ne']; ring
  -- The additional term 2E/r accounts for the count errors across successive shells.
  have bound (N : ℕ) : ∀ r : ℝ, h ≤ r → r ≤ τ → r ≤ 4^N*h →
      L r + 2*E/r ≤ 8*a*Real.sqrt r + 3*E/h := by
    induction N with
    | zero =>
      intro r hr hrτ hR
      simp only [pow_zero,one_mul] at hR
      exact base r hr hrτ (by linarith)
    | succ N ih =>
      intro r hr hrτ hR
      by_cases small : r ≤ 4*h
      · exact base r hr hrτ small
      · have hr₀ := hh.trans_le hr
        have h₁ : h ≤ r/4 := by linarith
        have h₂ : r/4 ≤ r := by linarith
        have h₃ : r/4 ≤ 4^N*h := by rw [pow_succ] at hR; linarith only [hR]
        have hrec := ih (r/4) h₁ (h₂.trans hrτ) h₃
        rw [Real.sqrt_div hr₀.le,show Real.sqrt 4 = 2 by norm_num,
          show 2*E/(r/4) = 8*E/r by ring] at hrec
        have houter := shell r hr hrτ
        have herr := div_nonneg hE hr₀.le
        simp only [div_eq_mul_inv] at hrec houter herr ⊢
        norm_num at hrec houter
        linarith only [hrec,houter,herr]
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (τ/h) (by norm_num : (1:ℝ)<4)
  have hτ₀ := hh.trans_le hhτ
  have htotal := bound N τ hhτ le_rfl ((div_lt_iff₀ hh).mp hN).le
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ hn₀).mpr
  calc
    L τ ≤ 8*a*Real.sqrt τ + 3*E/h :=
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hE) hτ₀.le)).trans htotal
    _ = _ := by dsimp only [a]; field_simp [hn₀.ne',hh.ne']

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
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The part of the normalized smoothed trace from roots within τ of s, with the
positive sign used in equation (sm-tail). Here s is an upper bound on all roots. -/
@[expose] noncomputable def smoothedEdgeTail (n : ℕ) (d : ι → ℝ) (V : ι → Two)
    (s τ η t : ℝ) : Two :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ s-d i ≤ τ),
    smoothedInverseWeight η (t-d i) • V i

/-- The operator norms attained as the evaluation level ranges over [s,∞). -/
@[expose] noncomputable def smoothedEdgeTailNorms (n : ℕ) (d : ι → ℝ) (V : ι → Two)
    (s τ η : ℝ) : Set ℝ :=
  (fun t ↦ ‖smoothedEdgeTail n d V s τ η t‖) '' Ici s

/-- Finite-sample form of Lemma C.1. Only the count on the supplied grid is required.
The constants are independent of n, the evaluation level t and the cutoff τ. -/
theorem smoothedEdgeTail_norm_le_of_localCount {n : ℕ} (hn : 0 < n)
    (d : ι → ℝ) (V : ι → Two) {s η τ R₀ b C E : ℝ} (hη : 0 < η)
    (hητ : η ≤ τ) (hτ : τ < R₀/8) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hs : ∀ i, d i ≤ s) (hV : ∀ i, (V i).PosSemidef ∧ (V i).trace ≤ 1)
    (hc : HasLocalEdgeCount n d s η R₀ b C E) {t : ℝ} (ht : s ≤ t) :
    ‖smoothedEdgeTail n d V s τ η t‖ ≤
      8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ + 3*E/(n*η) := by
  obtain ⟨e,G,hse,hcount⟩ := hc
  let Δ := fun i ↦ s-d i
  let f := fun i ↦ smoothedInverseWeight η (t-d i)
  let T := Finset.univ.filter (fun i ↦ Δ i ≤ τ)
  have hf (i : ι) := exterior_smoothed_weight_bounds hη (hs i) ht
  have hb : 0 ≤ b := zero_le_one.trans G.one_le
  have hscalar := edgeTruncationSum_le Finset.univ Δ f hn
    (A := C*((2*b)*Real.sqrt (2*b))) (by positivity) hE hη hητ
    (fun i _ ↦ (hf i).2.trans (one_div_le_one_div_of_le hη (by linarith)))
    (fun i _ hi ↦ exterior_smoothed_weight_le_inv_gap (η := η) (sub_pos.mp hi) ht)
    (fun R hlo hhi ↦ G.gap_count_le n d hη hC hs hse hcount hlo (by linarith))
  have hnorm := norm_weighted_modes_le T V f (fun i _ ↦ (hV i).1)
    (fun i _ ↦ (hV i).2) (fun i _ ↦ (hf i).1)
  calc
    ‖smoothedEdgeTail n d V s τ η t‖ = ‖∑ i ∈ T, f i • V i‖ / n := by
      rw [smoothedEdgeTail, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_eq_inv_mul]
    _ ≤ (∑ i ∈ T, f i)/n := div_le_div_of_nonneg_right hnorm (Nat.cast_nonneg n)
    _ ≤ _ := hscalar

/-- The supremum in equation (sm-tail) for an arbitrary ordered ridge eigenbasis.
The set of norms is bounded above, including when the leading eigenspace is tied. -/
theorem OrderedPencilBasis.smoothedEdgeTail_sup_le {p q n : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (dim : 0 < Fintype.card (Fin p ⊕ Fin q)) (hn : 0 < n)
    {η τ R₀ b C E : ℝ} (hη : 0 < η) (hητ : η ≤ τ) (hτ : τ < R₀/8)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hc : HasLocalEdgeCount n F.root (F.root ⟨0,dim⟩) η R₀ b C E) :
    let s := F.root ⟨0,dim⟩
    let values := smoothedEdgeTailNorms n F.root (fun i ↦ edgeModeWeight S (F.basis i)) s τ η
    BddAbove values ∧
      sSup values ≤ 8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ + 3*E/(n*η) := by
  intro s values
  have hu : 8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ + 3*E/(n*η) ∈ upperBounds values := by
    rintro _ ⟨t,ht,rfl⟩
    exact smoothedEdgeTail_norm_le_of_localCount hn F.root _ hη hητ hτ hC hE
      (fun i ↦ F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ i from Nat.zero_le _))
      (ordered_edgeModeWeight_bounds hS hx hy F) hc ht
  have hne : values.Nonempty := ⟨_, s, le_rfl, rfl⟩
  exact ⟨⟨_,hu⟩, csSup_le hne hu⟩

end RidgeCCA
end
end

-- From RidgeCCA.LocalEdgeCountBasis
section
public section
namespace RidgeCCA

open Matrix

/-- The local count and the distance from its center to the leading root depend only on
the ordered roots, including multiplicities, for every choice of ordered ridge eigenbasis. -/
theorem OrderedPencilBasis.hasLocalEdgeCount_iff_selected {p q : ℕ}
    {S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} {x y : ℝ}
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y) (dim : 0 < Fintype.card (Fin p ⊕ Fin q))
    (n : ℕ) (η R₀ b C E : ℝ) :
    HasLocalEdgeCount n F.root (F.root ⟨0, dim⟩) η R₀ b C E ↔
      HasLocalEdgeCount n (fun j ↦ selectedRidgeRoot x y j S)
        (selectedRidgeRoot x y ⟨0, dim⟩ S) η R₀ b C E := by
  obtain ⟨D, hD, _⟩ := selectedRidgeBasis_spec S hS hx hy
  rw [(F.root_eq D).trans (funext hD)]

end RidgeCCA
end
end

-- From RidgeCCA.SelectedEdgeTruncation
section
public section
namespace RidgeCCA
open Matrix SphericalDesign
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The smoothed edge contribution is bounded for every ordered ridge eigenbasis and
every evaluation level at or above the leading root. -/
@[expose] def HasUniformEdgeTruncation (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (τ η bnd : ℝ) : Prop :=
  ∀ (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (t : ℝ), F.root ⟨0,dim⟩ ≤ t →
      ‖smoothedEdgeTail n F.root (fun j ↦ edgeModeWeight S (F.basis j))
        (F.root ⟨0,dim⟩) τ η t‖ ≤ bnd

/-- A bound uniform in the basis and evaluation level also holds at any larger bound. -/
theorem HasUniformEdgeTruncation.mono {n : ℕ} {S : Matrix I I ℝ} {x y : ℝ}
    {dim : 0 < Fintype.card I} {τ η bnd bnd' : ℝ}
    (h : HasUniformEdgeTruncation n S x y dim τ η bnd) (hb : bnd ≤ bnd') :
    HasUniformEdgeTruncation n S x y dim τ η bnd' :=
  fun F t ht ↦ (h F t ht).trans hb

/-- The ratio-two local count for the selected roots gives the Lemma C.1 bound for
all ordered ridge eigenbases at once, including when the largest root is repeated. -/
theorem uniformEdgeTruncation_of_selectedLocalEdgeCount (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (hn : 0 < n) (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    {η τ R₀ K ε : ℝ} (hη : 0 < η) (hητ : η ≤ τ) (hτR : τ < R₀/8) (hK : 0 ≤ K)
    (hc : HasLocalEdgeCount n (fun k ↦ selectedRidgeRoot x y k S)
      (selectedRidgeRoot x y ⟨0,dim⟩ S) η R₀ 2 K ((n:ℝ)^ε)) :
    HasUniformEdgeTruncation n S x y dim τ η (64*K*Real.sqrt τ+3*((n:ℝ)^(ε-1)/η)) := by
  intro F t ht
  have hcount := (F.hasLocalEdgeCount_iff_selected hS hx hy dim n η R₀ 2 K ((n:ℝ)^ε)).mpr hc
  have hbound := smoothedEdgeTail_norm_le_of_localCount hn F.root
    (fun j ↦ edgeModeWeight S (F.basis j)) hη hητ hτR hK (Real.rpow_nonneg (Nat.cast_nonneg n) ε)
    (fun j ↦ F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ j from Nat.zero_le _))
    (ordered_edgeModeWeight_bounds hS hx.le hy.le F) hcount ht
  apply hbound.trans_eq
  rw [Real.rpow_sub_one (by exact_mod_cast hn.ne') ε]
  norm_num
  ring

end RidgeCCA
end
end

