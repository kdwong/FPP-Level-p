import ClassicalFPP.MatrixSupportedLie
import ClassicalFPP.SectionFourLemma47ResidualScalar

/-! Weights of irreducible constituents of a block matrix restriction. -/

noncomputable section
open Matrix LieAlgebra LieModule

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem lemma47_matrixDiagonal_nilpotent (r : ℕ) : LieRing.IsNilpotent (matrixDiagonalLie r) := by
  letI : IsLieAbelian (matrixDiagonalLie r) :=
    ⟨fun X Y ↦ Subtype.ext (matrix_lie_eq_zero_of_isDiag X.property Y.property)⟩
  infer_instance

attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {n : ℕ} {J V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "H" => matrixDiagonalLie (n + 1)
local notation "χ" β => (matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H → ℂ)
local notation "W" β => (weightSpace V (χ β)).toSubmodule
variable [LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]

variable (block : Fin (n + 1) → J) (ord : Fin (n + 1) → ℕ)
local notation "L" => matrixBlockLie block

private theorem matrixRowWeight_int_injective :
    Function.Injective (fun β : I → ℤ ↦ χ β) := by
  intro β γ h
  funext i
  let D := matrixDiagonalParameter (n + 1) (Pi.single i (1 : ℂ))
  have hD (β : I → ℤ) : (χ β) D = (β i : ℂ) := by
    change (∑ j, (β j : ℂ) * (Matrix.diagonal (Pi.single i (1 : ℂ))) j j) = _
    simp [Pi.single_apply, mul_ite]
  have h' := congrFun h D
  change (χ β) D = (χ γ) D at h'
  rw [hD, hD] at h'
  exact_mod_cast h'

private theorem matrixDiagonalUnits_action (β : I → ℤ) (u : V) (hu : u ∈ W β) (i : I) :
    ⁅Matrix.single i i (1 : ℂ), u⁆ = (β i : ℂ) • u := by
  let D := matrixDiagonalParameter (n + 1) (Pi.single i (1 : ℂ))
  have hD : D.val = Matrix.single i i (1 : ℂ) := by
    change Matrix.diagonal (Pi.single i (1 : ℂ)) = _
    ext j k
    by_cases h : j = k
    · subst k
      simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    · have hn : i = j → i ≠ k := fun hj hk ↦ h (hj.symm.trans hk)
      simpa [Matrix.diagonal_apply_ne _ h, Matrix.single_apply] using hn
  have hχ : (χ β) D = (β i : ℂ) := by
    change (∑ j, (β j : ℂ) * (Matrix.diagonal (Pi.single i (1 : ℂ))) j j) = _
    simp [Pi.single_apply, mul_ite]
  have h := (mem_weightSpace (χ β) u).mp hu D
  change ⁅D.val, u⁆ = (χ β) D • u at h
  rwa [hD, hχ] at h

private theorem matrix_action_mem_of_units (S : Submodule ℂ V) (X : M) (u : V)
    (h : ∀ i j, X i j ≠ 0 → ⁅Matrix.single i j (1 : ℂ), u⁆ ∈ S) : ⁅X, u⁆ ∈ S := by
  nth_rw 1 [Matrix.matrix_eq_sum_single X]
  simp only [sum_lie]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases h0 : X i j = 0
  · simpa [h0] using S.zero_mem
  · rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by simp, smul_lie]
    exact S.smul_mem _ (h i j h0)

private local instance : LieRingModule L V := LieRingModule.compLieHom V (matrixBlockLie block).incl
private local instance : LieModule ℂ L V := LieModule.compLieHom V (matrixBlockLie block).incl

/-- A block-invariant subspace containing a nonzero integral weight vector
contains an integral highest-weight vector for the indicated block order. -/
theorem matrixBlock_exists_highest_integral_weight [Module.Finite ℂ V]
    (U : LieSubmodule ℂ L V) (η : I → ℤ) (y : V) (hy : y ∈ U) (hy0 : y ≠ 0)
    (hyD : y ∈ W η) :
    ∃ (β : I → ℤ) (v : V), v ∈ U ∧ v ≠ 0 ∧ v ∈ (W β) ∧
      ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
  classical
  let S : Set (I → ℤ) := {β | ∃ v ∈ U, v ≠ 0 ∧ v ∈ W β}
  have hind : iSupIndep (fun β : I → ℤ ↦ W β) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      (((iSupIndep_genWeightSpace ℂ H V).comp (matrixRowWeight_int_injective (n := n))).mono
        (fun β ↦ weightSpace_le_genWeightSpace V (χ β)))
  have hfinite : S.Finite := (WellFoundedGT.finite_ne_bot_of_iSupIndep hind).subset (by
    rintro β ⟨v, _, hv0, hv⟩
    exact (W β).ne_bot_iff.mpr ⟨v, hv, hv0⟩)
  let height (β : I → ℤ) : ℤ := ∑ i, (ord i : ℤ) * β i
  obtain ⟨β, ⟨v, hv, hv0, hvD⟩, hmin⟩ :=
    Set.exists_min_image S height hfinite ⟨η, y, hy, hy0, hyD⟩
  refine ⟨β, v, hv, hv0, hvD, ?_⟩
  intro i j hij hlt
  let E := Matrix.single i j (1 : ℂ)
  let γ : I → ℤ := fun l ↦ β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))
  by_contra hn
  have hE : E ∈ L :=
    matrixSupportedLie_single (fun i j ↦ block i = block j) (by
      intro _ _ _ h h'
      exact h.trans h') i j hij 1
  have hz : ⁅E, v⁆ ∈ U := U.lie_mem (x := ⟨E, hE⟩) hv
  have hzD : ⁅E, v⁆ ∈ W γ :=
    (mem_weightSpace (χ γ) _).mpr
      (lemma47_matrixUnit_weightShift β v ((mem_weightSpace (χ β) v).mp hvD) i j)
  have hγ : height γ = height β + ((ord i : ℤ) - (ord j : ℤ)) := by
    simp [height, γ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite]
  have hlt' : (ord i : ℤ) < (ord j : ℤ) := by exact_mod_cast hlt
  have hb := hmin γ ⟨⁅E, v⁆, hz, hn, hzD⟩
  omega

private theorem blockUpper_preserves_highest_line (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (μ : I → ℤ) (u : V) (hu : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (X : L) (hX : X ∈ matrixBlockUpper block ord) (v : V) (hv : v ∈ Submodule.span ℂ {u}) :
    ⁅X, v⁆ ∈ Submodule.span ℂ {u} := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [lie_smul]
  apply Submodule.smul_mem
  apply matrix_action_mem_of_units _ X.val u
  intro i j hne
  have hallowed : block i = block j ∧ ord i ≤ ord j := by
    by_contra hn
    exact hne (hX i j hn)
  rcases hallowed.2.lt_or_eq with hlt | he
  · rw [hupper i j hallowed.1 hlt]
    exact Submodule.zero_mem _
  · obtain rfl := hord i j hallowed.1 he
    rw [matrixDiagonalUnits_action μ u hu i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))

/-- Every weight of an irreducible block constituent belongs to any
set of integral weights containing its highest weight and closed
under the strictly lower roots of the blocks. -/
theorem matrixBlock_weight_mem_of_closed (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U) (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0)
    (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (S : Set (I → ℤ)) (hS : μ ∈ S)
    (hshift : ∀ β ∈ S, ∀ i j, block i = block j → ord j < ord i →
      (fun l ↦ β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))) ∈ S)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β) : β ∈ S := by
  let T := ⨆ ξ ∈ S, W ξ
  let B := matrixBlockUpper block ord
  let N := matrixBlockLower block ord
  let U₀ := Submodule.span ℂ {u}
  let Y := LieSubmodule.lieSpan ℂ L (U₀ : Set V)
  have hY : Y = U := by
    have hne : Y ≠ ⊥ := by
      intro he
      have hv : u ∈ Y := LieSubmodule.subset_lieSpan (Submodule.subset_span (Set.mem_singleton u))
      exact hu0 ((show u ∈ (⊥ : LieSubmodule ℂ L V) from he ▸ hv))
    apply (hU.le_iff_eq hne).mp
    exact LieSubmodule.lieSpan_le.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
  have hT (X : N) (x : V) (hx : x ∈ T) : ⁅X, x⁆ ∈ T := by
    let A : M →ₗ[ℂ] V →ₗ[ℂ] V := (LieModule.toEnd ℂ M V).toLinearMap
    have hc : T ≤ T.comap (A X.val.val) := by
      refine iSup_le fun η ↦ iSup_le fun hη y hy ↦ ?_
      apply matrix_action_mem_of_units T X.val.val y
      intro i j hij
      have hlow : block i = block j ∧ ord j < ord i := by
        by_contra hn
        exact hij (X.property i j hn)
      let ξ : I → ℤ := fun l ↦ η l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))
      have hm : ⁅Matrix.single i j (1 : ℂ), y⁆ ∈ W ξ :=
        (mem_weightSpace (χ ξ) _).mpr (lemma47_matrixUnit_weightShift η y
          (fun h ↦ (mem_weightSpace (χ η) y).mp hy h) i j)
      exact Submodule.mem_iSup_of_mem ξ (Submodule.mem_iSup_of_mem
        (hshift η hη i j hlow.1 hlow.2) hm)
    exact hc hx
  let T₁ : LieSubmodule ℂ N V :=
    { toSubmodule := T
      lie_mem := fun {X} {y} hy ↦ hT X y hy }
  have hU₀ : U₀ ≤ T :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hS hμ)))
  have hspan : Y.toSubmodule ≤ T :=
    (SectionSix.lieSpan_le_complementary_span N B (matrixBlockLower_sup_upper block ord) U₀
      (blockUpper_preserves_highest_line block ord hord μ u hμ hupper)).trans
      (show LieSubmodule.lieSpan ℂ N (U₀ : Set V) ≤ T₁ from LieSubmodule.lieSpan_le.mpr hU₀)
  have hzT : z ∈ T := hspan (hY.symm ▸ hz)
  by_contra hn
  have hind := LieSubmodule.iSupIndep_toSubmodule.mpr
    (((iSupIndep_genWeightSpace ℂ H V).comp (matrixRowWeight_int_injective (n := n))).mono
      (fun η ↦ weightSpace_le_genWeightSpace V (χ η)))
  have hd : Disjoint (W β) T := hind.disjoint_biSup hn
  exact hz0 ((Submodule.disjoint_def.mp hd) z hzβ hzT)

end ClassicalFPP.SectionFour
