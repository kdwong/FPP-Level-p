import ClassicalFPP.SectionEightCoroot

/-! The two exterior-square representations in the isotropic matrix coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

theorem noncompact (x : 𝔤) :
    x ∈ P.p ↔ ∀ i j, side i = side j → (C.phi x).val i j = 0 := by
  rw [cartan_noncompact_iff_complexTheta_neg,← matrixTheta_eq_neg_iff,← C.theta]
  constructor
  · intro h
    rw [h,map_neg]
    rfl
  intro h
  apply C.phi.injective
  rw [map_neg]
  exact Subtype.ext h

theorem matrix_unit (i j : J) (hs : side i ≠ side j) (hne : i ≠ opposite j) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h, ⁅((T : P.k) : 𝔤),u⁆ =
      (C.weights i T - C.weights j T) • u := by
  let Y := orthogonalPairingRootVector (opp) opposite_twice i j
  let u := C.phi.symm Y
  have hu : C.phi u = Y := C.phi.apply_symm_apply _
  have hc (k : J) : side (opposite k) = !(side k) := by cases k <;> rfl
  refine ⟨u,?_,?_,?_⟩
  · rw [C.noncompact,hu]
    intro k l hkl
    change (Matrix.single i j (1 : ℂ) : Matrix J J ℂ) k l -
      (Matrix.single (opposite j) (opposite i) 1 : Matrix J J ℂ) k l = 0
    have h₁ : ¬ (i = k ∧ j = l) := by
      rintro ⟨rfl,rfl⟩
      exact hs hkl
    have h₂ : ¬ (opposite j = k ∧ opposite i = l) := by
      rintro ⟨rfl,rfl⟩
      rw [hc,hc] at hkl
      apply hs
      simpa using (congrArg Bool.not hkl.symm)
    simp [h₁,h₂]
  · intro h
    exact orthogonalPairingRootVector_ne_zero (opp) opposite_twice i j hne
      (hu.symm.trans (by rw [h,map_zero]))
  intro T
  have ht : C.phi ((T : P.k) : 𝔤) = orthogonalPairingDiagonal (opp) opposite_twice
      (diagonalEntries (C.coords T)) (entries_opposite _) := Subtype.ext (C.diag T)
  apply C.phi.injective
  change C.phi ⁅((T : P.k) : 𝔤),u⁆ = C.phi ((_ - _ : ℂ) • u)
  rw [LieEquiv.map_lie,ht,hu,map_smul,hu,weights_apply,weights_apply]
  exact lie_orthogonalPairingDiagonal_rootVector _ _ _ _ _ _

theorem exterior_weight {i j : Fin n} (hne : i ≠ j) {ε : ℂ} (hs : ε = 1 ∨ ε = -1) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h, ⁅((T : P.k) : 𝔤),u⁆ =
      (ε * (C.basis i T + C.basis j T)) • u := by
  rcases hs with rfl|rfl
  · obtain ⟨u,hp,hu,h⟩ := C.matrix_unit (.inl i) (.inr j) (by change true ≠ false; decide)
      (fun e ↦ hne (Sum.inl.inj e))
    refine ⟨u,hp,hu,fun T ↦ ?_⟩
    simpa [weights,sub_neg_eq_add] using h T
  obtain ⟨u,hp,hu,h⟩ := C.matrix_unit (.inr i) (.inl j) (by change false ≠ true; decide)
    (fun e ↦ hne (Sum.inr.inj e))
  refine ⟨u,hp,hu,fun T ↦ ?_⟩
  rw [h]
  change (-C.basis i T - C.basis j T) • u = _
  rw [neg_one_mul]
  congr 1
  abel

theorem spectrum (T : D.h) (t : ℂ) (x : 𝔤) (hp : x ∈ P.p) (hx : x ≠ 0)
    (ht : ⁅((T : P.k) : 𝔤),x⁆ = t • x) :
    ∃ i j : Fin n, i ≠ j ∧
      (t = C.basis i T + C.basis j T ∨ t = -(C.basis i T + C.basis j T)) := by
  obtain ⟨i,j,hij⟩ : ∃ i j, (C.phi x).val i j ≠ 0 := by
    by_contra! h
    apply hx
    apply C.phi.injective
    rw [map_zero]
    exact Subtype.ext (Matrix.ext h)
  have hs : side i ≠ side j := fun e ↦ hij ((C.noncompact x).mp hp i j e)
  have hn : i ≠ opposite j := by
    rintro rfl
    have h := (mem_orthogonalPairingLieAlgebra_iff (opp) opposite_twice (C.phi x).val).mp
      (C.phi x).property (opposite j) j
    rw [opposite_twice j] at h
    have hz : (2 : ℂ) * (C.phi x).val (opposite j) j = 0 := by
      simpa only [two_mul] using eq_neg_iff_add_eq_zero.mp h
    exact hij ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have he : t = diagonalEntries (C.coords T) i - diagonalEntries (C.coords T) j := by
    have hm := congrArg C.phi ht
    rw [LieEquiv.map_lie,map_smul] at hm
    have hh := congrArg (fun M : L ↦ M.val i j) hm
    change ⁅(C.phi ((T : P.k) : 𝔤)).val, (C.phi x).val⁆ i j = t * (C.phi x).val i j at hh
    rw [C.diag,Ring.lie_def,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    apply mul_right_cancel₀ hij
    rw [← hh,sub_mul,mul_comm ((C.phi x).val i j)]
  rcases i with i | i <;> rcases j with j | j
  · exact (hs rfl).elim
  · refine ⟨i,j,fun h ↦ hn (congrArg Sum.inl h),.inl ?_⟩
    simp [he,diagonalEntries,basis_apply,sub_neg_eq_add]
  · refine ⟨i,j,fun h ↦ hn (congrArg Sum.inr h),.inr ?_⟩
    simp [he,diagonalEntries,basis_apply]
    abel
  exact (hs rfl).elim

end StarCoordinates
end ClassicalFPP.SectionEight
