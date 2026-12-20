import ClassicalFPP.SectionFiveQuaternionicRealification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import ClassicalFPP.SplitSymplecticEndCompactSource
import ClassicalFPP.SectionSixUnitaryGroupTopology

/-! The unitary compact group is the actual real compact symplectic group. -/

noncomputable section
open Matrix Topology Langlands.RealCoveringGroups ClassicalFPP.SectionFive ClassicalFPP.SectionSix

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Realification embeds the unitary group in the original real compact
symplectic group. -/
def endUnitaryRealCompactHom :
    Matrix.unitaryGroup I ℂ →* symplecticOrthogonalSubgroup I where
  toFun U :=
    ⟨⟨complexMatrixRealification U.val, (unitary_realification_compact U).1⟩,
      (Matrix.mem_orthogonalGroup_iff' (A := complexMatrixRealification U.val)).mpr
        (unitary_realification_compact U).2⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one complexMatrixRealification
  map_mul' U V := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul complexMatrixRealification U.val V.val

theorem endUnitaryRealCompactHom_bijective :
    Function.Bijective (endUnitaryRealCompactHom (I := I)) := by
  constructor
  · intro U V h
    apply Subtype.ext
    apply complexMatrixRealification_injective
    exact congrArg (fun g : symplecticOrthogonalSubgroup I ↦ g.val.val) h
  · intro g
    let X : Matrix I I ℂ := symplecticOrthogonalComplexMatrix g
    have hU : X ∈ Matrix.unitaryGroup I ℂ := by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      apply complexMatrixRealification_injective (ι := I)
      change complexMatrixRealification (star X * X) = complexMatrixRealification 1
      rw [map_mul, map_one, complexMatrixRealification_star,
        complexMatrixRealification_symplecticOrthogonalComplexMatrix]
      exact (Matrix.mem_orthogonalGroup_iff' (A := (g.val.val :
        Matrix (I ⊕ I) (I ⊕ I) ℝ))).mp g.property
    refine ⟨⟨X, hU⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact complexMatrixRealification_symplecticOrthogonalComplexMatrix g

/-- The original real compact symplectic group is the unitary group in
realified coordinates. -/
def endUnitaryRealCompactEquiv :
    Matrix.unitaryGroup I ℂ ≃* symplecticOrthogonalSubgroup I :=
  MulEquiv.ofBijective endUnitaryRealCompactHom endUnitaryRealCompactHom_bijective

theorem endUnitaryRealCompactEquiv_apply (U : Matrix.unitaryGroup I ℂ) :
    (endUnitaryRealCompactEquiv U).val.val = complexMatrixRealification U.val := rfl

theorem endUnitaryRealCompactEquiv_symm_matrix (g : symplecticOrthogonalSubgroup I) :
    (endUnitaryRealCompactEquiv.symm g).val = complexMatrixOfRealBlocks g.val.val := by
  have h := congrArg (fun k : symplecticOrthogonalSubgroup I ↦
    complexMatrixOfRealBlocks k.val.val)
      (endUnitaryRealCompactEquiv.apply_symm_apply g)
  change complexMatrixOfRealBlocks
    (complexMatrixRealification (endUnitaryRealCompactEquiv.symm g).val) = _ at h
  simpa only [complexMatrixOfRealBlocks_realification] using h

/-- The unitary coordinates and the original real compact symplectic group
have the same matrix topology. -/
def endUnitaryRealCompactHomeomorph :
    Matrix.unitaryGroup I ℂ ≃ₜ* symplecticOrthogonalSubgroup I where
  __ := endUnitaryRealCompactEquiv
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_complexMatrixRealification.comp continuous_subtype_val
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun g : symplecticOrthogonalSubgroup I ↦
      (endUnitaryRealCompactEquiv.symm g).val)
    simp_rw [endUnitaryRealCompactEquiv_symm_matrix]
    exact continuous_complexMatrixOfRealBlocks.comp
      (continuous_subtype_val.comp continuous_subtype_val)

section ActiveLine

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "a₀" => (Sum.inl () : Unit ⊕ J)
local notation "e₀" => (Pi.single (Sum.inl a₀) (1 : ℝ))

/-- The compact intersection fixes the original real isotropic line and
acts on it by its prescribed sign. -/
theorem endCompactIntersection_real_active_line
    (c : endCompactIntersectionProduct J) :
    complexMatrixRealification (endCompactIntersectionInclusion c).val *ᵥ e₀ =
      c.1.val • e₀ := by
  rw [Matrix.mulVec_single_one]
  ext q
  cases q with
  | inl a =>
      cases a with
      | inl u =>
          cases u
          simp [endCompactIntersectionInclusion, complexMatrixRealification,
            Matrix.col_apply, Matrix.fromBlocks]
      | inr j =>
          simp [endCompactIntersectionInclusion, complexMatrixRealification,
            Matrix.col_apply, Matrix.fromBlocks]
  | inr a =>
      cases a with
      | inl u =>
          cases u
          simp [endCompactIntersectionInclusion, complexMatrixRealification,
            Matrix.col_apply, Matrix.fromBlocks]
      | inr j =>
          simp [endCompactIntersectionInclusion, complexMatrixRealification,
            Matrix.col_apply, Matrix.fromBlocks]

end ActiveLine

end ClassicalFPP.SplitSymplecticEnd
