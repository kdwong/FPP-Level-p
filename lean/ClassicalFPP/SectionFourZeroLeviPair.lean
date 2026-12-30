import ClassicalFPP.SectionFourConstantCompactLevi
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourOriginalGradedCompact

/-! Identification of the actual zero-grade Levi pair with the original symplectic pair. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
local notation "L" => originalGradedLeviPair n (0 : Fin n → ℝ)
local notation "φ" => compactConstantLevelOriginalEquiv n 0

/-- The constant-level compact coordinate equivalence is the original
restriction morphism itself. -/
theorem compactConstantLevelOriginalEquiv_restriction (a : ℝ) :
    (compactConstantLevelOriginalEquiv n a).toBialgHom =
      compactLeviComplexRestriction n (fun _ ↦ a) := by
  ext x
  change compactLeviComplexRestriction n (fun _ ↦ a)
      ((compactGeneralLinearHopfEquiv n) ((compactGeneralLinearHopfEquiv n).symm x)) = _
  rw [(compactGeneralLinearHopfEquiv n).apply_symm_apply]

/-- Every original symplectic Lie algebra element belongs to the zero-grade Levi. -/
theorem originalGradedLevi_zero_mem (x : g) : x ∈ originalGradedLevi n (0 : Fin n → ℝ) := by
  apply (originalNativeParameterElement_centralizer n (0 : Fin n → ℝ) x).mp
  have hz : originalRealCartanRotation n (0 : Fin n → ℝ) = 0 := by
    apply Subtype.ext
    simp [originalRealCartanRotation, weightedRotation]
  simp [originalNativeParameterElement, hz]

/-- The zero-grade Levi Lie equivalence is the original inclusion,
with every original Cartan coordinate retained. -/
def originalZeroLeviLieEquiv : originalGradedLevi n (0 : Fin n → ℝ) ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective (originalGradedLevi n (0 : Fin n → ℝ)).incl
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, originalGradedLevi_zero_mem n x⟩, rfl⟩⟩

/-- The compact tangent square for the zero Levi uses the original compact restriction. -/
theorem originalZeroLeviPair_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (0 : Fin n → ℝ))) :
    originalZeroLeviLieEquiv n ((L).inclusion D) =
      (P).inclusion (coordinateTangentMap (φ).toBialgHom D) := by
  rw [compactConstantLevelOriginalEquiv_restriction]
  rfl

/-- The zero Levi coordinate and Lie equivalences preserve the actual rational adjoint action. -/
theorem originalZeroLeviPair_adjoint
    (k : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (0 : Fin n → ℝ)) →ₐ[ℂ] ℂ)
    (x : originalGradedLevi n (0 : Fin n → ℝ)) :
    originalZeroLeviLieEquiv n (atPoint k (L).adjoint x) =
      atPoint (k.comp (φ).toBialgHom.toAlgHom) (P).adjoint (originalZeroLeviLieEquiv n x) := by
  have he := atPoint_natural k (originalGradedLevi n (0 : Fin n → ℝ)).incl.toLinearMap
    (originalGradedLeviPair_adjoint n (0 : Fin n → ℝ)) x
  exact he.symm.trans (by
    rw [show (φ).toBialgHom.toAlgHom = (compactLeviComplexRestriction n (0 : Fin n → ℝ)).toAlgHom from
      congrArg BialgHom.toAlgHom (compactConstantLevelOriginalEquiv_restriction n 0)]
    exact pairCoordinate_corestrict_atPoint (compactLeviComplexRestriction n (0 : Fin n → ℝ))
      (P).adjoint k x.val)

/-- The inverse tangent square needed to view an actual residual
zero-Levi module as a module for the original symplectic pair. -/
theorem originalZeroLeviPair_inverse_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) :
    (originalZeroLeviLieEquiv n).symm ((P).inclusion D) =
      (L).inclusion (coordinateTangentMap (φ).symm.toBialgHom D) := by
  apply (originalZeroLeviLieEquiv n).injective
  change originalZeroLeviLieEquiv n ((originalZeroLeviLieEquiv n).symm ((P).inclusion D)) =
    originalZeroLeviLieEquiv n ((L).inclusion (coordinateTangentMap (φ).symm.toBialgHom D))
  rw [(originalZeroLeviLieEquiv n).apply_symm_apply, originalZeroLeviPair_inclusion]
  have hf : (φ).symm.toBialgHom.comp (φ).toBialgHom = BialgHom.id ℂ _ := by
    ext x
    exact (φ).symm_apply_apply x
  have ht := congrArg (fun f ↦ f D) (coordinateTangentMap_comp (φ).toBialgHom (φ).symm.toBialgHom)
  rw [hf, coordinateTangentMap_id] at ht
  exact congrArg (P).inclusion ht

/-- The inverse square also preserves the complete rational compact action. -/
theorem originalZeroLeviPair_inverse_adjoint
    (k : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ) (x : g) :
    (originalZeroLeviLieEquiv n).symm (atPoint k (P).adjoint x) =
      atPoint (k.comp (φ).symm.toBialgHom.toAlgHom) (L).adjoint ((originalZeroLeviLieEquiv n).symm x) := by
  apply (originalZeroLeviLieEquiv n).injective
  change originalZeroLeviLieEquiv n ((originalZeroLeviLieEquiv n).symm (atPoint k (P).adjoint x)) =
    originalZeroLeviLieEquiv n
      (atPoint (k.comp (φ).symm.toBialgHom.toAlgHom) (L).adjoint ((originalZeroLeviLieEquiv n).symm x))
  rw [(originalZeroLeviLieEquiv n).apply_symm_apply, originalZeroLeviPair_adjoint,
    (originalZeroLeviLieEquiv n).apply_symm_apply]
  have hk : (k.comp (φ).symm.toBialgHom.toAlgHom).comp (φ).toBialgHom.toAlgHom = k := by
    apply AlgHom.ext
    intro a
    exact congrArg k ((φ).symm_apply_apply a)
  rw [hk]

/-- The given residual module, with its same vector space, is transported
to the actual original symplectic pair by the proved zero-Levi equivalence. -/
@[instance_reducible] def originalZeroLeviModule (Y : Representations.{0} (L)) : Representations.{0} (P) :=
  pairCoordinateTransport (L) (P) (φ).symm.toBialgHom (originalZeroLeviLieEquiv n).symm.toLieHom
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y

/-- Irreducibility of the same residual module is retained. -/
theorem originalZeroLeviModule_irreducible (Y : Representations.{0} (L)) (hY : Y.IsIrreducible) :
    (originalZeroLeviModule n Y).IsIrreducible :=
  pairCoordinateTransport_irreducible (L) (P) (φ).symm.toBialgHom
    (originalZeroLeviLieEquiv n).symm.toLieHom
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y hY (φ).symm.injective
    (originalZeroLeviLieEquiv n).symm.surjective

end ClassicalFPP.SectionFour
