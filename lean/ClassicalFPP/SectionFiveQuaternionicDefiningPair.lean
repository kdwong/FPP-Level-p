import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.PairCategory

/-! The original defining pair representation, using the established adjoint inclusion. -/

noncomputable section
open Matrix LieAlgebra CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)
local notation "V" => Idx → ℂ
local notation "N" => Matrix Idx Idx ℂ
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "E" => quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square (Fin p) (Fin q))
local notation "D" => quaternionicCompactProductDefining p q
local notation "hB" => quaternionicCompactProductAlgebraicPointsSeparate p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin p) (Fin q))
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The original complex defining action of the quaternionic real Lie algebra. -/
def originalQuaternionicDefiningAction : G →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] N).symm.toLieEquiv.toLieHom.comp
    ((LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ).incl.comp (E).toLieHom)

private theorem definingActionHom_linear :
    letI := (P).adjoint
    letI := homComodule D D hB
    (quaternionicCompactOriginalAdjointInclusion p q).toLinearMap =
      (originalQuaternionicDefiningAction p q).toLinearMap :=
  quaternionicCompactOriginalAdjointInclusion_linear p q

private theorem definingAction_differential (Z : AlgebraicGroupLieAlgebra ℂ B) :
    letI := D
    originalQuaternionicDefiningAction p q ((P).inclusion Z) =
      coactComponent (tangentFunctional B Z) := by
  letI := D
  apply (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] N).injective
  change LinearMap.toMatrixAlgEquiv'
    (LinearMap.toMatrixAlgEquiv'.symm (((E) ((P).inclusion Z)).val)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (quaternionicCompactProductDefining_differential p q Z).symm.trans
    (SectionFour.rationalDefiningDifferentialMatrix_eq D Z)

/-- The defining representation with its original Lie action and rational compact action. -/
def originalQuaternionicDefiningGKModule : Representations (P).pairCoordinates :=
  Representations.ofCoefficients (ModuleCat.of ℂ V) (originalQuaternionicDefiningAction p q) (D) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · exact definingAction_differential p q
    · letI := D
      letI := (P).adjoint
      letI := homComodule D D hB
      letI := tensor ℂ B G V
      letI := tensor ℂ B (Module.End ℂ V) V
      let F := (SectionFour.rationalEndomorphismEvaluation D hB).comp
        (Hom.tensorMap (quaternionicCompactOriginalAdjointInclusion p q) (Hom.id ℂ B V))
      refine ⟨F, ?_⟩
      apply TensorProduct.ext'
      intro X v
      change (quaternionicCompactOriginalAdjointInclusion p q).toLinearMap X v =
        originalQuaternionicDefiningAction p q X v
      rw [definingActionHom_linear]
      rfl

instance originalQuaternionicDefiningGKModule_finite :
    FiniteDimensional ℂ (originalQuaternionicDefiningGKModule p q).V :=
  inferInstanceAs (FiniteDimensional ℂ V)

theorem originalQuaternionicDefiningGKModule_action (X : G) :
    LinearMap.toMatrixAlgEquiv' ((originalQuaternionicDefiningGKModule p q).action X) =
      ((E) X).val :=
  AlgEquiv.apply_symm_apply _ _

end ClassicalFPP.SectionFive
