import AlgebraicFPP.UnitaryRelativeData
import AlgebraicFPP.RelativeNormalizedAction
import AlgebraicFPP.Symplectic.RelativeBlockDeterminant

/-! The ordinary normalized coefficient, with the prescribed determinant character. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)

theorem normalized_inflation (Z : Representations.{0} Q.leviPair) :
    Q.IsNormalizedInflation Z ((Q.relativeData hc).normalizedInflationFunctor.obj Z) := by
  let N := Q.relativeData hc
  let r := Q.relativeCoordinates hc
  refine ⟨LinearEquiv.refl ℂ Z.V,?_,?_⟩
  · intro x v
    have he : LinearMap.trace ℂ Q.radical (Q.radicalAction x) =
        LinearMap.trace ℂ N.radical.V (N.radical.action x) := r.radical_trace x
    change (N.normalizedInflationFunctor.obj Z).action x v =
      Z.action (Q.projection x) v + LinearMap.trace ℂ Q.radical (Q.radicalAction x) • v
    rw [he]
    exact N.normalized_action_trace Z x v
  · have he : Q.determinantCharacter = (N.determinant.value : B) := r.determinant
    change (N.normalizedInflationFunctor.obj Z).coact.comp LinearMap.id =
      (shift Z.V Q.determinantCharacter).comp Z.coact
    rw [LinearMap.comp_id,N.normalized_coact_det,he]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
