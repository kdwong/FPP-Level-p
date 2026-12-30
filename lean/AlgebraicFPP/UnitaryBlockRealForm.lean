import AlgebraicFPP.Symplectic.UnitaryRealRestrictions
import AlgebraicFPP.Symplectic.BlockCoordinateProjection
import AlgebraicFPP.Symplectic.ReversedEntries
import ClassicalFPP.SectionFourOriginalPairConjugation

/-! The real structure on the inducing Levi of a unitary block datum. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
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

open private ClassicalFPP.SectionFour.compact_restriction_conjugation
  ClassicalFPP.SectionFour.tangent_conjugation_natural
  from ClassicalFPP.SectionFourOriginalPairConjugation

private theorem block_tangent (T : AlgebraicGroupLieAlgebra ℂ B) :
    Q.compactRestriction.tangent T = coordinateTangentMap Q.restriction T := by
  apply tangentFunctional_injective (A := ℂ ⊗[ℝ] A)
  exact (Q.ambient_restriction.1.choose_spec.1 T).trans
    (coordinateTangentMap_functional Q.restriction T).symm

/-- Conjugation on the ambient algebra with the compact subgroup
of the specified block Levi. -/
def blockAmbientConjugation : PairConjugation Q.ambientPair :=
  ClassicalFPP.SectionFour.compact_restriction_conjugation Q.compactRestriction
    F.conjugation Q.realLevi (fun x ↦ (Q.realLevi_apply x).symm) (by
      intro T
      rw [Q.block_tangent,Q.block_tangent]
      exact ClassicalFPP.SectionFour.tangent_conjugation_natural Q.restriction
        F.conjugation.coordinate Q.realLevi (fun x ↦ (Q.realLevi_apply x).symm) T)

private theorem block_real (x : Q.levi) : F.conjugation.lie x.val ∈ Q.levi := by
  apply (Q.levi_entries _).mpr
  intro i j hij
  exact C.real_zero ((Q.levi_entries _).mp x.property j i (Ne.symm hij))

/-- The restriction of the ambient real structure to the inducing Levi. -/
def blockRealForm : PairConjugation Q.leviPair :=
  Q.blockAmbientConjugation.restrictLie Q.levi.incl Subtype.val_injective
    Q.levi_inclusion.1 Q.levi_inclusion.2
    { toFun := fun x ↦ ⟨F.conjugation.lie x.val,Q.block_real x⟩
      invFun := fun x ↦ ⟨F.conjugation.lie x.val,Q.block_real x⟩
      left_inv := fun x ↦ Subtype.ext (F.conjugation.involutive x.val)
      right_inv := fun x ↦ Subtype.ext (F.conjugation.involutive x.val)
      map_add' := fun x y ↦ Subtype.ext (map_add F.conjugation.lie x.val y.val)
      map_smul' := fun z x ↦ Subtype.ext (map_smulₛₗ F.conjugation.lie z x.val) }
    (fun _ ↦ rfl)

theorem blockRealForm_apply (x : Q.levi) :
    (Q.blockRealForm.lie x).val = F.conjugation.lie x.val := rfl

theorem blockRealForm_coordinate : Q.blockRealForm.coordinate = Q.realLevi := rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
