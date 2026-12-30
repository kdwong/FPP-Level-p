import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryNormalizedData
import AlgebraicFPP.StableComplementProjection

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
  {Z : Representations.{0} L}

/-- An eigenvector in a stable subspace of the inducing representation
has the same eigenvalue for the normalized coefficient on that subspace. -/
theorem coefficient_in_subspace
    (S : Subrepresentation Z.obj.ρ) (x : N.parabolicData.parabolic)
    (v : S.toSubmodule) (a : ℂ)
    (h : (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action x v.val = a • v.val) :
    (pairCharacterTwist χ (N.inflationFunctor.obj (GK.submodule (X := Z) S))).action x v =
      a • v := by
  let j := GK.inclusion (X := Z) S
  let f := (N.inflationFunctor ⋙ characterTwistFunctor χ).map j
  have hf : Function.Injective (GK.linear f) := fun _ _ e ↦ Subtype.ext e
  exact hf ((GK.lie f x v).trans (h.trans (map_smul (GK.linear f) a v).symm))

end ClassicalFPP.OrdinaryInduction.NormalizedData
