import AlgebraicFPP.CompactImagePair
import ClassicalFPP.OrdinaryCompactReciprocity

noncomputable section

open Langlands.RealCoveringGroups WithConv LieAlgebra Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {V : Type u} [AddCommGroup V] [Module ℂ V]

local notation "D" => N.parabolicData.parabolic

/-- Compact Frobenius reciprocity for an algebraic pair. No condition on the
centre is necessary. The parabolic and compact Lie algebras must span the
ambient Lie algebra and have the prescribed intersection. -/
theorem compactEvaluation_bijective
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (c : TauCeti.Comodule ℂ A V) :
    Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c) := by
  refine ⟨N.parameterEvaluationCompactHom_injective hP χ Z hspan c, ?_⟩
  let liftable (a : TauCeti.Comodule ℂ A V) :=
    Function.Surjective (N.parameterEvaluationCompactHom hP χ Z a)
  have hl : liftable (R.compactImageModule c).coaction :=
    N.parameterEvaluationCompactHom_surjective_of_tangent_intersection hP χ Z
      P.inclusion.range R.compactImage (R.compactImageModule c)
      R.image_inclusion R.image_adjoint R.adjoint_differential hspan hinter
  rw [R.compactImageModule_coaction] at hl
  exact hl

end ClassicalFPP.OrdinaryInduction.NormalizedData
