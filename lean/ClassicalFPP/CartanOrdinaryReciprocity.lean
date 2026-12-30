import AlgebraicFPP.OrdinaryImageReciprocity
import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.RationalCompactGKModule

/-! Compact Frobenius reciprocity from the two Lie hypotheses used in Section 4. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

/-- The Section 4 injectivity and surjectivity theorems give compact
Frobenius reciprocity whenever the compact and parabolic tangent algebras
span and their intersection is the actual compact inducing tangent. -/
theorem ordinaryParameterEvaluation_bijective (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations M)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    Function.Bijective (N.parameterEvaluationCompactHom P.preservesBracket χ Z c) := by
  have hs : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
    have he : P.inclusion.range = P.k := P.range_eq_fixed
    exact (congrArg (fun a : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) ↦
      N.parabolicData.parabolic.toSubmodule ⊔ a.toSubmodule = ⊤) he).mpr hspan
  refine N.compactEvaluation_bijective P.preservesBracket χ Z hs ?_ c
  intro x hx
  apply hinter x
  exact (show P.inclusion.range = P.k from P.range_eq_fixed) ▸
    (show x.val ∈ P.inclusion.range from hx)

end ClassicalFPP.CartanPair
