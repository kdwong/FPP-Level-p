import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.RationalCompactPairModule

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
theorem ordinaryParameterEvaluation_bijective (P : CartanPair A₀ g₀)
    (M : AlgebraicPair B l) (N : OrdinaryInduction.NormalizedData P.algebraicPair M)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : PairModule M)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    Function.Bijective (N.parameterEvaluationCompactHom P.preservesBracket χ Z c) := by
  have hs : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
    have he : P.inclusion.range = P.k := P.range_eq_fixed
    exact (congrArg (fun a : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) ↦
      N.parabolicData.parabolic.toSubmodule ⊔ a.toSubmodule = ⊤) he).mpr hspan
  refine ⟨N.parameterEvaluationCompactHom_injective P.preservesBracket χ Z hs c, ?_⟩
  let X := P.compactRationalModule hA c
  exact N.parameterEvaluationCompactHom_surjective_of_tangent_intersection P.preservesBracket χ Z
    P.k (P.compactLiePair hA) X (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA) P.adjoint_differential hspan hinter

end ClassicalFPP.CartanPair
