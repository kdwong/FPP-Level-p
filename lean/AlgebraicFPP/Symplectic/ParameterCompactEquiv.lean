import AlgebraicFPP.Symplectic.ParameterCompactRestriction
import ClassicalFPP.OrdinaryCompactFixedFibre
/-! Equivariance of compact restriction under changes of the inducing parameter. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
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

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

variable (χ : PairCharacter N.parabolicData.parabolicPair)

variable (ψ : PairCharacter N.parabolicData.parabolicPair)

/-- The two compact representations agree by a map preserving evaluation
in the common inducing fibre. -/
def ParameterCompactEquiv (Z : Representations.{u} M) : Prop :=
  let S := P.ordinaryMember M N χ Z
  let T := P.ordinaryMember M N ψ Z
  letI := S.coaction
  letI := T.coaction
  ∃ j : Hom ℂ (ℂ ⊗[ℝ] A₀) S.V T.V, Function.Bijective j ∧
    ∀ x, N.parameterEvaluation P.preservesBracket ψ Z (j x) =
      N.parameterEvaluation P.preservesBracket χ Z x

theorem parameter_compact_equiv (he : P.AllParameterEvaluations M N)
    (hχ : P.TrivialParameterRestriction M N χ) (hψ : P.TrivialParameterRestriction M N ψ)
    (Z : Representations.{u} M) :
    P.ParameterCompactEquiv M N χ ψ Z :=
  N.exists_parameterCompactEquiv_of_fixed_fibre P.preservesBracket χ Z ψ hχ hψ
    (fun _ _ _ c ↦ he χ Z c) (fun _ _ _ c ↦ he ψ Z c)

end ClassicalFPP.CartanPair
