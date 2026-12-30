import AlgebraicFPP.Symplectic.OrdinaryEvaluationAll
import ClassicalFPP.OrdinaryCompactMultiplicity

/-! Compact multiplicities of a family of principal series with fixed compact restriction. -/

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
  (Z : Representations.{u} M)

abbrev ordinaryMember : Representations.{u} P.pairCoordinates :=
  (N.parameterFunctor χ P.preservesBracket).obj Z

abbrev CompactMultiplicity {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) : Prop :=
  letI := c
  letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let S := P.ordinaryMember M N χ Z
  letI := S.coaction
  letI := Z.coaction
  Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) V S.V) =
    Module.finrank ℂ (Hom ℂ B V Z.V)

theorem family_multiplicity (he : P.AllParameterEvaluations M N)
    (hχ : (χ.value : B) = 1)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    P.CompactMultiplicity M N χ Z c :=
  N.parameterEvaluation_finrank P.preservesBracket χ hχ Z c (he χ Z c)

end ClassicalFPP.CartanPair
