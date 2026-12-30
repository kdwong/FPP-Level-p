import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryParameterMultiplicityOne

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

  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

abbrev InducingMultiplicityOne
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (Z : Representations.{u} M)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) : Prop :=
  letI := corestrictRationalComodule β.toCoalgHom c
  letI := Z.coaction
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B U Z.V) = 1

theorem inducing_multiplicity_one
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hβ : N.parabolicData.compact.coordinate = β)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)
    (h : InducingMultiplicityOne M β Z c) :
    P.ParameterMultiplicityOne M N Z χ c :=
  P.parameter_multiplicity_one M N hA hspan hinter β hβ Z χ hχ c h

end ClassicalFPP.CartanPair
