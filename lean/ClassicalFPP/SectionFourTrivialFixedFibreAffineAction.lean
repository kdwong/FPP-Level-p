import ClassicalFPP.SectionFourTrivialBasedAffineAction
import ClassicalFPP.OrdinaryCompactFixedFibre

noncomputable section

open Representation WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{0} L) (ψ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (χ₀ : PairCharacter N.parabolicData.parabolicPair)

/-- Algebraic compact reciprocity for the same inducing coefficient
gives the common realization of the affine family. -/
theorem affineAction_of_fixedCompactFibre
    (h₀ : ψ 0 = χ₀) (hvalue₀ : (χ₀.value : B) = 1)
    (hvalue : ∀ v, ((ψ v).value : B) = 1)
    (hbij₀ : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP χ₀ Z c))
    (hbij : ∀ (v : ℂ) (U : Type) [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP (ψ v) Z c))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hA : AlgebraicPointsSeparate A) (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ (P.inclusion D) = 0)
    (hdiff : ∀ v (X : N.parabolicData.parabolic),
      (ψ v).differential X - χ₀.differential X = v * ζ X.val) :
    HasAffineNormalizedFamily N hP Z ψ χ₀ ζ :=
  affineAction_of_basedCompactEquiv N hP Z ψ χ₀ h₀
    (fun v ↦ N.exists_parameterCompactEquiv_of_fixed_fibre hP χ₀ Z (ψ v)
      hvalue₀ (hvalue v) hbij₀ (hbij v))
    hspan hA ζ hζ hdiff

end ClassicalFPP.SectionFour
