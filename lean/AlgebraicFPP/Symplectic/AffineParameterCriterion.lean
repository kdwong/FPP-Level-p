import ClassicalFPP.SectionFourTrivialFixedFibreAffineAction

/-! A fixed inducing module and a family of compactly trivial characters. -/
noncomputable section

open Representation WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)


theorem affineAction_of_reciprocity {E : Type} (Z : Representations.{0} L)
    (χ : E → PairCharacter N.parabolicData.parabolicPair)
    (hv : ∀ e, (χ e).value = 1)
    (hb : ∀ (μ : PairCharacter N.parabolicData.parabolicPair)
      {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP μ Z c))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hA : AlgebraicPointsSeparate A)
    (t : E) (parameters : ℂ → E) (h₀ : parameters 0 = t)
    (ζ : Module.Dual ℂ g) (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ (P.inclusion D) = 0)
    (hdiff : ∀ v (X : N.parabolicData.parabolic),
      (χ (parameters v)).differential X - (χ t).differential X = v * ζ X.val) :
    HasAffineNormalizedFamily N hP Z (fun v ↦ χ (parameters v)) (χ t) ζ :=
  affineAction_of_fixedCompactFibre N hP Z (fun v ↦ χ (parameters v)) (χ t)
    (congrArg χ h₀) (congrArg GroupLike.val (hv t))
    (fun v ↦ congrArg GroupLike.val (hv (parameters v)))
    (fun _ _ _ c ↦ hb _ c) (fun _ _ _ _ c ↦ hb _ c)
    hspan hA ζ hζ hdiff

end ClassicalFPP.SectionFour
