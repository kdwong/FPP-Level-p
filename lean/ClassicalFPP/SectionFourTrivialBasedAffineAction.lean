import ClassicalFPP.SectionFourTrivialNormalizedAffineAction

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

local notation:max "Ind" q:arg => ((N.parameterFunctor q hP).obj Z)
local notation:max "Eval" q:arg => (N.parameterEvaluation hP q Z)

/-- The normalized family has an affine Lie action after compact
identification with the prescribed standard module. -/
def HasAffineNormalizedFamily (ζ : Module.Dual ℂ g) : Prop :=
  HasAffineAlgebraicAction (Ind χ₀) (fun v ↦ Ind (ψ v))
    (Eval χ₀) (fun v ↦ Eval (ψ v)) ζ

/-- Evaluation-preserving compact equivalences realize the affine action
relative to the prescribed standard module at parameter zero. -/
theorem affineAction_of_basedCompactEquiv
    (h₀ : ψ 0 = χ₀)
    (hF : ∀ v : ℂ,
      letI := (Ind χ₀).coaction
      letI := (Ind (ψ v)).coaction
      ∃ f : Hom ℂ A (Ind χ₀).V (Ind (ψ v)).V,
        Function.Bijective f ∧ ∀ x, (Eval (ψ v)) (f x) = (Eval χ₀) x)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hA : AlgebraicPointsSeparate A) (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ (P.inclusion D) = 0)
    (hψ : ∀ v (X : N.parabolicData.parabolic),
      (ψ v).differential X - χ₀.differential X = v * ζ X.val) :
    HasAffineNormalizedFamily N hP Z ψ χ₀ ζ := by
  unfold HasAffineNormalizedFamily
  subst χ₀
  letI := (Ind (ψ 0)).coaction
  choose f hf heval using hF
  let F (v : ℂ) : (Ind (ψ 0)).V ≃ₗ[ℂ] (Ind (ψ v)).V :=
    letI := (Ind (ψ v)).coaction
    LinearEquiv.ofBijective (f v).toLinearMap (hf v)
  have hco (v : ℂ) : (F v).toLinearMap.rTensor A ∘ₗ (Ind (ψ 0)).coact =
      (Ind (ψ v)).coact ∘ₗ (F v).toLinearMap := by
    letI := (Ind (ψ v)).coaction
    exact (f v).map_coact
  exact affineAction_of_normalizedEvaluation N hP Z ψ F hco heval hspan hA ζ hζ hψ

end ClassicalFPP.SectionFour
