import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryEvaluationEquivalence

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

abbrev EvaluationIdentifies
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) : Prop :=
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    letI := c
    letI := S.coaction
    letI : TauCeti.Comodule ℂ B U := TauCeti.Comodule.Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    letI := Z.coaction
    ∃ F : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ B U Z.V,
      ∀ f x, F f x = N.parameterEvaluation P.preservesBracket
        χ Z (f x)

theorem parameter_evaluation_equiv_at
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    P.EvaluationIdentifies M N Z χ c :=
  P.parameter_evaluation_equiv M N hA hspan hinter Z χ hχ c

abbrev EvaluationLifts
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (F : U →ₗ[ℂ] Z.V) : Prop :=
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    ∃ f : U →ₗ[ℂ] S.V, f.rTensor (ℂ ⊗[ℝ] A₀) ∘ₗ c.coact = S.coact ∘ₗ f ∧
      (N.parameterEvaluation P.preservesBracket χ Z).comp f = F

theorem parameter_evaluation_lift_at
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor B ∘ₗ (corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F) :
    P.EvaluationLifts M N Z χ c F :=
  P.parameter_evaluation_lift M N hA hspan hinter Z χ hχ c F hF

abbrev MultiplicityAgrees
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) : Prop :=
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    letI := c
    letI := S.coaction
    letI := corestrictRationalComodule β.toCoalgHom c
    letI := Z.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B U Z.V)

theorem parameter_multiplicity_eq_at
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hβ : N.parabolicData.compact.coordinate = β)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    P.MultiplicityAgrees M N Z χ β c :=
  P.parameter_multiplicity_eq M N hA hspan hinter β hβ Z χ hχ c

end ClassicalFPP.CartanPair
