import SharedGK.Modules.Basic
import ClassicalFPP.CartanOrdinaryReciprocity
import ClassicalFPP.HomAlongCoaction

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

/-- Evaluation at the identity identifies the compact multiplicity of
the ordinary induction with the multiplicity in the actual
compact restriction of the inducing representation. -/
theorem parameter_evaluation_equiv
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    letI := c
    letI := S.coaction
    letI : TauCeti.Comodule ℂ B U := TauCeti.Comodule.Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    letI := Z.coaction
    ∃ F : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ B U Z.V,
      ∀ f x, F f x = N.parameterEvaluation P.preservesBracket
        χ Z (f x) := by
  intro S
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let _ := c
  let _ := S.coaction
  let _ : TauCeti.Comodule ℂ B U := TauCeti.Comodule.Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let e := N.parameterEvaluationCompactHom P.preservesBracket χ Z c
  have hb := P.ordinaryParameterEvaluation_bijective M N hA hspan
    hinter χ Z c
  have hc : W.coaction = Z.coaction :=
    N.parameterFibre_coaction_eq χ Z hχ
  let d : TauCeti.Comodule ℂ B U := TauCeti.Comodule.Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let t := homAlongCoaction (U := U) (V := Z.V) (a := d) (b := W.coaction) rfl hc
  exact ⟨(LinearEquiv.ofBijective e hb).trans t,fun _ _ ↦ rfl⟩

/-- An inducing compact map lifts to the ordinary induction with its
evaluation at the identity prescribed. -/
theorem parameter_evaluation_lift
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor B ∘ₗ (corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F) :
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    ∃ f : U →ₗ[ℂ] S.V, f.rTensor (ℂ ⊗[ℝ] A₀) ∘ₗ c.coact = S.coact ∘ₗ f ∧
      (N.parameterEvaluation P.preservesBracket χ Z).comp f = F := by
  intro S
  let _ := c
  let _ := S.coaction
  let _ := corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
  let _ := Z.coaction
  let F₀ : TauCeti.Comodule.Hom ℂ B U Z.V := ⟨F, hF⟩
  obtain ⟨E, hE⟩ := P.parameter_evaluation_equiv M N hA hspan hinter Z χ hχ c
  let I := E.symm F₀
  refine ⟨I.toLinearMap, I.map_coact, LinearMap.ext fun x ↦ ?_⟩
  exact (hE I x).symm.trans (congrArg (fun H : TauCeti.Comodule.Hom ℂ B U Z.V ↦ H x) (E.apply_symm_apply F₀))

/-- The compact multiplicity in ordinary induction equals the inducing
multiplicity computed with any coordinate restriction equal to the
restriction of the chosen parabolic. -/
theorem parameter_multiplicity_eq
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hβ : N.parabolicData.compact.coordinate = β)
    (Z : Representations.{u} M) (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    letI := c
    letI := S.coaction
    letI := corestrictRationalComodule β.toCoalgHom c
    letI := Z.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B U Z.V) := by
  subst β
  obtain ⟨E, _⟩ := P.parameter_evaluation_equiv M N hA hspan hinter Z χ hχ c
  exact E.finrank_eq

end ClassicalFPP.CartanPair
