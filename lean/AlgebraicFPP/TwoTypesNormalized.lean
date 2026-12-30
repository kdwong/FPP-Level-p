import AlgebraicFPP.TwoTypesInduction
import AlgebraicFPP.TwoTypesEvaluation

/-! Restriction of normalized induction to the character and a prescribed compact type. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (Z : Representations.{0} L)
  (b : Z.V ≃ₗ[ℂ] ℂ)
  {V W E : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] [AddCommGroup E] [Module ℂ E]
  (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W)
  {M : Subgroup R.K} {ι : Type} (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  (m : ι → R.K) (hm : ∀ i, m i ∈ M)
  (hr : ∀ i, R.point (m i) = (p i).comp N.parabolicData.compact.coordinate.toAlgHom)
  (honto : ∀ k ∈ M, ∃ i, m i = k)
  (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
  (z : V) (ψ : R.K →* ℂ) (hz : ∀ k, R.action c k z = ψ k • z)
  (β : E → W → ℂ)
local notation "Q" => N.parabolicData.parabolic
local notation "S" a:arg => CategoryTheory.Functor.obj (N.parameterFunctor a hP) Z
local notation "ev" a:arg => N.parameterEvaluation hP a Z

include hp hm hr honto hspan hz in
theorem twoTypes_normalized (χ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) (ha : FiniteTypeMultiplicities (S χ).coaction)
    (hj : letI := c
          letI := (S χ).coaction
          ∃ j : TauCeti.Comodule.Hom ℂ A V (S χ).V, b ((ev χ) (j z)) = 1)
    (he : letI := d
          letI := (S χ).coaction
          ∃ f : E ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ A W (S χ).V, ∀ u w, b ((ev χ) (f u w)) = β u w) :
    ∃ F : CharacterCoefficient R (twoTypesHC (S χ) c d ha),
      F.character = ψ ∧
      (∀ (Y : Representations.{0} P) (hY : FiniteTypeMultiplicities Y.coaction),
        F.InducingEvaluation M (Q) (N.lineExponent Z b χ) (twoTypesHC Y c d hY)) ∧
      ∃ U : E ≃ₗ[ℂ] (R.action d).IntertwiningMap (twoTypesHC (S χ) c d ha).obj.compactAction,
        ∀ u w, F.value (U u w) = β u w := by
  let f := b.toLinearMap.comp (ev χ)
  obtain ⟨F,hF,hf⟩ := twoTypes_character (S χ) c d ha f z ψ hz hj
  refine ⟨F,hF,?_,twoTypes_evaluation (S χ) c d ha f F hf β he⟩
  exact CharacterCoefficient.inducing_evaluation_restricted N hP Z b χ c d ha
    hχ p hp m hm hr honto hspan F hf

end ClassicalFPP.ABPTV
