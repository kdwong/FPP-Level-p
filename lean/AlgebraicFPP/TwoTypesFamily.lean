import AlgebraicFPP.TwoTypesNormalized
import AlgebraicFPP.OrdinaryFiniteFibre

/-! A family of Harish-Chandra submodules of ordinary induction with the full multiplicity spaces of two specified types. -/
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
theorem twoTypes_family [Module.Finite ℂ Z.V] {Ω : Type}
    (χ : Ω → PairCharacter N.parabolicData.parabolicPair) (hχ : ∀ x, ((χ x).value : B) = 1)
    (hj : ∀ x, letI := c; letI := (S (χ x)).coaction;
               ∃ j : TauCeti.Comodule.Hom ℂ A V (S (χ x)).V, b ((ev (χ x)) (j z)) = 1)
    (he : ∀ x, letI := d; letI := (S (χ x)).coaction;
               ∃ f : E ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ A W (S (χ x)).V,
                 ∀ u w, b ((ev (χ x)) (f u w)) = β u w) :
    ∃ (X : Ω → HC.{0} R.pair) (F : ∀ x, CharacterCoefficient R (X x)),
      (∀ x, (F x).character = ψ) ∧
      (∀ x y, (F x).InducingEvaluation M (Q) (N.lineExponent Z b (χ x)) (X y)) ∧
      (∀ x, ∃ i : (X x).obj ⟶ S (χ x), Function.Injective (GK.linear i)) ∧
      ∃ U : ∀ x, E ≃ₗ[ℂ] (R.action d).IntertwiningMap (X x).obj.compactAction,
        ∀ x u w, (F x).value (U x u w) = β u w := by
  have ha (x : Ω) := N.finite_of_finite_fibre hP (χ x) Z hspan
  choose F hF hF' hu using fun x ↦ twoTypes_normalized N hP Z b c d p hp m hm hr honto
    hspan z ψ hz β (χ x) (hχ x) (ha x) (hj x) (he x)
  choose U hU using hu
  exact ⟨fun x ↦ twoTypesHC (S (χ x)) c d (ha x),F,hF,
    fun x y ↦ hF' x _ (ha y),
    fun x ↦ ⟨twoTypesInclusion _ c d (ha x),twoTypesInclusion_injective _ c d (ha x)⟩,U,hU⟩

end ClassicalFPP.ABPTV
