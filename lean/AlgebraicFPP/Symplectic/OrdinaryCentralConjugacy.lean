import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.OrdinaryCompactEvaluation

/-! Conjugation by a central compact point for two normalized
ordinary inductions, expressed in terms of their Levi modules. -/

noncomputable section
open CategoryTheory LieAlgebra ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance] LieRing.ofAssociativeRing

theorem ordinaryIso_of_levi_conjugacy
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ)) (hk : ∀ q, k * q = q * k)
    {B l l' : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    [LieRing l'] [LieAlgebra ℂ l'] {L : GKCoordinates B l} [L.Presentation] {L' : GKCoordinates B l'} [L'.Presentation]
    (N : NormalizedData P L) (N' : NormalizedData P L')
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z' : Representations.{0} L')
    (hr : N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap =
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (U : Z.V ≃ₗ[ℂ] Z'.V)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hUc : Z'.coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp Z.coact)
    (hZ : ∀ x z, U (Z.action (N.parabolicData.projection (p x)) z) =
      Z'.action (N'.parabolicData.projection x) (U z))
    (hD : ∀ x, N.halfDensity.differential (p x) + χ.differential (p x) =
      N'.halfDensity.differential x + χ'.differential x) :
    let S := (N.parameterFunctor χ hP).obj Z
    let S' := (N'.parameterFunctor χ' hP).obj Z'
    ∃ E : S ≅ S', (N'.parameterEvaluation hP χ' Z').comp (Representations.linearMap E.hom) =
      U.toLinearMap.comp ((N.parameterEvaluation hP χ Z).comp
        (atPoint k.ofConv S.coaction)) := by
  intro S S'
  apply N.exists_parameterIso_of_central_conjugacy N' hP χ Z χ' Z' hA k hk hr p hp U
  · intro x z
    have hs := N.parameterFibre_action χ Z (p x) z
    have ht := N'.parameterFibre_action χ' Z' x (U z)
    exact (congrArg (fun w : Z.V ↦ U w) hs).trans
      ((map_add U _ _).trans
        ((congrArg₂ (fun a b : Z'.V ↦ a + b) (hZ x z)
          ((map_smul U _ _).trans (congrArg (fun a : ℂ ↦ a • U z) (hD x)))).trans ht.symm))
  · have h₁ := congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦
        (U.toLinearMap.rTensor B).comp d.coact) (N.parameterFibre_coaction_eq χ Z hχ)
    have h₂ := congrArg (fun d : TauCeti.Comodule ℂ B Z'.V ↦
        d.coact.comp U.toLinearMap) (N'.parameterFibre_coaction_eq χ' Z' hχ')
    exact h₂.trans (hUc.trans h₁.symm)

end ClassicalFPP.SectionFour
