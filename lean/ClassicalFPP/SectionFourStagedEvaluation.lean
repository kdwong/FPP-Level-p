import ClassicalFPP.OrdinaryInductionStages

/-! The common evaluation identity for split induction in stages. -/

noncomputable section

set_option quotPrecheck false

open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B C g h l : Type u}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (O : NormalizedData P Q) (M : NormalizedData Q L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (χ : PairCharacter O.parabolicData.parabolicPair)
  (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "T" => (M.parameterFunctor ξ hQ).obj Z
local notation "S" => (O.parameterFunctor χ hP).obj (T)
local notation "e₁" => M.parameterEvaluation hQ ξ Z
local notation "e₂" => O.parameterEvaluation hP χ (T)
local notation "pO" => O.parabolicData.parabolic
local notation "pM" => M.parabolicData.parabolic

variable (N : NormalizedData P L) (ν : PairCharacter N.parabolicData.parabolicPair)

local notation "pN" => N.parabolicData.parabolic
local notation "S₀" => (N.parameterFunctor ν hP).obj Z
local notation "e₀" => N.parameterEvaluation hP ν Z
local notation "rO" => O.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rM" => M.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rN" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation:arg "dO" x:arg => O.halfDensity.differential x + χ.differential x
local notation:arg "dM" x:arg => M.halfDensity.differential x + ξ.differential x
local notation:arg "dN" x:arg => N.halfDensity.differential x + ν.differential x

/-- An isomorphism of normalized inductions taking direct evaluation to
the composite of the two inducing evaluations. -/
def StagedEvaluation : Prop :=
  ∃ E : S₀ ≅ S, ((e₁).comp (e₂)).comp (Representations.linearMap E.hom) = e₀

/-- The normalized induction-in-stages theorem with its evaluation identity
kept together under specialization to a split flag. -/
theorem stagedEvaluation_of_nested_parabolics
    (sectionO : h →ₗ⁅ℂ⁆ pO)
    (hsection : O.parabolicData.projection.comp sectionO = LieHom.id)
    (hj : ((pO).incl.comp sectionO).comp Q.inclusion = O.parabolicData.ambientPair.inclusion)
    (hja : (((pO).incl.comp sectionO).toLinearMap.rTensor C).comp Q.adjoint.coact =
      O.parabolicData.ambientPair.adjoint.coact.comp ((pO).incl.comp sectionO).toLinearMap)
    (a : pN →ₗ⁅ℂ⁆ pO) (b : pN →ₗ⁅ℂ⁆ pM) (c : pM →ₗ⁅ℂ⁆ pN)
    (ha : (pO).incl.comp a = (pN).incl)
    (hb : (pM).incl.comp b = O.parabolicData.projection.comp a)
    (hc : a.comp c = sectionO.comp (pM).incl)
    (hproj : N.parabolicData.projection = M.parabolicData.projection.comp b)
    (hNil : ∀ u : pO, O.parabolicData.projection u = 0 → ∃ w : pN, a w = u)
    (hr : (rM).comp (rO) = rN)
    (hd : ∀ w : pN, dN w = dO (a w) + dM (b w))
    (hdNil : ∀ u : pO, O.parabolicData.projection u = 0 → dO u = 0)
    (ψ : PairCharacter Q) (hψ : (ψ.value : C) = 1)
    (hψd : ∀ X : h, ψ.differential X = -dO (sectionO X))
    (hν : (ν.value : B) = 1) (hξ : (ξ.value : B) = 1) (hχ : (χ.value : C) = 1)
    (hO : (pO).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hM : (pM).toSubmodule ⊔ Q.inclusion.range.toSubmodule = ⊤) :
    O.StagedEvaluation M hP hQ χ ξ Z N ν :=
  O.exists_stagesIso_preserving_evaluation M hP hQ χ ξ Z N ν
    sectionO hsection hj hja a b c ha hb hc hproj hNil hr hd hdNil ψ hψ hψd hν hξ hχ hO hM

end ClassicalFPP.OrdinaryInduction.NormalizedData
