import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags

/-! Independence of the split character from the choice of split coordinates. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 145000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

private theorem same_character {Q : GKCoordinates B m}
    {a b : PairCharacter Q}
    (h : (a.value : B) = b.value) (k : ∀ x, a.differential x = b.differential x) : a = b := by
  have e : a.value = b.value := by ext; exact h
  have e' : a.differential = b.differential := LieHom.ext k
  cases a
  cases b
  simp only at e e'
  congr

variable {U' : Type} [AddCommGroup U'] [Module ℂ U']
    {F F' : NormalizedData P.pairCoordinates M}

theorem ray_in_coordinates
    (S : OrdinaryInduction.SplitData F U) (T : OrdinaryInduction.SplitData F' U')
    (ν' ξ' : Dual ℂ U') (he : F = F')
    (u v : Dual ℂ (ℂ ⊗[ℝ] g))
    (h₁ : ∀ X, ν (S.projection X) = u X.val)
    (h₂ : ∀ X, ξ (S.projection X) = v X.val)
    (k₁ : ∀ X, ν' (T.projection X) = u X.val)
    (k₂ : ∀ X, ξ' (T.projection X) = v X.val) :
    ordinaryRay F Z (splitLine F S ν ξ) = ordinaryRay F' Z (splitLine F' T ν' ξ') := by
  subst F'
  have h : splitLine F S ν ξ = splitLine F T ν' ξ' := by
    funext t
    apply same_character ((S.compact_trivial _).trans (T.compact_trivial _).symm)
    intro X
    rw [S.differential,T.differential]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,h₁,h₂,k₁,k₂]
  exact congrArg (ordinaryRay F Z) h

#print axioms ray_in_coordinates
end ClassicalFPP.SectionSeven
