import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FactorInduction
import AlgebraicFPP.Symplectic.LeviProductSubquotient

/-! The first tensor factor of a constituent of relative induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

open SectionThree Representations RationalComodule
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing l] [LieAlgebra ℂ l] {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
  {Γ : PairConjugation Q.leviPair} {γ : PairConjugation P₁.pairCoordinates}
  {Δ : PairConjugation S}
  {Z : Representations.{0} Q.leviPair} {Y : Representations.{0} P₁.pairCoordinates}
  {W : Representations.{0} S}

/-- Projecting the tensor embedding to its first factor exhibits the
first simple constituent as a subquotient of the induced module on that
factor. The map on the inducing module is retained. -/
theorem first_constituent_of_induction
    (L : LeviProductPresentation Γ γ Δ Z Y W)
    (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₁))
    (hc : ∀ x : ℂ ⊗[ℝ] A₁, x * x = x → x = 0 ∨ x = 1)
    (hY : Y.IsIrreducible) (hn : Nontrivial Z.V)
    {N : NestedNormalizedParabolicData R Q} {i : U.l →ₗ⁅ℂ⁆ R.l}
    (φ : ((ℂ ⊗[ℝ] g₁) × l) ≃ₗ⁅ℂ⁆ Q.l) (he : L.lie = φ)
    (induce : InducesOnFactor N U i (fun x ↦ φ (x,0)))
    (V : Representations.{0} R.leviPair)
    (hV : V.IsHarishChandra) (hi : V.IsIrreducible)
    (hs : IsSubquotient Z
      ((N.relative.rightInductionFunctor Q.levi_preservesBracket N.relative.degree).obj V)) :
    ∃ M : Representations.{0} U.leviPair, M.IsHarishChandra ∧ M.IsIrreducible ∧
      (∃ f : V.V →ₗ[ℂ] M.V, f ≠ 0 ∧
        ∀ x v, f (V.action (i x) v) = M.action x (f v)) ∧
      IsSubquotient Y (U.rightCohomologicalInduction U.degree M) := by
  subst φ
  letI := Module.Finite.of_injective P₁.inclusion.toLinearMap P₁.injective_inclusion
  obtain ⟨M,hM,hir,hf,D,_,_,F,hF,hFL⟩ := induce V hV hi
  exact ⟨M,hM,hir,hf,L.first_subquotient hp hc hY hn _
    (U.rightCohomologicalInduction U.degree M) hs F hF hFL⟩

end ClassicalFPP.SectionFour
