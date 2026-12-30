import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FactorInduction
import AlgebraicFPP.Symplectic.LieTensorProjection
import AlgebraicFPP.Symplectic.SplitZeroTensor

/-! Descent of a relative subquotient through a tensor factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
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


namespace Retained

theorem induced_factor_of_tensor
    (N : NestedNormalizedParabolicData R Q)
    (U : ProperThetaStableParabolic P₁ B₁) [U.ambientPair.Presentation]
    (i : U.l →ₗ⁅ℂ⁆ R.l) (j : (ℂ ⊗[ℝ] g₁) → Q.l)
    (h : InducesOnFactor N U i j)
    (Z : Representations.{0} R.leviPair) (V : Representations.{0} Q.leviPair)
    (Y : Representations.{0} P₁.pairCoordinates) (W : ModuleCat.{0} ℂ)
    (hZ : Z.IsHarishChandra) (hi : Z.IsIrreducible)
    (hs : Representations.IsSubquotient V
      ((N.relative.rightInductionFunctor Q.levi_preservesBracket N.relative.degree).obj Z))
    (ht : tensorOnFirst Y.V Y.action V.V V.action W j)
    (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₁))
    (hc : ∀ x : ℂ ⊗[ℝ] A₁, x * x = x → x = 0 ∨ x = 1)
    (hir : Y.IsIrreducible) (hne : Nontrivial V.V) :
    ∃ M : Representations.{0} U.leviPair, M.IsHarishChandra ∧ M.IsIrreducible ∧
      Representations.IsSubquotient Y (U.rightCohomologicalInduction U.degree M) ∧
      ∃ g : Z.V →ₗ[ℂ] M.V, g ≠ 0 ∧
        ∀ x v, g (Z.action (i x) v) = M.action x (g v) := by
  obtain ⟨M,hM,hI,hg,W',_,_,f,hf,hL⟩ := h Z hZ hi
  refine ⟨M,hM,hI,?_,hg⟩
  obtain ⟨t,ht',hLie⟩ := ht
  letI := Module.Finite.of_injective P₁.inclusion.toLinearMap P₁.injective_inclusion
  exact V.tensor_first_subquotient Y j t ht' hLie hp hc hir hne
    _ (U.rightCohomologicalInduction U.degree M) hs f hf hL

end Retained
end ClassicalFPP.SectionFour
