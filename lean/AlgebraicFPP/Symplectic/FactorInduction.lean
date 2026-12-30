import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

/-! Relative middle-degree induction on a single direct factor. -/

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

/-- The first-factor part of the tensor product formula for relative
induction. The inducing factor is a quotient on restriction to its Lie
algebra. The relative induction embeds in a sum of copies of the
induction on that factor. The vector space indexing those copies
carries no action of the first Lie algebra. -/
def InducesOnFactor (N : NestedNormalizedParabolicData R Q)
    (U : ProperThetaStableParabolic P₁ B₁) [U.ambientPair.Presentation]
    (i : U.l →ₗ⁅ℂ⁆ R.l) (j : (ℂ ⊗[ℝ] g₁) → Q.l) : Prop :=
  ∀ V : Representations.{0} R.leviPair, V.IsHarishChandra → V.IsIrreducible →
    ∃ M : Representations.{0} U.leviPair, M.IsHarishChandra ∧ M.IsIrreducible ∧
      (∃ f : V.V →ₗ[ℂ] M.V, f ≠ 0 ∧
        ∀ x v, f (V.action (i x) v) = M.action x (f v)) ∧
      let D := (N.relative.rightInductionFunctor Q.levi_preservesBracket N.relative.degree).obj V
      let D₁ := U.rightCohomologicalInduction U.degree M
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (E : D.V →ₗ[ℂ] D₁.V ⊗[ℂ] W), Function.Injective E ∧
          ∀ x v, E (D.action (j x) v) = (D₁.action x).rTensor W (E v)

end ClassicalFPP.SectionFour
