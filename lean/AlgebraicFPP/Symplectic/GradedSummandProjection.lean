import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.GradedSummandPairs
import ClassicalFPP.ParabolicLeviPositiveProjection

/-! Projection to the retained Levi summand on a nested pair of parabolics. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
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
variable {I A l : Type} [CommRing I] [HopfAlgebra ℝ I]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {N : NestedNormalizedParabolicData R Q}
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]

namespace GradedSummand

theorem first_coord (d : GradedSummand R Q U S) (N : NestedNormalizedParabolicData R Q) (x : R.l) :
    ((d.levi N).symm x).1.val = (d.lie.symm ⟨x.val,N.levi_le x.property⟩).1 := by
  let z := (d.levi N).symm x
  have he : d.lie (z.1.val, z.2) = ⟨x.val, N.levi_le x.property⟩ := by
    apply Subtype.ext
    exact (d.levi_val N z.1 z.2).symm.trans
      (congrArg (fun t : R.l ↦ t.val) ((d.levi N).apply_symm_apply x))
  exact (congrArg Prod.fst ((congrArg d.lie.symm he.symm).trans
    (d.lie.symm_apply_apply (z.1.val, z.2)))).symm

theorem first_positive (d : GradedSummand R Q U S) (N : NestedNormalizedParabolicData R Q)
    (h : ∀ y : Q.leviPositiveRootSubalgebra,
      (d.lie.symm y.val).1 ∈ positiveRootSubalgebra U.C.h U.C.positiveElement)
    (x : R.leviPositiveRootSubalgebra) :
    ((d.levi N).symm x.val).1 ∈ U.leviPositiveRootSubalgebra := by
  have hx : x.val.val ∈ positiveRootSubalgebra Q.C.h Q.C.positiveElement := by
    rw [← N.commonCartan]
    exact x.property
  change ((d.levi N).symm x.val).1.val ∈ positiveRootSubalgebra U.C.h U.C.positiveElement
  rw [d.first_coord N x.val]
  exact h ⟨⟨x.val.val,N.levi_le x.val.property⟩,hx⟩

end GradedSummand
end ClassicalFPP.SectionFour
