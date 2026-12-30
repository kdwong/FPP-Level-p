import AlgebraicFPP.Symplectic.GradedSummand
import ClassicalFPP.ParabolicDeterminantTwist
import ClassicalFPP.OppositeParabolicRoots

/-! The inverse image of the finer parabolic inside the coarser Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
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
variable {I A l : Type} [CommRing I] [HopfAlgebra ℝ I]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {N : NestedNormalizedParabolicData R Q}
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
open RationalComodule SectionTen
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => ℂ ⊗[ℝ] g₁
local notation "C" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A)
local notation "PP" => productPairCoordinates P₁.pairCoordinates S

namespace GradedSummand
variable (d : GradedSummand R Q U S)

theorem complement (x : U.q) : x.val - (U.projection x).val ∈ U.u := by
  let z := LieSubalgebra.inclusion U.levi_le_parabolic (U.projection x)
  have h : U.projection (x - z) = 0 := by
    rw [map_sub,U.projection_levis,sub_self]
  exact (U.projection_kernel _).mp h

theorem parabolic_mem (x : U.q) (y : l) : d.incl (x.val,y) ∈ R.q := by
  have h := R.levi_le_parabolic ((d.levi_iff (U.projection x).val y).mpr (U.projection x).property)
  have h' := R.radical_le_parabolic (d.radical _ (complement x))
  have k := R.q.add_mem h' h
  rw [← map_add, show (x.val - (U.projection x).val,(0:l)) + ((U.projection x).val,y) =
    (x.val,y) from Prod.ext (sub_add_cancel _ _) (zero_add _)] at k
  exact k

/-- The opposite nilradical of the first factor maps to the opposite
nilradical of the finer parabolic. Thus the parabolic contains precisely
the parabolic of the first factor and the entire second factor. -/
theorem parabolic_iff (x : H) (y : l) : d.incl (x,y) ∈ R.q ↔ x ∈ U.q := by
  refine ⟨fun hx ↦ ?_, fun h ↦ d.parabolic_mem ⟨x,h⟩ y⟩
  have ht : x ∈ U.q.toSubmodule ⊔ U.oppositeRadical.toSubmodule := by
    rw [U.isCompl_parabolic_oppositeRadical.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ht
  have hm := R.q.sub_mem hx (d.parabolic_mem ⟨u,hu⟩ y)
  change d.incl (u + v,y) - d.incl (u,y) ∈ R.q at hm
  rw [← map_sub, show (u+v,y)-(u,y)=(v,(0:l)) from
    Prod.ext (add_sub_cancel_left u v) (sub_self y)] at hm
  have hz := Submodule.disjoint_def.mp R.isCompl_parabolic_oppositeRadical.disjoint
    _ hm (d.opposite _ hv)
  have e : v = 0 := congrArg Prod.fst (d.incl_injective (hz.trans (map_zero d.incl).symm))
  rw [e,add_zero]
  exact hu

end GradedSummand
end ClassicalFPP.SectionFour
