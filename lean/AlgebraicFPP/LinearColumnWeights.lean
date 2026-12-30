import SharedGK.Modules.Basic
import AlgebraicFPP.LinearFundamentalCoordinates

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

/-- The defining weights at or above the upper endpoint of a simple
root add to the fundamental weight at that root. -/
theorem column_weight (α : C.rootBase.support) {i j : I}
    (h : C.rootSystem.root α.val = M.e i - M.e j) :
    C.rootBase.toCoweightBasis.coord α =
      ∑ k ∈ Finset.univ.filter (fun k ↦ M.level i ≤ M.level k), M.e k := by
  classical
  apply C.rootBase.toCoweightBasis.ext
  intro β
  obtain ⟨k,l,hkl,hb⟩ := M.roots β.val
  have ht : C.rootBase.toCoweightBasis.coord α (C.rootBase.toCoweightBasis β) =
      if α = β then 1 else 0 := by
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    by_cases he : α = β
    · subst β
      simp
    · simp [he,Ne.symm he]
  have hc : C.rootBase.toCoweightBasis β = IsKilling.coroot β.val.val :=
    C.rootBase.toCoweightBasis_apply β
  rw [ht,hc,LinearMap.sum_apply]
  have he (a : I) : M.e a (IsKilling.coroot β.val.val) =
      (if a = k then 1 else 0) - (if a = l then 1 else 0) :=
    M.coroot β.val k l hkl hb a
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and]
  simp only [← M.simple_crosses α β h hb]
  have hlt := (M.simple_step β hb).1
  by_cases hk : M.level i ≤ M.level k
  · by_cases hl : M.level i ≤ M.level l
    · simp [hk,hl,not_lt_of_ge hl]
    · simp [hk,hl,lt_of_not_ge hl]
  · have hl : ¬ M.level i ≤ M.level l := fun u ↦ hk (u.trans hlt.le)
    simp [hk,hl]

end DiagonalRepresentation
end ClassicalFPP.SectionNine
