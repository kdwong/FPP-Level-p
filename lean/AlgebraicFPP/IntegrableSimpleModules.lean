import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableLieSubmodules
import ClassicalFPP.SemisimpleCompleteReducibility

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

variable [FiniteDimensional ℂ L] [IsKilling ℂ L]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hs : AlgebraicPointsSeparate B) (hc : ∀ b : B, b * b = b → b = 0 ∨ b = 1)


include hs hc in
/-- An irreducible constituent of a finite-dimensional module which
integrates on the connected subgroup also integrates there. -/
theorem rationalOn_simple_quotient [FiniteDimensional ℂ V]
    [LieModule.IsIrreducible ℂ L W] (hV : RationalOn j V)
    (f : V →ₗ⁅ℂ,L⁆ W) (v : V) (hv : f v ≠ 0) : RationalOn j W := by
  classical
  have htop : f.range = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top f.range).resolve_left fun hz ↦ hv ?_
    have hm : f v ∈ f.range := ⟨v,rfl⟩
    rw [hz] at hm
    exact hm
  have hsplit : TauCeti.HasInvariantOutsideIrreducible.{0} ℂ L :=
    semisimple_hasInvariantOutsideIrreducible
  obtain ⟨S,hS⟩ := hsplit.exists_isCompl f.ker
  have hcS := LieSubmodule.isCompl_toSubmodule.mpr hS
  let F : S →ₗ[ℂ] W := f.toLinearMap.comp S.toSubmodule.subtype
  have hF : Function.Bijective F := by
    constructor
    · apply (injective_iff_map_eq_zero F).mpr
      intro x hx
      exact Subtype.ext ((Submodule.disjoint_def.mp hcS.disjoint) (x : V)
        (LieModuleHom.mem_ker.mpr hx) x.property)
    · intro w
      obtain ⟨x,rfl⟩ := (LieModuleHom.range_eq_top f).mp htop w
      have hx : x ∈ f.ker.toSubmodule ⊔ S.toSubmodule := by
        rw [hcS.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨y,hy⟩,?_⟩
      change f y = f (u + y)
      rw [map_add,LieModuleHom.mem_ker.mp hu,zero_add]
  let e : S ≃ₗ[ℂ] W := LinearEquiv.ofBijective F hF
  refine rationalOn_equiv j e.symm ?_ (rationalOn_submodule j hs hc S hV)
  intro D w
  apply e.injective
  rw [e.apply_symm_apply]
  exact (congrArg (fun z : W ↦ ⁅j D,z⁆) (e.apply_symm_apply w).symm).trans
    (f.map_lie (j D) ((e.symm w : S) : V)).symm

end InvariantDifferentials
end ABPTV
end ClassicalFPP
