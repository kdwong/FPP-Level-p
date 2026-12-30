import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableLieModules
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import ClassicalFPP.RetainedLieResults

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

variable (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h)


/-- A weight occurs if a finite-dimensional Lie module contains a
highest vector of that weight and integrates along the given inclusion. -/
def OccursOn (μ : Module.Dual ℂ h) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (_ : LieRingModule L M) (_ : LieModule ℂ L M) (_ : Module.Finite ℂ M),
    RationalOn j M ∧ ∃ v : M, IsHighestWeightVector h (positiveRootSubalgebra h H) μ v

theorem occursOn_zero : OccursOn j h H 0 := by
  let T := TrivialLieModule ℂ L ℂ
  let e : T ≃ₗ[ℂ] ℂ := TrivialLieModule.equiv ℂ L ℂ
  letI : Module.Finite ℂ T := Module.Finite.of_injective e.toLinearMap e.injective
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨TauCeti.Comodule.trivial,?_⟩,e.symm 1,?_,?_,?_⟩
  · intro D v
    change LinearMap.tensorComponent (tangentFunctional B D) (v ⊗ₜ[ℂ] (1 : B)) = 0
    have hz : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      simp
    rw [LinearMap.tensorComponent_tmul,hz,zero_smul]
  · exact (map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero
  · apply (LieModule.mem_weightSpace _ _).mpr
    intro X
    change (0 : T) = (0 : ℂ) • e.symm 1
    rw [zero_smul]
  · intro _ _
    rfl

theorem occursOn_add {μ ν : Module.Dual ℂ h} (hm : OccursOn j h H μ)
    (hn : OccursOn j h H ν) : OccursOn j h H (μ + ν) := by
  obtain ⟨V,_,_,_,_,_,hV,v,hv,hw,hp⟩ := hm
  obtain ⟨W,_,_,_,_,_,hW,w,hw₀,hq,hr⟩ := hn
  refine ⟨V ⊗[ℂ] W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    rationalOn_tensor j hV hW,v ⊗ₜ[ℂ] w,?_,?_,?_⟩
  · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw₀
    intro he
    apply hv
    simpa only [LinearMap.tensorComponent_tmul,hφ,one_smul,map_zero]
      using congrArg (LinearMap.tensorComponent φ) he
  · apply (LieModule.mem_weightSpace _ _).mpr
    intro X
    have h₁ : ⁅(X : L),v⁆ = μ X • v := (LieModule.mem_weightSpace _ _).mp hw X
    have h₂ : ⁅(X : L),w⁆ = ν X • w := (LieModule.mem_weightSpace _ _).mp hq X
    change ⁅(X : L),v ⊗ₜ[ℂ] w⁆ = (μ X + ν X) • (v ⊗ₜ[ℂ] w)
    rw [TensorProduct.LieModule.lie_tmul_right,h₁,h₂,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]
  · intro X hX
    rw [TensorProduct.LieModule.lie_tmul_right,hp X hX,hr X hX,
      TensorProduct.zero_tmul,TensorProduct.tmul_zero,zero_add]

/-- Highest weights realized by restriction of finite-dimensional
modules form an additive submonoid of the dual Cartan algebra. -/
def integrableWeights : AddSubmonoid (Module.Dual ℂ h) where
  carrier := { μ | OccursOn j h H μ }
  zero_mem' := occursOn_zero j h H
  add_mem' := occursOn_add j h H

end InvariantDifferentials
end ABPTV
end ClassicalFPP
