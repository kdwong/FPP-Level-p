import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCosets
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.RationalTangent
import ClassicalFPP.TangentHopfQuotient

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

namespace ReflectionCosets
variable {i : K →* J} (C : ReflectionCosets i)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)

variable {G : ComplexAffineGroup K} {F : ComplexAffineGroup J}

/-- The inclusion of the determinant-one subgroup induces a
surjection on tangent spaces at the identity. Indeed, every function
vanishing on that subgroup is annihilated by 1 + det. -/
theorem tangent_surj (p : F.Coord →ₐc[ℂ] G.Coord) (hp : Function.Surjective p)
    (hi : ∀ k b, G.point k (p b) = F.point (i k) b)
    (hd : F.Regular C.det) : Function.Surjective (coordinateTangentMap p) := by
  intro Y
  obtain ⟨c,hc⟩ := hd
  have he : (Coalgebra.counit : F.Coord →ₗ[ℂ] ℂ) (1 + c) = 2 := by
    change Bialgebra.counitAlgHom ℂ F.Coord (1 + c) = 2
    rw [← F.point_one,map_add,map_one,hc,map_one,one_add_one_eq_two]
  have hker : LinearMap.ker p.toCoalgHom.toLinearMap ≤
      LinearMap.ker (tangentFunctional F.Coord Y) := by
    intro b hb
    have hzero : F.point 1 b = 0 := by
      have h := hi 1 b
      rw [map_one i,show p b = 0 from LinearMap.mem_ker.mp hb,map_zero] at h
      exact h.symm
    have e : (Coalgebra.counit : F.Coord →ₗ[ℂ] ℂ) b = 0 := by
      rw [F.point_one] at hzero
      exact hzero
    have h : b * (1 + c) = 0 := by
      apply F.separates
      intro a
      rw [map_mul,map_add,map_one,hc,map_zero]
      rcases C.signs a with ha|ha
      · obtain ⟨k,rfl⟩ := C.kernel a ha
        rw [← hi,show p b = 0 from LinearMap.mem_ker.mp hb,map_zero,zero_mul]
      · rw [ha,add_neg_cancel,mul_zero]
    have hz := congrArg (tangentFunctional F.Coord Y) h
    rw [tangentFunctional_mul,e,zero_mul,add_zero,he,map_zero] at hz
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hz).resolve_right (by norm_num))
  obtain ⟨X,hX⟩ := exists_tangentFunctional_descend p hp Y hker
  exact ⟨X,tangentFunctional_injective ((coordinateTangentMap_functional p X).trans hX)⟩

end ReflectionCosets
end ABPTV
end ClassicalFPP
