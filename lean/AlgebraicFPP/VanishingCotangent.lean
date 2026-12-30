import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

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
namespace CompactQuotient

variable {B : Type} [CommRing B] [Algebra ℂ B]

/-- At a point having no nonzero tangent vector annihilating the
equations in I, the maximal ideal is its own square modulo I. -/
theorem vanishing_cotangent (ε : B →ₐ[ℂ] ℂ) (I : Ideal B)
    (hi : I ≤ RingHom.ker ε)
    (ht : ∀ f : Module.Dual ℂ B, (∀ x y, f (x*y) = ε x * f y + ε y * f x) →
      (∀ x ∈ I, f x = 0) → f = 0) :
    RingHom.ker ε ≤ I ⊔ RingHom.ker ε * RingHom.ker ε := by
  let m := RingHom.ker ε
  let U := (I ⊔ m * m).restrictScalars ℂ
  let π : B →ₗ[ℂ] B := LinearMap.id - (Algebra.linearMap ℂ B).comp ε.toLinearMap
  have hp (x : B) : π x = x - algebraMap ℂ B (ε x) := rfl
  have h0 (x : B) (hx : x ∈ m) : π x = x := by
    rw [hp,show ε x = 0 from hx,map_zero,sub_zero]
  have hm (x : B) : π x ∈ m := by
    change ε (π x) = 0
    rw [hp,map_sub,ε.commutes,Algebra.algebraMap_self_apply,sub_self]
  intro x hx
  change x ∈ U
  by_contra hn
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_ne_zero ℂ
    (show U.mkQ x ≠ 0 from fun e ↦ hn ((Submodule.Quotient.mk_eq_zero _).mp e))
  let g := d.comp U.mkQ
  have hg (y : B) (hy : y ∈ U) : g y = 0 :=
    (congrArg d (show U.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy)).trans (map_zero d)
  have hl (y z : B) : (g.comp π) (y*z) = ε y * (g.comp π) z + ε z * (g.comp π) y := by
    have he : π (y*z) = ε y • π z + ε z • π y + π y * π z := by
      simp only [hp,map_mul,Algebra.smul_def]
      ring
    have hmem : π y * π z ∈ U := (le_sup_right : m * m ≤ I ⊔ m * m)
      (Ideal.mul_mem_mul (hm y) (hm z))
    rw [LinearMap.comp_apply,he,map_add,hg _ hmem,add_zero,map_add,map_smul,map_smul]
    rfl
  have hi' (y : B) (hy : y ∈ I) : (g.comp π) y = 0 := by
    rw [LinearMap.comp_apply,h0 _ (hi hy)]
    exact hg _ ((le_sup_left : I ≤ I ⊔ m * m) hy)
  have e := LinearMap.congr_fun (ht _ hl hi') x
  rw [LinearMap.comp_apply,h0 _ hx] at e
  exact hd e

end CompactQuotient
end ABPTV
end ClassicalFPP
