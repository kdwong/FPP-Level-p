import SharedGK.Modules.Basic
import AlgebraicFPP.SphereFrame

/-! Invariance of the compact Casimir under infinitesimal rotations. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

attribute [local instance 100] LieRing.ofAssociativeRing

namespace OrthogonalFrame

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  (F : OrthogonalFrame ι (End ℂ V))

def symmetricProduct (x y : End ℂ V) := x*y+y*x

theorem symmetricProduct_comm (x y : End ℂ V) : symmetricProduct x y = symmetricProduct y x :=
  add_comm _ _

theorem symmetricProduct_add (x y z : End ℂ V) :
    symmetricProduct x (y+z) = symmetricProduct x y + symmetricProduct x z := by
  unfold symmetricProduct
  noncomm_ring

theorem symmetricProduct_sub (x y z : End ℂ V) :
    symmetricProduct x (y-z) = symmetricProduct x y - symmetricProduct x z := by
  unfold symmetricProduct
  noncomm_ring

theorem symmetricProduct_ite (x y : End ℂ V) (p : Prop) [Decidable p] :
    symmetricProduct x (if p then y else 0) = if p then symmetricProduct x y else 0 := by
  by_cases hp : p <;> simp [symmetricProduct,hp]

theorem lie_product (x y : End ℂ V) : ⁅x,y*y⁆ = symmetricProduct y ⁅x,y⁆ := by
  simp only [LieRing.of_associative_ring_bracket, symmetricProduct]
  noncomm_ring

theorem product_lie (x y : End ℂ V) : ⁅x*x,y⁆ = symmetricProduct x ⁅x,y⁆ := by
  simp only [LieRing.of_associative_ring_bracket, symmetricProduct]
  noncomm_ring

private theorem sum_swap {α : Type} [Fintype α] [dec : DecidableEq α] (i j : α) (U : α → End ℂ V) :
    (∑ k, symmetricProduct (U k)
      ((if i = k then U j else 0) - (if j = k then U i else 0))) = 0 := by
  simp_rw [symmetricProduct_sub, symmetricProduct_ite]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [symmetricProduct_comm,sub_self]

theorem rotation_casimir (i j : Option ι) : ⁅F.J i j,F.casimir⁆ = 0 := by
  let T (k m : Option ι) := symmetricProduct (F.J k m)
    ((if i = k then F.J j m else 0) - (if j = k then F.J i m else 0))
  let U (k m : Option ι) := symmetricProduct (F.J k m)
    ((if i = m then F.J k j else 0) - (if j = m then F.J k i else 0))
  let dec : DecidableEq (Option ι) := fun a b ↦ inferInstance
  have ht (m : Option ι) : (∑ k, T k m) = 0 := sum_swap (dec := dec) i j (fun k ↦ F.J k m)
  have hu (k : Option ι) : (∑ m, U k m) = 0 := sum_swap (dec := dec) i j (F.J k)
  simp only [casimir, lie_smul, lie_sum, lie_product, F.bracket, symmetricProduct_add]
  change -(1/2 : ℂ) • (∑ k, ∑ m, (T k m + U k m)) = 0
  have hku (k : Option ι) : (∑ m, (T k m + U k m)) = ∑ m, T k m := by
    rw [Finset.sum_add_distrib,hu,add_zero]
  simp_rw [hku]
  rw [Finset.sum_comm]
  simp only [ht,Finset.sum_const_zero,smul_zero]

theorem casimir_rotation (i j : Option ι) (v : V) :
    F.actions.omega (F.J i j v) = F.J i j (F.actions.omega v) := by
  have he := F.rotation_casimir i j
  rw [F.casimir_eq] at he
  exact (sub_eq_zero.mp (LinearMap.congr_fun he v)).symm

end OrthogonalFrame
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
