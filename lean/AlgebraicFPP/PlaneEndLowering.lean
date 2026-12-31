import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndClifford

/-! The contracted vector has the same spin representation and
its even circle weight is lower by one. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}


theorem lower_cancel {i j : I} (hi : i ∈ D) (hj : j ∈ D) (s : X) :
    ∑ a ∈ D, (L a (p (rotated (coordinate F) i j a s)) +
      rotated L i j a (p (coordinate F a s))) = 0 := by
  let w := L i (p (coordinate F j s)) + L j (p (coordinate F i s))
  have e (a : I) : L a (p (rotated (coordinate F) i j a s)) +
      rotated L i j a (p (coordinate F a s)) =
      (if a = i then w else 0) - (if a = j then w else 0) := by
    by_cases h : a = i
    · subst a
      by_cases hh : i = j
      · subst j; simp [rotated]
      simp only [rotated,if_true,if_neg hh,sub_zero,w]
    by_cases h' : a = j
    · subst a
      simp only [rotated,if_neg h,if_true,zero_sub,w,
        LinearMap.neg_apply,map_neg]
      abel
    simp [rotated,h,h']
  simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',hi,hj,if_true,sub_self]

theorem Row.lowered (hp : Row F D E K θ q p) (h : Vector D E K θ L) :
    Row F D E K θ (q-1) (lower F D L p) := by
  constructor
  · intro s
    rw [lower_apply,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [h.even a ha,hp.even,map_smul]
    module
  intro i hi j hj hij s
  have e (a) : planeJ F i j (coordinate F a s) =
      coordinate F a (planeJ F i j s) + rotated (coordinate F) i j a s := by
    exact sub_eq_iff_eq_add'.mp (LinearMap.congr_fun (rotate_coordinate F hij a) s)
  rw [lower_apply,lower_apply,map_sum,← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (lower_cancel (F := F) (p := p) (L := L) hi hj s)
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [h.odd i hi j hj hij a ha,hp.odd i hi j hj hij,e,map_add,map_add]
  abel

#print axioms Row.lowered
end ClassicalFPP.SectionSeven.PlaneEnd
