import AlgebraicFPP.PieriHighestForm

/-! Equality of the diagonal coefficients along a constant segment of a row. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
variable (q : PositiveForm W) (x : V)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
local notation "c" => fun i j ↦ g.adjoint q (b i j)

variable {b g q x} {M M' : Module.End ℂ V} {N N' : Module.End ℂ W} {a d : I}

theorem diagonalWeight_target
    (h : Coefficient (reverseAdjoint b g q) N M a d)
    (h' : Coefficient (reverseAdjoint b g q) N' M' d a)
    (hn : IsAdjoint q N N') (hm : M x = 0) (hm' : M' x = 0)
    (v : I) (hv : v ≠ a) (hv' : v ≠ d) :
    diagonalWeight b g q x a v = diagonalWeight b g q x d v := by
  have he : N ((c) d v x) = (c) a v x := by
    have e := h v d x
    rw [hm,map_zero,if_neg hv,if_pos rfl,add_zero] at e
    exact sub_eq_zero.mp e.symm
  have he' : N' ((c) a v x) = (c) d v x := by
    have e := h' v a x
    rw [hm',map_zero,if_neg hv',if_pos rfl,add_zero] at e
    exact sub_eq_zero.mp e.symm
  have e := hn ((c) d v x) ((c) a v x)
  rw [he,he'] at e
  unfold diagonalWeight
  rw [e]

theorem diagonalWeight_source
    (h : Coefficient (reverseAdjoint b g q) N M a d)
    (h' : Coefficient (reverseAdjoint b g q) N' M' d a)
    (hn : IsAdjoint q N N') (hm : M x = 0) (hm' : M' x = 0)
    (u : I) (hu : u ≠ a) (hu' : u ≠ d) :
    diagonalWeight b g q x u a = diagonalWeight b g q x u d := by
  have he : N ((c) u a x) = -((c) u d x) := by
    have e := h a u x
    rw [hm,map_zero,if_pos rfl,if_neg hu',sub_zero] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have he' : N' ((c) u d x) = -((c) u a x) := by
    have e := h' d u x
    rw [hm',map_zero,if_pos rfl,if_neg hu,sub_zero] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have e := hn ((c) u a x) ((c) u d x)
  rw [he,he',map_neg,LinearMap.neg_apply,map_neg,neg_inj] at e
  unfold diagonalWeight
  rw [e]

end UnitaryPieri

end ClassicalFPP
