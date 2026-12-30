import ClassicalFPP.SphericalActiveHalfTurn

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

theorem planeRotation_swap_pair (i j : I) (hij : i ≠ j) (a : I) :
    ⁅planeRotation T i j,axis T a + axis T (Equiv.swap i j a)⁆ = 0 := by
  by_cases hi : a = i
  · subst a
    rw [Equiv.swap_apply_left,planeRotation_pair _ _ hij]
  by_cases hj : a = j
  · subst a
    rw [Equiv.swap_apply_right,add_comm (axis T j) (axis T i),planeRotation_pair _ _ hij]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,lie_add,planeRotation_fixed hi hj,add_zero]

theorem planeRotation_swap_square (i j : I) (hij : i ≠ j) (a : I) :
    ⁅planeRotation T i j,⁅planeRotation T i j,axis T a - axis T (Equiv.swap i j a)⁆⁆ =
      -(axis T a - axis T (Equiv.swap i j a)) := by
  by_cases hi : a = i
  · subst a
    rw [Equiv.swap_apply_left,planeRotation_square _ _ hij]
  by_cases hj : a = j
  · subst a
    rw [Equiv.swap_apply_right,← neg_sub (axis T i) (axis T j),lie_neg,lie_neg,
      planeRotation_square _ _ hij]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_self,lie_zero,lie_zero,neg_zero]

end ClassicalFPP.SectionNine.ActiveBlock
