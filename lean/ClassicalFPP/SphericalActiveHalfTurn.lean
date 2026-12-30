import ClassicalFPP.SphericalActiveScalarUnits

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


theorem twice_rotation (i j : I) :
    (2 : ℂ) • planeRotation T i j = blockUnit T i j - blockUnit T j i :=
  smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _

theorem planeRotation_pair (i j : I) (h : i ≠ j) :
    ⁅planeRotation T i j,axis T i + axis T j⁆ = 0 := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← smul_lie,twice_rotation,← blockUnit_self,← blockUnit_self]
  simp [sub_lie,lie_add,blockUnit_bracket,h,h.symm]

theorem planeRotation_fixed {i j a : I} (ha : a ≠ i) (hb : a ≠ j) :
    ⁅planeRotation T i j,axis T a⁆ = 0 := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← smul_lie,twice_rotation,← blockUnit_self]
  simp [sub_lie,blockUnit_bracket,ha,hb,ha.symm,hb.symm]

theorem planeRotation_first (i j : I) (h : i ≠ j) :
    ⁅planeRotation T i j,axis T i - axis T j⁆ =
      -(blockUnit T i j + blockUnit T j i) := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← smul_lie,twice_rotation,← blockUnit_self,← blockUnit_self,two_smul]
  simp only [sub_lie,lie_sub,blockUnit_bracket,h,h.symm,if_true,if_false,
    not_false_eq_true,eq_self_iff_true]
  abel

/-- The square of the infinitesimal rotation is minus the identity
on the difference of the two projections. -/
theorem planeRotation_square (i j : I) (h : i ≠ j) :
    ⁅planeRotation T i j,⁅planeRotation T i j,axis T i - axis T j⁆⁆ =
      -(axis T i - axis T j) := by
  rw [planeRotation_first i j h]
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← smul_lie,twice_rotation,← blockUnit_self,← blockUnit_self,two_smul,lie_neg]
  simp only [sub_lie,lie_add,blockUnit_bracket,h,h.symm,if_true,if_false,
    not_false_eq_true,eq_self_iff_true]
  abel

/-- A half-turn interchanges the two individual projections. -/
theorem swap_of_half_turn (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (i j : I)
    (hp : e (axis T i + axis T j) = axis T i + axis T j)
    (hd : e (axis T i - axis T j) = -(axis T i - axis T j))
    (hf : ∀ a, a ≠ i → a ≠ j → e (axis T a) = axis T a) (a : I) :
    e (axis T (Equiv.swap i j a)) = axis T a := by
  rw [map_add] at hp
  rw [map_sub] at hd
  by_cases ha : a = i
  · subst a
    rw [Equiv.swap_apply_left]
    apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    dsimp only
    rw [two_smul,two_smul]
    calc
      _ = (e (axis T i) + e (axis T j)) - (e (axis T i) - e (axis T j)) := by abel
      _ = _ := by rw [hp,hd]; abel
  by_cases hb : a = j
  · subst a
    rw [Equiv.swap_apply_right]
    apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    dsimp only
    rw [two_smul,two_smul]
    calc
      _ = (e (axis T i) + e (axis T j)) + (e (axis T i) - e (axis T j)) := by abel
      _ = _ := by rw [hp,hd]; abel
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,hf _ ha hb]
end ClassicalFPP.SectionNine.ActiveBlock
