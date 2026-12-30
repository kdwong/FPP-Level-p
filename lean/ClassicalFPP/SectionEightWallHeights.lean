import SharedGK.Modules.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Positivity

/-! The two types of wall of a signed chamber. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
set_option autoImplicit false
set_option maxHeartbeats 490000

variable {r : ℕ}
local notation "I" => Fin (r+1)

/-- Merge the heights of the $i$th and $(i+1)$st planes. -/
def mergePlane (i : Fin r) (j : I) : I :=
  if j = i.castSucc then i.succ else j

def exchangeHeight (i : Fin r) (j : I) : ℝ := ((r+1-(mergePlane i j).val : ℕ) : ℝ)

/-- The last plane belongs to the height-zero subspace. -/
def terminalHeight (j : I) : ℝ := ((r-j.val : ℕ) : ℝ)

theorem exchangeHeight_pos (i : Fin r) (j : I) : 0 < exchangeHeight i j := by
  unfold exchangeHeight
  exact_mod_cast Nat.sub_pos_of_lt (mergePlane i j).isLt

theorem exchangeHeight_eq_iff (i : Fin r) (j k : I) :
    exchangeHeight i j = exchangeHeight i k ↔ mergePlane i j = mergePlane i k := by
  constructor
  · intro h
    unfold exchangeHeight at h
    have he : r+1-(mergePlane i j).val = r+1-(mergePlane i k).val := by exact_mod_cast h
    apply Fin.ext
    omega
  intro h
  unfold exchangeHeight
  rw [h]

theorem exchangeHeight_equal (i : Fin r) :
    exchangeHeight i i.castSucc = exchangeHeight i i.succ := by
  rw [exchangeHeight_eq_iff]
  simp [mergePlane]

theorem terminalHeight_nonneg (j : I) : 0 ≤ terminalHeight j := by
  unfold terminalHeight
  positivity

theorem terminalHeight_injective : Function.Injective (terminalHeight (r := r)) := by
  intro j k h
  unfold terminalHeight at h
  have he : r-j.val = r-k.val := by exact_mod_cast h
  apply Fin.ext
  omega

theorem terminalHeight_zero (j : I) : terminalHeight j = 0 ↔ j = Fin.last r := by
  have h : terminalHeight (Fin.last r) = 0 := by simp [terminalHeight]
  rw [← h,terminalHeight_injective.eq_iff]

theorem constant_on_exchange {V : Type*} (i : Fin r) (y : I → V) (h : y i.castSucc = y i.succ)
    (j k : I) (he : exchangeHeight i j = exchangeHeight i k) : y j = y k := by
  have hy (m : I) : y (mergePlane i m) = y m := by
    unfold mergePlane
    split
    · rename_i hm
      rw [hm,h]
    rfl
  rw [← hy j,← hy k,(exchangeHeight_eq_iff i j k).mp he]

end ClassicalFPP.SectionEight
