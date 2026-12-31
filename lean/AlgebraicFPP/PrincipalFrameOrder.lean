import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenLineRows
import AlgebraicFPP.SpinRetainedRanks
import Mathlib.GroupTheory.Perm.Sign
import AlgebraicFPP.SpinZeroDimensions

/-! Orientation of the longer row, including rows of equal length. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 640000

namespace ClassicalFPP.SectionSeven
open Axes



namespace Axes.RealFrame

variable {L R : Type} {n c : ℕ} (f : RealFrame L R n c)

/-- Reorder only the longer row, keeping the same choice of short side. -/
def reorder (p : Equiv.Perm (Fin n)) : RealFrame L R n c := match f with
  | .first u v => .first (p.trans u) v
  | .second u v => .second (p.trans u) v

theorem reorder_short {s t : Prop} (h : ShortSide f s t) (p : Equiv.Perm (Fin n)) :
    ShortSide (f.reorder p) s t := by
  cases f <;> exact h

theorem orientation_perm (hn : 1 < n) (z : ℤˣ) :
    ∃ p : Equiv.Perm (Fin n), Equiv.Perm.sign p = z := by
  rcases Int.units_eq_one_or z with rfl|rfl
  · exact ⟨1,map_one _⟩
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,hn⟩
    have hij : i ≠ j := fun he ↦ zero_ne_one (congrArg Fin.val he)
    exact ⟨Equiv.swap i j,Equiv.Perm.sign_swap hij⟩

include f in
theorem frame_size [Fintype L] [Fintype R] (h : 2 < Fintype.card (L ⊕ R)) :
    2 < n+c := by simpa only [← Fintype.card_congr f.axis, Fintype.card_sum,
      Fintype.card_fin] using h
end Axes.RealFrame

#print axioms Axes.RealFrame.orientation_perm
end ClassicalFPP.SectionSeven
