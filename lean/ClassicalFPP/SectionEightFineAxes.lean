import ClassicalFPP.SectionEightUnitarySites
import ClassicalFPP.PairedLevelUnits

/-! An isotropic half of the defining space adapted to the signs of the contents. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
variable {n : ℕ} (S : Sites (Fin n))
local notation "J" => Fin n ⊕ Fin n
local notation "opp" => opposite (n := n)
namespace Sites

def fineAxis (i : Fin n) : J := if 0 ≤ S.val i then .inl i else .inr i

def fineSign : J → ℂ := diagonalEntries (fun i ↦ (S.orientation i : ℂ))

def fineEigen : J → ℂ := diagonalEntries (fun i ↦ (S.signedContent i : ℂ))

theorem fineAxis_injective : Function.Injective S.fineAxis := by
  intro i j h
  have he (k) : Sum.elim id id (S.fineAxis k) = k := by unfold fineAxis; split <;> rfl
  exact (he i).symm.trans ((congrArg (Sum.elim id id) h).trans (he j))

theorem fineAxis_sign (i : Fin n) : S.fineSign (S.fineAxis i) = 1 := by
  by_cases h : 0 ≤ S.val i <;> simp [fineSign,fineAxis,orientation,h,diagonalEntries]

theorem fineAxis_eigen (i : Fin n) : S.fineEigen (S.fineAxis i) = (S.content i : ℂ) := by
  by_cases h : 0 ≤ S.val i <;>
    simp [fineAxis,h,fineEigen,signedContent,orientation,diagonalEntries]

theorem fineAxis_cases (b : J) :
    (∃ i, b = S.fineAxis i) ∨ (∃ i, b = opposite (S.fineAxis i)) := by
  rcases b with i|i <;> by_cases h : 0 ≤ S.val i
  · exact Or.inl ⟨i,by rw [fineAxis,if_pos h]⟩
  · exact Or.inr ⟨i,by rw [fineAxis,if_neg h];rfl⟩
  · exact Or.inr ⟨i,by rw [fineAxis,if_pos h];rfl⟩
  exact Or.inl ⟨i,by rw [fineAxis,if_neg h]⟩

theorem fineSign_opposite (b : J) : S.fineSign (opposite b) = -S.fineSign b :=
  entries_opposite _ _

theorem fineEigen_opposite (b : J) : S.fineEigen (opposite b) = -S.fineEigen b :=
  entries_opposite _ _

theorem fineLevel : PairedLevel (opp) Set.univ S.fineSign 1 S.fineAxis where
  involutive := opposite_twice
  odd := S.fineSign_opposite
  nonzero := one_ne_zero
  injective := S.fineAxis_injective
  image b := by
    constructor
    · rintro ⟨i,rfl⟩
      exact S.fineAxis_sign i
    intro h
    rcases S.fineAxis_cases b with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨i,rfl⟩
    rw [S.fineSign_opposite,S.fineAxis_sign] at h
    norm_num at h
  support b := by
    simp only [Set.mem_univ,true_iff]
    rcases S.fineAxis_cases b with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl (S.fineAxis_sign _)
    exact Or.inr (by rw [S.fineSign_opposite,S.fineAxis_sign])

end Sites

end ClassicalFPP.SectionEight
