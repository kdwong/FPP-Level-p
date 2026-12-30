import ClassicalFPP.SectionNineParity
import ClassicalFPP.SectionNineDirections

/-! Restriction of a partition of O(N) to the positive orientation
of SO(N). Its first column is replaced by the shorter of the two
complementary columns. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {N n : ℕ} {μ τ : Fin N → ℕ} {i j : Fin N} {odd : Bool}

def length (μ : Fin N → ℕ) := min (column μ 1) (N - column μ 1)

def restrictRow (hn : n ≤ N) (μ : Fin N → ℕ) (k : Fin n) : ℕ :=
  if k.val < length μ then μ (Fin.castLE hn k) else 0

theorem rank_bound (hN : N = n+n+odd.toNat) (μ : Fin N → ℕ) : length μ ≤ n := by
  unfold length
  cases odd <;> simp at hN <;> omega

theorem two_le_length (hm : Admissible N μ) : column μ 2 ≤ length μ := by
  have := hm.2
  have := two_le_one μ
  unfold length
  omega

theorem restrict_anti (hn : n ≤ N) (hm : Antitone μ) : Antitone (restrictRow hn μ) := by
  intro a b hab
  have := hm (show Fin.castLE hn a ≤ Fin.castLE hn b from hab)
  unfold restrictRow
  split_ifs <;> omega

theorem restrict_positive (hn : n ≤ N) (hm : Antitone μ) (a : Fin n) :
    0 < restrictRow hn μ a ↔ a.val < length μ := by
  have ht := below_column hm 1 (Fin.castLE hn a)
  simp only [Fin.val_castLE] at ht
  unfold restrictRow length
  split_ifs <;> omega

theorem restrict_complement (hn : n ≤ N) (hm : Admissible N μ) :
    restrictRow hn (complement μ) = restrictRow hn μ := by
  have hc : length (complement μ) = length μ := by
    unfold length
    rw [hm.complement_column]
    have := hm.2
    omega
  funext k
  unfold restrictRow
  rw [hc]
  split
  · have ht := below_column hm.1 1 (Fin.castLE hn k)
    unfold complement
    simp only [Fin.val_castLE] at *
    unfold length at *
    split_ifs <;> omega
  rfl

theorem restrict_move (hN : N = n+n+odd.toNat) (hn : n ≤ N)
    (hm : Admissible N μ) (h : Block μ i j) (hk : 2 ≤ μ j) :
    ∃ v, Shift odd (restrictRow hn μ) v ∧
      row (restrictRow hn (move μ i j)) = row (restrictRow hn μ) + v := by
  have hj : j.val < length μ :=
    lt_of_lt_of_le ((below_column hm.1 2 j).mpr hk) (two_le_length hm)
  have hi : i.val < length μ := lt_trans h.lt hj
  have hc := rank_bound hN μ
  let a : Fin n := ⟨i.val,by omega⟩
  let b : Fin n := ⟨j.val,by omega⟩
  have he : restrictRow hn μ a = μ i := if_pos hi
  have hf : restrictRow hn μ b = μ j := if_pos hj
  have hab : Block (restrictRow hn μ) a b := by
    refine ⟨restrict_anti hn hm.1,h.lt,by rw [he,hf,h.same],by rw [hf]; omega,?_,?_⟩
    · intro k hka
      rw [he,restrictRow,if_pos (lt_trans (show k.val < i.val from hka) hi)]
      exact h.before _ hka
    intro k hbk
    rw [hf,restrictRow]
    split
    · exact h.after _ hbk
    omega
  refine ⟨_,.diff a b hab.lt hab.before hab.after hab.positive,?_⟩
  rw [← move_eq hab]
  apply congrArg row
  funext k
  have hl : length (move μ i j) = length μ := by unfold length; rw [(h.supports hk).1]
  simp only [restrictRow,hl,move]
  have hia : Fin.castLE hn k = i ↔ k = a := by simp [Fin.ext_iff,a]
  have hjb : Fin.castLE hn k = j ↔ k = b := by simp [Fin.ext_iff,b]
  simp only [hia,hjb]
  by_cases hk : k.val < length μ
  · simp only [if_pos hk]
  have hka : k ≠ a := fun e ↦ hk (by rw [e]; exact hi)
  have hkb : k ≠ b := fun e ↦ hk (by rw [e]; exact hj)
  simp only [if_neg hk,if_neg hka,if_neg hkb]

end TypeBD
end ClassicalFPP.SectionNine
