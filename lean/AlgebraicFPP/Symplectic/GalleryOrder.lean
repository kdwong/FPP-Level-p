import SharedGK.Modules.Basic
import Init

/-! Change of a predicate on a finite interval. -/
set_option autoImplicit false
namespace ClassicalFPP

/-- If a predicate holds at one index and fails at a later index, it
is lost at a pair of consecutive indices between them. -/
theorem exists_adjacent_loss {n : Nat} (P : Fin (n + 1) → Prop)
    (i j : Fin (n + 1)) (hij : i ≤ j) (hi : P i) (hj : ¬ P j) :
    ∃ k : Fin n, i ≤ k.castSucc ∧ k.succ ≤ j ∧ P k.castSucc ∧ ¬ P k.succ := by
  generalize h : j.val = r
  induction r generalizing j with
  | zero =>
    have he : i = j := Fin.ext (by omega)
    exact (hj (he ▸ hi)).elim
  | succ r ih =>
    have hlt : i.val < j.val := by
      have hne : i ≠ j := fun he ↦ hj (he ▸ hi)
      omega
    let k : Fin n := ⟨r, by omega⟩
    have he : k.succ = j := Fin.ext h.symm
    have hk : i ≤ k.castSucc := by
      change i.val ≤ r
      omega
    by_cases hp : P k.castSucc
    · exact ⟨k, hk, he.le, hp, fun h' ↦ hj (he ▸ h')⟩
    · obtain ⟨l, hl, hl', h₁, h₂⟩ := ih k.castSucc hk hp rfl
      change l.succ.val ≤ r at hl'
      exact ⟨l, hl, show l.succ.val ≤ j.val by omega, h₁, h₂⟩

end ClassicalFPP
