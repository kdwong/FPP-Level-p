import ClassicalFPP.SectionSevenPolytope

/-! The single-axis and two-axis consequences of the subset bound. -/

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {l : Fin r → ℕ} {z : Fin r → ℤ} {J : Finset (Fin r)}

theorem initialAxes_succ (k : Fin r) :
    initialAxes r (k.val + 1) = insert k (initialAxes r k.val) := by
  ext i
  rw [mem_initialAxes, Finset.mem_insert, mem_initialAxes]
  omega

namespace Polytope
variable (P : Polytope l J z)
include P

/-- Use the chosen axis together with every axis of strictly higher
degree. The latter axes exhaust the prefix preceding the first
occurrence of the chosen degree. -/
theorem axis (hl : Antitone l) (i : Fin r)
    (other : ∀ a, l i < l a → (l a : ℤ) ≤ |z a|) :
    ∃ k : Fin r, l k = l i ∧ |z i| ≤ l i + allowance J (k.val + 1) := by
  let S := Finset.univ.filter fun t ↦ l t ≤ l i
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  let k := S.min' ⟨_, hi⟩
  have hk : k ≤ i := S.min'_le i hi
  have he : l k = l i := (Finset.mem_filter.mp (S.min'_mem _)).2.antisymm (hl hk)
  have full : ∑ a ∈ initialAxes r k.val, (l a : ℤ) ≤ ∑ a ∈ initialAxes r k.val, |z a| := by
    refine Finset.sum_le_sum fun a ha ↦ other a ?_
    by_contra! h
    exact (show a < k from (mem_initialAxes.mp ha)).not_ge
      (S.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hin : i ∉ initialAxes r k.val := by rw [mem_initialAxes]; omega
  have hkn : k ∉ initialAxes r k.val := by simp
  have h := P (insert i (initialAxes r k.val))
  rw [Finset.card_insert_of_notMem hin, initialAxes_card k.isLt.le, initialAxes_succ,
    Finset.sum_insert hin, Finset.sum_insert hkn, he] at h
  exact ⟨k, he, by linarith⟩

theorem pair (i j : Fin r) (hij : i ≠ j)
    (other : ∀ a, a ≠ i → a ≠ j → (l a : ℤ) ≤ |z a|) :
    |z i| + |z j| ≤ (l i : ℤ) + l j + allowance J r := by
  have hi := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have h := P Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin, initialAxes_self] at h
  have le : ∑ a ∈ (Finset.univ.erase i).erase j, (l a : ℤ) ≤
      ∑ a ∈ (Finset.univ.erase i).erase j, |z a| := by
    apply Finset.sum_le_sum
    intro a ha
    exact other a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Finset.mem_erase.mp ha).1
  rw [← Finset.add_sum_erase _ (fun a ↦ |z a|) hi, ← Finset.add_sum_erase _ (fun a ↦ |z a|) hj,
      ← Finset.add_sum_erase _ (fun a ↦ (l a : ℤ)) hi,
      ← Finset.add_sum_erase _ (fun a ↦ (l a : ℤ)) hj] at h
  linarith

omit P in
theorem lowest_axis (U : Polytope l ∅ z) (hl : Antitone l) (i : Fin r)
    (other : ∀ a, l i < l a → (l a : ℤ) ≤ |z a|) : |z i| ≤ l i := by
  obtain ⟨k, _, h⟩ := U.axis hl i other
  simpa using h

omit P in
theorem raised_axis {j : Fin r} (T : Polytope l {j} z) (hl : Antitone l) (i : Fin r)
    (other : ∀ a, l i < l a → (l a : ℤ) ≤ |z a|) :
    |z i| ≤ (l i : ℤ) + if l i ≤ l j then 1 else 0 := by
  obtain ⟨k, hk, h⟩ := T.axis hl i other
  rw [allowance_singleton] at h
  split
  · split at h <;> omega
  rename_i hn
  have hkj : k < j := lt_of_not_ge (fun hjk ↦ hn (hk.symm.trans_le (hl hjk)))
  rw [if_neg (by omega)] at h
  exact h

end Polytope
end ClassicalFPP.SectionSeven
