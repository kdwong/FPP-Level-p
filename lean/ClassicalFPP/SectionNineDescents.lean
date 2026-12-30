import ClassicalFPP.SectionNineOrdering

/-! Adjacent descents and their two elementary relations. -/
noncomputable section
namespace ClassicalFPP.SectionNine
namespace Descent
set_option autoImplicit false
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

abbrev exchange (σ : S) (i : Fin n) := (adjacent i).trans σ
abbrev Falls (σ : S) (i : Fin n) := σ i.succ < σ i.castSucc
abbrev order (σ : S) := toLex (fun a : I ↦ σ a)

theorem decreases {σ : S} {i : Fin n} (h : Falls σ i) :
    order (exchange σ i) < order σ := by
  refine ⟨i.castSucc,?_,?_⟩
  · intro j hj
    change σ (Equiv.swap i.castSucc i.succ j) = σ j
    rw [Equiv.swap_apply_of_ne_of_ne hj.ne (hj.trans Fin.castSucc_lt_succ).ne]
  · change σ (Equiv.swap i.castSucc i.succ i.castSucc) < σ i.castSucc
    rw [Equiv.swap_apply_left]
    exact h

private theorem naturality (e : S) (a b k : I) :
    e (Equiv.swap a b k) = Equiv.swap (e a) (e b) (e k) := by
  simp only [Equiv.swap_apply_def,e.injective.eq_iff]
  split_ifs <;> rfl

variable {i j : Fin n}

theorem disjoint (h : i.succ < j.castSucc) :
    adjacent i j.castSucc = j.castSucc ∧ adjacent i j.succ = j.succ ∧
    adjacent j i.castSucc = i.castSucc ∧ adjacent j i.succ = i.succ := by
  have a : i.castSucc < j.castSucc := Fin.castSucc_lt_succ.trans h
  have b : i.succ < j.succ := h.trans Fin.castSucc_lt_succ
  have c : i.castSucc < j.succ := a.trans Fin.castSucc_lt_succ
  exact ⟨Equiv.swap_apply_of_ne_of_ne a.ne' h.ne',Equiv.swap_apply_of_ne_of_ne c.ne' b.ne',
    Equiv.swap_apply_of_ne_of_ne a.ne c.ne,Equiv.swap_apply_of_ne_of_ne h.ne b.ne⟩

theorem disjoint_commute (h : i.succ < j.castSucc) (k : I) :
    adjacent i (adjacent j k) = adjacent j (adjacent i k) := by
  obtain ⟨h₁,h₂,_⟩ := disjoint h
  exact (naturality (adjacent i) j.castSucc j.succ k).trans (by rw [h₁,h₂])

theorem overlap (h : i.succ = j.castSucc) :
    adjacent i j.succ = j.succ ∧ adjacent j i.castSucc = i.castSucc ∧
    adjacent i j.castSucc = i.castSucc ∧ adjacent j i.succ = j.succ := by
  have a : i.castSucc < j.castSucc := by rw [← h]; exact Fin.castSucc_lt_succ
  have b : i.succ < j.succ := by rw [h]; exact Fin.castSucc_lt_succ
  have c : i.castSucc < j.succ := a.trans Fin.castSucc_lt_succ
  refine ⟨Equiv.swap_apply_of_ne_of_ne c.ne' b.ne',Equiv.swap_apply_of_ne_of_ne a.ne c.ne,?_,?_⟩
  · rw [← h]
    exact Equiv.swap_apply_right _ _
  rw [h]
  exact Equiv.swap_apply_left _ _

theorem overlapping_braid (h : i.succ = j.castSucc) (k : I) :
    adjacent i (adjacent j (adjacent i k)) = adjacent j (adjacent i (adjacent j k)) := by
  obtain ⟨hr,hl,ha,hb⟩ := overlap h
  refine (naturality (adjacent i) j.castSucc j.succ (adjacent i k)).trans ?_
  rw [ha,hr,adjacent_involutive i k]
  symm
  refine (naturality (adjacent j) i.castSucc i.succ (adjacent j k)).trans ?_
  rw [hl,hb,adjacent_involutive j k]

theorem overlap_descents {σ : S} (h : i.succ = j.castSucc)
    (hi : Falls σ i) (hj : Falls σ j) :
    Falls (exchange σ i) j ∧ Falls (exchange (exchange σ i) j) i ∧
    Falls (exchange σ j) i ∧ Falls (exchange (exchange σ j) i) j := by
  obtain ⟨hr,hl,ha,hb⟩ := overlap h
  have h₀ : σ j.succ < σ i.castSucc := hj.trans (by rw [← h]; exact hi)
  simp only [Falls,exchange,Equiv.trans_apply,hr,hl,ha,hb]
  simp only [adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact ⟨h₀, by rw [h]; exact hj,h₀,by rw [← h]; exact hi⟩

end Descent
end ClassicalFPP.SectionNine
