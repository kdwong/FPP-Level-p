import SharedGK.Modules.Basic
import ClassicalFPP.UnitaryBlockData

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} {d : UnitaryBlockDatum p q}

/-- Adjoining the origin to an increasing fundamental chain whose first
content is at most one preserves the bound on successive differences. -/
theorem attach_origin (hf : d.IsFundamental)
    (hfirst : (d.block ⟨0,hf.1⟩).content ≤ 1) :
    ∃ c : Fin (d.length + 1) → ℝ, c 0 = 0 ∧
      (∀ i, c i = 0 ∨ ∃ k, c i = (d.block k).content) ∧
      (∀ k, ∃ i, c i = (d.block k).content) ∧
      ∀ i : Fin d.length, c i.succ - c i.castSucc ≤ 1 := by
  let c : Fin (d.length + 1) → ℝ :=
    fun i ↦ if hi : i.val = 0 then 0 else (d.block ⟨i.val - 1,by omega⟩).content
  have hs (k : Fin d.length) : c k.succ = (d.block k).content := by
    simp [c]
  refine ⟨c,by simp [c],?_,fun k ↦ ⟨k.succ,hs k⟩,?_⟩
  · intro i
    unfold c
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,rfl⟩
  · intro i
    rw [hs]
    by_cases hi : i.val = 0
    · have he : i = ⟨0,hf.1⟩ := Fin.ext hi
      subst i
      simpa [c] using hfirst
    · have hpred : c i.castSucc = (d.block ⟨i.val - 1,by omega⟩).content := by
        simp only [c, Fin.val_castSucc, dif_neg hi]
      rw [hpred]
      exact hf.2 _ _ (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi))

end ClassicalFPP.UnitaryBlockDatum
