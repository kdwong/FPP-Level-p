import ClassicalFPP.SectionEightSplitHeights

/-! The two slots of every plane in the infinitesimal character and the remaining compact slots. -/
noncomputable section
namespace ClassicalFPP.SectionEight
set_option autoImplicit false
variable {n r δ : ℕ} (hd : n = 2*r + δ)

/-- The slots following the paired coordinates. -/
def unpairedSlot (i : Fin δ) : Fin n := ⟨2*r + i.val,by omega⟩

private def residualSlot : Fin r ⊕ (Fin r ⊕ Fin δ) → Fin n
  | .inl j => planeSecond hd j
  | .inr (.inl j) => planeFirst hd j
  | .inr (.inr i) => unpairedSlot hd i

/-- The order lists the entries $x_j+1/2$, then $x_j-1/2$, then the unpaired slot. -/
def residualOrdering : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin n := by
  refine Equiv.ofBijective (residualSlot hd) ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp only [Fintype.card_sum,Fintype.card_fin]; omega⟩
  rintro (j|j|i) (k|k|l) h <;>
    apply_fun Fin.val at h <;>
    simp [residualSlot,planeFirst,planeSecond,unpairedSlot,Fin.ext_iff] at h ⊢ <;> omega

theorem residualOrdering_second (j : Fin r) :
    residualOrdering hd (.inl j) = planeSecond hd j := rfl

theorem residualOrdering_first (j : Fin r) :
    residualOrdering hd (.inr (.inl j)) = planeFirst hd j := rfl

theorem residualOrdering_unpaired (i : Fin δ) :
    residualOrdering hd (.inr (.inr i)) = unpairedSlot hd i := rfl

end ClassicalFPP.SectionEight
