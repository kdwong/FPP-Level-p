import ClassicalFPP.SectionSixColumnChange

/-! Extension of each signed constituent through the complete terminal rows. -/

noncomputable section
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix

variable {a b s ε δ : ℕ} {α : Weight a} {β : Weight b}

/-- Replace the final s coordinates, leaving every exterior entry fixed. -/
def extendRow (α : Weight a) (hs : s ≤ a) (w : Fin s → ℤ) (j : Fin a) : ℤ :=
  if h : a - s ≤ j.val then w ⟨j.val - (a - s), by omega⟩ else α j

theorem extendRow_tail (hs : s ≤ a) (w : Fin s → ℤ) (j : Fin s) :
    extendRow α hs w (tailIndex hs j) = w j := by
  unfold extendRow
  rw [dif_pos (show a - s ≤ (tailIndex hs j).val from Nat.le_add_right _ _)]
  exact congrArg w (Fin.ext (Nat.add_sub_cancel_left _ _))

private theorem extendRow_shift (hs : s ≤ a) (i : Fin s) (z : ℤ) :
    extendRow α hs (fun j ↦ (tailWeight α hs j : ℤ) + if j = i then z else 0) =
      fun j ↦ (α j : ℤ) + if j = tailIndex hs i then z else 0 := by
  funext j
  by_cases h : a - s ≤ j.val
  · let k : Fin s := ⟨j.val - (a - s), by omega⟩
    have hj : j = tailIndex hs k := Fin.ext (Nat.add_sub_of_le h).symm
    have hinj : Function.Injective (tailIndex hs) := by
      intro u v he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    rw [hj, extendRow_tail]
    simp only [hinj.eq_iff]
    rfl
  · have ne : j ≠ tailIndex hs i := by
      rintro rfl
      exact h (Nat.le_add_right _ _)
    simp only [extendRow, dif_neg h, if_neg ne, add_zero]

theorem RaiseTail.extend {hs : s ≤ a} {w : Fin s → ℤ}
    (hw : RaiseTail ε (tailWeight α hs) w)
    (hα : Antitone α) (hv : zeroLength α ≤ s) :
    RaiseTail ε α (extendRow α hs w) := by
  have hz := zeroLength_tailWeight hα hs hv
  rcases hw with ⟨i, hi, he, hsign⟩ | ⟨he, ht, rfl⟩
  · refine Or.inl ⟨tailIndex hs i, ?_, he, ?_⟩
    · change a - s + i.val = _
      omega
    rcases hsign with rfl | ⟨hp, hend, rfl⟩
    · exact Or.inl (extendRow_shift hs i 1)
    · exact Or.inr ⟨hp, by change a - s + i.val + 1 = a; omega, extendRow_shift hs i (-1)⟩
  · refine Or.inr ⟨he, hz.symm.trans ht, ?_⟩
    funext j
    by_cases h : a - s ≤ j.val
    · let k : Fin s := ⟨j.val - (a - s), by omega⟩
      have hj : j = tailIndex hs k := Fin.ext (Nat.add_sub_of_le h).symm
      rw [hj, extendRow_tail]
      rfl
    · exact dif_neg h

theorem LowerOne.extend {hs : s ≤ a} {w : Fin s → ℤ}
    (hw : LowerOne (tailWeight α hs) w)
    (hα : Antitone α) (hv : zeroLength α ≤ s) :
    LowerOne α (extendRow α hs w) := by
  obtain ⟨i, hi, he, rfl⟩ := hw
  have hz := zeroLength_tailWeight hα hs hv
  refine ⟨tailIndex hs i, ?_, he, extendRow_shift hs i (-1)⟩
  change a - s + i.val + 1 = _
  omega

namespace IntegralDatum.Column

variable {R : IntegralDatum} {I : Finset (Fin R.f)} (T : R.Column I)

/-- The vector rule on the two retained rows implies the ambient rule,
including the unchanged constituent of an odd vector representation. -/
theorem extend_neighbors {w : Fin (zeroLength α) → ℤ}
    {w' : Fin (retainedRank β (zeroLength α) ε δ) → ℤ}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hw : T.Weights (tailWeight α (SectionFive.zeroLength_le α))
      (smallRow β (zeroLength α) ε δ) ε δ w w') :
    VectorNeighbor ε α (extendRow α (SectionFive.zeroLength_le α) w) ∧
    VectorNeighbor δ β (extendRow β (retained_le β (zeroLength α) ε δ) w') := by
  apply T.vector_neighbors hα hβ
  refine ⟨hw.1.extend hα le_rfl, ?_⟩
  have hs := (retainedRank_bounds hβ hdim).1
  have h := hw.2
  cases he : T.op with
  | contract => rw [he] at h; exact LowerOne.extend h hβ hs
  | insert => rw [he] at h; exact RaiseTail.extend h hβ hs

end IntegralDatum.Column
end ClassicalFPP.SectionSix
