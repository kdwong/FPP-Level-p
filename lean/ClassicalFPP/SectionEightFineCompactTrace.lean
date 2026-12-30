import ClassicalFPP.SectionEightFineRowOrder
import ClassicalFPP.SectionEightEqualTrace
import AlgebraicFPP.Symplectic.RowTraceWeights

/-! The compact half-sum on the two ordered rows of the signed content grading. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionEight
variable {n : ℕ} (S : Sites (Fin n))
open SectionFour SectionFive
local notation "p₁" => Finset.card (contentLevelIndexSet (Sites.orientation S) 1)
local notation "q₁" => Finset.card (contentLevelIndexSet (Sites.orientation S) (-1))
local notation "t₁" => contentLevelIndex (Sites.orientation S) 1
local notation "b₁" => contentNegativeLevelIndex (Sites.orientation S) 1
local notation "I₁" => Fin p₁ ⊕ Fin q₁
namespace Sites
local notation "α₁" => Sites.upperRow S
local notation "β₁" => Sites.lowerRow S
local notation "r₁" => Sites.fineRows S
local notation "c₁" => Rows.labels (α₁) (β₁)
open SymplecticSum SectionSix
local notation "d₁" => Sites.signedContent S
local notation "s₁" => Sites.orientation S
local notation "u₁" => ((c₁) ∘ Sum.inl)
local notation "v₁" => ((c₁) ∘ Sum.inr)

def fineCompactTrace (i : Fin n) : ℂ :=
  ∑ j, if (d₁) j = (d₁) i then compactEntry i j else 0

theorem fineCompactTrace_upper (ho : StrictAnti S.val) (i : Fin p₁) :
    S.fineCompactTrace ((t₁) i) = 2 * ((p₁ : ℂ) - i.val) - traceEntry (u₁) i := by
  rw [fineCompactTrace,← Equiv.sum_comp (r₁),Fintype.sum_sum_type,
    ← compactEntry_trace (S.fine_upper_order ho) i]
  have hz : ∀ j : Fin q₁, (d₁) ((b₁) j) ≠ (d₁) ((t₁) i) := S.different_rows i
  simp only [fineRows_upper,fineRows_lower,hz,if_false,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp only [S.fine_upper,compactEntry_order (t₁).strictMono,Function.comp_apply,
    S.fine_labels ((t₁) i),fineRows_upper,sub_left_inj,add_left_inj]

theorem fineCompactTrace_lower (ho : StrictAnti S.val) (i : Fin q₁) :
    -S.fineCompactTrace ((b₁) i) = 2 * ((q₁ : ℂ) - i.val) - traceEntry (v₁) i := by
  rw [fineCompactTrace,← Equiv.sum_comp (r₁),Fintype.sum_sum_type,
    ← compactEntry_trace (S.fine_lower_order ho) i]
  have hz : ∀ j : Fin p₁, (d₁) ((t₁) j) ≠ (d₁) ((b₁) i) := fun j ↦ (S.different_rows j i).symm
  simp only [fineRows_upper,fineRows_lower,hz,if_false,Finset.sum_const_zero,zero_add]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [S.fine_lower,neg_inj,compactEntry_reverse S.lower_order,Function.comp_apply,
    S.fine_labels ((b₁) i),fineRows_lower,sub_left_inj,add_left_inj]
  split <;> simp

/-- In oriented coordinates each compact row contributes its own trace.
The other summands of the orthogonal radical are accounted for separately. -/
theorem fineCompactTrace_eq (ho : StrictAnti S.val) (i : I₁) :
    ((s₁) ((r₁) i) : ℂ) * S.fineCompactTrace ((r₁) i) =
      2 * (Sum.elim (fun t : Fin p₁ ↦ (p₁ : ℂ) - t.val)
        (fun t : Fin q₁ ↦ (q₁ : ℂ) - t.val) i) - Contents.rowTrace (c₁) i := by
  cases i with
  | inl j =>
    rw [fineRows_upper,contentLevelIndex_level S.orientation 1,Complex.ofReal_one,one_mul]
    exact S.fineCompactTrace_upper ho j
  | inr j =>
    rw [fineRows_lower,contentNegativeLevelIndex_level S.orientation 1,
      Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
    exact S.fineCompactTrace_lower ho j

end Sites

end ClassicalFPP.SectionEight
