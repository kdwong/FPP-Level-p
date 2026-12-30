import ClassicalFPP.SectionEightFineLabels
import ClassicalFPP.SectionEightContract
import ClassicalFPP.PairedGradeCount
import AlgebraicFPP.Symplectic.RowTraceWeights

/-! The orthogonal radical omits the double root. The same trace formula holds at a single zero site. -/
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

theorem signed_radical (i : Fin n) :
    ((s₁) i : ℂ) * doubleRadical (d₁) i = levelTrace (d₁) (S.content i) := by
  rcases (S.nonnegative i).eq_or_lt with h|h
  · have he : (d₁) i = 0 := by simp [signedContent,← h]
    have hz : Finset.univ.filter (fun j ↦ |(d₁) j| = 0) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,S.abs_signed,Finset.mem_singleton]
      exact ⟨fun hj ↦ S.injective (((S.content_zero_iff j).mp hj).trans
        ((S.content_zero_iff i).mp h.symm).symm),fun e ↦ e.symm ▸ h.symm⟩
    have hl : Finset.univ.filter (fun j ↦ |(d₁) j| < 0) = ∅ := by ext; simp
    rw [← h,levelTrace,hz,hl,doubleRadical]
    simp [he,gradeSign_neg]
  rcases S.orientation_sign i with he | he
  · have hr : (d₁) i = S.content i := by simp [signedContent,he]
    rw [doubleRadical_positive _ i h hr,he,Complex.ofReal_one,one_mul]
  have hr : (d₁) i = -S.content i := by simp [signedContent,he]
  rw [doubleRadical_negative _ i h hr,he,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_mul,neg_neg]

theorem full_trace (i : I₁) :
    traceEntry (c₁) i = levelTrace (d₁) (S.content ((r₁) i)) + 2 := by
  have hl : lower (c₁) ((c₁) i) =
      (Finset.univ.filter (fun j ↦ |(d₁) j| < S.content ((r₁) i))).card := by
    unfold lower
    refine Finset.card_bij (fun j _ ↦ (r₁) j) ?_ (fun _ _ _ _ h ↦ (r₁).injective h) ?_
    · intro j hj
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,S.abs_signed,
        S.fine_labels ((r₁) i),sub_lt_sub_iff_right,add_lt_add_iff_right] using hj
    intro j hj
    obtain ⟨u,rfl⟩ := (r₁).surjective j
    exact ⟨u,by simpa [S.fine_labels ((r₁) i),S.abs_signed] using hj,rfl⟩
  have he : equal (c₁) ((c₁) i) =
      (Finset.univ.filter (fun j ↦ |(d₁) j| = S.content ((r₁) i))).card := by
    unfold equal
    refine Finset.card_bij (fun j _ ↦ (r₁) j) ?_ (fun _ _ _ _ h ↦ (r₁).injective h) ?_
    · intro j hj
      simpa [S.fine_labels ((r₁) i),S.abs_signed] using hj
    intro j hj
    obtain ⟨u,rfl⟩ := (r₁).surjective j
    exact ⟨u,by simpa [S.fine_labels ((r₁) i),S.abs_signed] using hj,rfl⟩
  rw [traceEntry_count,hl,he,levelTrace]
  ring

end Sites

end ClassicalFPP.SectionEight
