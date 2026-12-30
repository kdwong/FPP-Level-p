import ClassicalFPP.SectionEightFineCompactTrace
import ClassicalFPP.SectionEightFineRadical

/-! Comparison of the oriented lowest weight and the centre of each content space with the integral rows. -/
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
variable (k : Fin n)
open SymplecticSum SectionSix
local notation "d₁" => Sites.signedContent S
local notation "s₁" => Sites.orientation S

local notation "T₁" => (fun i ↦ (2 : ℂ) * Sum.elim (fun t : Fin p₁ ↦ (p₁ : ℂ) - Fin.val t)
  (fun t : Fin q₁ ↦ (q₁ : ℂ) - Fin.val t) i)
local notation "D₁" => (fun i ↦ Sum.elim (fun t ↦ ((α₁) t : ℂ)) (fun t ↦ ((β₁) t : ℂ)) i)

theorem fine_site_complex (i : I₁) :
    (D₁) i + (T₁) i = (S.radius ((r₁) i) : ℂ) / 2 + S.fineOffset k := by
  have h := congrArg Complex.ofReal (S.fine_site k i)
  rw [fineOffset]
  cases i with
  | inl j =>
    simp only [Sum.elim_inl,SectionFive.site,Nat.cast_add,Nat.cast_mul,Nat.cast_sub j.isLt.le] at h ⊢
    push_cast at h ⊢
    linear_combination h
  | inr j =>
    simp only [Sum.elim_inr,SectionFive.site,Nat.cast_add,Nat.cast_mul,Nat.cast_sub j.isLt.le] at h ⊢
    push_cast at h ⊢
    linear_combination h

def fineCentre (x : ℝ) : ℝ := x - (levelTrace (d₁) x / 2).re

def orientedLowest (i : Fin n) : ℂ :=
  (S.radius i : ℂ) / 2 - ((s₁) i : ℂ) * S.fineCompactTrace i - levelTrace (d₁) (S.content i)

theorem fine_centre_eq (i : I₁) :
    S.fineCentre (S.content ((r₁) i)) =
      Rows.centre (α₁) (β₁) ((c₁) i) - (S.fineOffset k - 2) := by
  have h := Contents.trace_centre (α₁) (β₁) i
  rw [S.full_trace i,add_div,show (2 : ℂ) / 2 = 1 by norm_num,
    Complex.add_re,Complex.one_re,S.fine_labels k i] at h
  rw [fineCentre,S.fine_labels k i]
  linarith only [h]

theorem orientedLowest_rows (ho : StrictAnti S.val) (i : I₁) :
    S.orientedLowest ((r₁) i) =
      Rows.compactWeight (α₁) (β₁) i - ((S.fineOffset k : ℂ) - 2) := by
  have h := S.fine_site_complex k i
  dsimp only at h
  rw [Contents.shifted_weight (α₁) (β₁) i,S.full_trace i] at h
  rw [orientedLowest,S.fineCompactTrace_eq ho i]
  linear_combination -h

end Sites

end ClassicalFPP.SectionEight
