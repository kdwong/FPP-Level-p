import ClassicalFPP.SectionEightFineRows
import ClassicalFPP.SectionEightTranslation
import AlgebraicFPP.Symplectic.RowSlots

/-! The common translation from the signed sites to integral rows preserves all content multiplicities. -/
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

def fineTranslation : ℤ := S.radius k % 2 - 4 * ((p₁ : ℤ) + q₁)
def fineOffset : ℝ := -(S.fineTranslation k : ℝ) / 2

theorem fine_site (i : I₁) :
    ((Sum.elim (SectionFive.site (α₁)) (SectionFive.site (β₁)) i : ℕ) : ℝ) =
      (S.radius ((r₁) i) : ℝ) / 2 - S.fineTranslation k / 2 := by
  cases i with
  | inl i =>
    rw [Sum.elim_inl,S.fineRows_upper,SectionFive.site,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub i.isLt.le,upperRow,S.integralRow_eq k,fineTranslation]
    push_cast
    ring
  | inr j =>
    rw [Sum.elim_inr,S.fineRows_lower,SectionFive.site,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub j.isLt.le,lowerRow,S.integralRow_eq k,fineTranslation]
    push_cast
    ring

theorem fine_sites :
    (sites (α₁) (β₁)).map (fun d : ℕ ↦ (d : ℝ)) = S.translatedSites (S.fineTranslation k) := by
  let f := fun i ↦ (S.radius i : ℝ) / 2 - S.fineTranslation k / 2
  have h : Finset.univ.val.map (f ∘ (r₁)) = Finset.univ.val.map f := by
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv]
  have he : (f ∘ (r₁)) = fun i ↦ ((Sum.elim (SectionFive.site (α₁)) (SectionFive.site (β₁)) i : ℕ) : ℝ) :=
    funext fun i ↦ (S.fine_site k i).symm
  rw [he,multiset_map_univ_sum] at h
  simpa only [sites,rowSites,Multiset.map_add,Multiset.map_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,f,translatedSites] using h

theorem fine_labels (i : I₁) : (c₁) i = S.content ((r₁) i) + S.fineOffset k - 1 := by
  have hc (m : Multiset ℕ) (b : ℕ) :
      SectionFive.content m b = unitarySiteContent (m.map (fun d : ℕ ↦ (d : ℝ))) b := by
    rw [SectionFive.content,unitarySiteContent,
      Multiset.count_map_eq_count' (fun d : ℕ ↦ (d : ℝ)) m Nat.cast_injective b]
    simp only [Multiset.filter_map,Function.comp_def,Nat.cast_lt,Multiset.card_map]
  rw [Rows.labels,hc,S.fine_sites k,S.fine_site k,fineOffset]
  linarith only [S.unitary_translation (S.fineTranslation k) ((r₁) i)]

theorem fine_side (i : I₁) : side (S.fineAxis ((r₁) i)) = Rows.side i := by
  cases i with
  | inl i => rw [fineRows_upper,fineAxis,if_pos (S.upper_sign i)]; rfl
  | inr i => rw [fineRows_lower,fineAxis,if_neg (S.lower_sign i).not_ge]; rfl

end Sites

end ClassicalFPP.SectionEight
