import ClassicalFPP.SectionEightTranslatedSites
import ClassicalFPP.SectionEightFineAxes
import ClassicalFPP.SectionFourContentChainUnitaryFundamental

/-! The nonnegative sites and the reversed negative sites, with the zero site in the first row. -/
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

theorem upper_sign (i : Fin p₁) : 0 ≤ S.val ((t₁) i) := by
  by_contra h
  have he := contentLevelIndex_level S.orientation 1 i
  norm_num [orientation,h] at he

theorem lower_sign (i : Fin q₁) : S.val ((b₁) i) < 0 := by
  by_contra! h
  have he := contentNegativeLevelIndex_level S.orientation 1 i
  norm_num [orientation,h] at he

def fineRows : I₁ ≃ Fin n := Equiv.ofBijective (Sum.elim (t₁) (b₁)) (by
  constructor
  · intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl ((t₁).injective h)
      | inr j =>
        change (t₁) i = (b₁) j at h
        exact False.elim ((S.lower_sign j).not_ge (h ▸ S.upper_sign i))
    | inr i =>
      cases j with
      | inl j =>
        change (b₁) i = (t₁) j at h
        exact False.elim ((S.lower_sign i).not_ge (h.symm ▸ S.upper_sign j))
      | inr j =>
        exact congrArg Sum.inr
          (Fin.rev_injective ((contentLevelIndex S.orientation (-1)).injective h))
  intro i
  have hi : |S.orientation i| = 1 := by
    rcases S.orientation_sign i with h|h <;> simp [h]
  rcases contentLevelIndex_cover S.orientation 1 i hi with ⟨j,hj⟩|⟨j,hj⟩
  · exact ⟨.inl j,hj⟩
  exact ⟨.inr j,hj⟩)

theorem fineRows_upper (i : Fin p₁) : S.fineRows (.inl i) = (t₁) i := rfl
theorem fineRows_lower (i : Fin q₁) : S.fineRows (.inr i) = (b₁) i := rfl

def upperRow : Weight p₁ := S.integralRow q₁ (t₁)
def lowerRow : Weight q₁ := S.integralRow p₁ (b₁)

theorem upperRow_antitone (ho : StrictAnti S.val) : Antitone S.upperRow := by
  apply S.row_antitone
  intro i j hij
  have h := (t₁).strictMono hij
  rw [radius,radius,abs_of_nonneg (S.upper_sign i),abs_of_nonneg (S.upper_sign j)]
  have := ho h
  have := S.spacing h.ne
  omega

theorem lowerRow_antitone (ho : StrictAnti S.val) : Antitone S.lowerRow := by
  apply S.row_antitone
  intro i j hij
  have h : (b₁) j < (b₁) i :=
    (contentLevelIndex S.orientation (-1)).strictMono (Fin.rev_lt_rev.mpr hij)
  rw [radius,radius,abs_of_neg (S.lower_sign i),abs_of_neg (S.lower_sign j)]
  have := ho h
  have := S.spacing h.ne
  omega

end Sites

end ClassicalFPP.SectionEight
