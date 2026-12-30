import AlgebraicFPP.OrthogonalSiteInterval

/-! Ordered rows at a fixed positive level, for either orthogonal lattice. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

/-- The two increasing enumerations of the planes of grade z. -/
structure GradedRows (α : Weight a) (β : Weight b) (ε δ : ℕ) (t z : ℝ)
    (p q : ℕ) where
  top : Fin p ↪o Fin a
  bottom : Fin q ↪o Fin b
  top_range : ∀ i, i ∈ Set.range top ↔ planeGrade α β ε δ t (.inl i) = z
  bottom_range : ∀ j, j ∈ Set.range bottom ↔ planeGrade α β ε δ t (.inr j) = z

namespace GradedRows

private theorem level_range {n : ℕ} (f : Fin n → ℝ) (z : ℝ) (i : Fin n) :
    i ∈ Set.range (contentLevelIndex f z) ↔ f i = z := by
  constructor
  · rintro ⟨j,rfl⟩
    exact contentLevelIndex_level f z _
  intro hi
  have hm : i ∈ contentLevelIndexSet f z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  exact ⟨((contentLevelIndexSet f z).orderIsoOfFin rfl).symm ⟨i,hm⟩,
    congrArg Subtype.val (((contentLevelIndexSet f z).orderIsoOfFin rfl).apply_symm_apply ⟨i,hm⟩)⟩

def atGrade (α : Weight a) (β : Weight b) (ε δ : ℕ) (t z : ℝ) :
    GradedRows α β ε δ t z
      (contentLevelIndexSet (planeGrade α β ε δ t ∘ Sum.inl) z).card
      (contentLevelIndexSet (planeGrade α β ε δ t ∘ Sum.inr) z).card where
  top := contentLevelIndex _ z
  bottom := contentLevelIndex _ z
  top_range := level_range _ _
  bottom_range := level_range _ _

variable (R : GradedRows α β ε δ t z p q)

def inclusion : Fin p ⊕ Fin q ↪ Fin a ⊕ Fin b :=
  R.top.toEmbedding.sumMap R.bottom.toEmbedding

theorem range_iff (i : Fin a ⊕ Fin b) :
    i ∈ Set.range R.inclusion ↔ (G₀) i = z := by
  cases i with
  | inl i =>
    rw [← R.top_range]
    constructor
    · rintro ⟨j,h⟩
      cases j with
      | inl j => exact ⟨j,Sum.inl.inj h⟩
      | inr j => cases h
    · rintro ⟨j,rfl⟩
      exact ⟨.inl j,rfl⟩
  | inr i =>
    rw [← R.bottom_range]
    constructor
    · rintro ⟨j,h⟩
      cases j with
      | inl j => cases h
      | inr j => exact ⟨j,Sum.inr.inj h⟩
    · rintro ⟨j,rfl⟩
      exact ⟨.inr j,rfl⟩

theorem grade (i : Fin p ⊕ Fin q) : (G₀) (R.inclusion i) = z :=
  (R.range_iff _).mp ⟨i,rfl⟩

theorem positive (hz : 0 < z) (i : Fin p ⊕ Fin q) : 0 < (C₀) (R.inclusion i) :=
  (contentChainGrading_pos_iff (C₀) _).mp (hz.trans_eq (R.grade i).symm)

theorem maximal (hz : 0 < z) (i : Fin p ⊕ Fin q) (j : Fin a ⊕ Fin b)
    (hj : 0 < (C₀) j) (h : |(C₀) (R.inclusion i) - (C₀) j| ≤ 1) :
    (G₀) j = z := by
  rw [← R.grade i]
  by_contra hn
  have h₁ := (contentChainGrading_pos_iff (C₀) j).mpr hj
  have h₂ := (contentChainGrading_pos_iff (C₀) _).mpr (R.positive hz i)
  rcases le_total ((C₀) j) ((C₀) (R.inclusion i)) with hle | hle
  · exact (contentChainGrading_positive_boundary (C₀) _ _ hle h₁ (Ne.symm hn)).not_ge
      (le_trans (le_abs_self _) h)
  exact (contentChainGrading_positive_boundary (C₀) _ _ hle h₂ hn).not_ge
    (le_trans (le_abs_self _) ((abs_sub_comm _ _).trans_le h))

/-- The translation between the unitary and orthogonal infinitesimal
characters, counting all compact planes of smaller grade. -/
def shift (_R : GradedRows α β ε δ t z p q) (r : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i ↦ (G₀) i < z)).card : ℝ) +
    ((p : ℝ) + q - 1) / 2 + (((ε : ℝ) + δ) / 2 - t) - r

end GradedRows
end ClassicalFPP.SectionSix
