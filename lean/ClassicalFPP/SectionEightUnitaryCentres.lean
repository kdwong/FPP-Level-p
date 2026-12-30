import ClassicalFPP.SectionEightUnitaryFundamental
import ClassicalFPP.SectionEightUnitaryComplement
import ClassicalFPP.SectionFourUnitaryBlockContent

/-! Block centres and the translation of a positive component. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
namespace Sites

variable (ha : 0 < a)

local notation "z₀" => Finset.card (contentLocalComplementSet (Sites.unitaryGrade S) a)
local notation "axes₀" => Equiv.symm (contentLocalProductAxes (Sites.unitaryGrade S) a ha)
local notation "r₀" => (fun i ↦ (Sites.radius S i : ℝ) / 2)

variable (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (δ : ℝ)

/-- The shift of the infinitesimal character relative to the normalized
unitary parameter. The shift counts the axes of strictly smaller absolute grade. -/
def componentShift (δ : ℝ) : ℝ :=
  S.earlierSites a ha + ((p₀ : ℝ) + q₀ - 1) / 2 - δ

variable (hB : B.IsValid)
  (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 = unitaryTopSite B.lowestWeight i + δ)
  (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 = unitaryBottomSite B.lowestWeight j + δ)

include ht hb in
theorem component_content (i : Fin n) (hi : |S.unitaryGrade i| = a) (x : ℝ)
    (hx : (r₀) i = x + δ) :
    S.content i = unitarySiteContent (unitaryShiftedSites B.lowestWeight) x +
      ((p₀ : ℝ) + q₀ + 1)/2 - S.componentShift a ha δ := by
  have hm := S.unitary_translation 0 i
  simp only [Int.cast_zero,zero_div,sub_zero] at hm
  obtain ⟨hne,hcard⟩ := S.earlier_count a ha i hi
  rw [hx] at hne hcard
  change (S.radius i : ℝ)/2 = x + δ at hx
  rw [hx] at hm
  rw [unitarySiteContent_complement _ _ _ δ x
    (S.sites_decomposition a ha B.lowestWeight δ ht hb) hne,hcard] at hm
  unfold componentShift
  linarith

include hB ht hb ha in
theorem component_centres :
    (∀ i, S.content ((top₀) i) =
      (B.block (B.topBlock i)).content - S.componentShift a ha δ) ∧
    (∀ j, S.content ((bot₀) j) =
      (B.block (B.bottomBlock j)).content - S.componentShift a ha δ) := by
  constructor
  · intro i
    rw [S.component_content a ha B δ ht hb ((top₀) i) (by rw [contentLevelIndex_level S.unitaryGrade a i,abs_of_pos ha])
      _ (ht i),unitaryDatum_topSite_content B hB,sub_add_cancel]
  intro j
  rw [S.component_content a ha B δ ht hb ((bot₀) j)
    (by rw [contentNegativeLevelIndex_level S.unitaryGrade a j,abs_neg,abs_of_pos ha])
    _ (hb j),unitaryDatum_bottomSite_content B hB,sub_add_cancel]

/-- A valid unitary datum whose shifted sites are the translated folded
sites of a positive component has all the required row properties. -/
def componentRows (hB : B.IsValid)
    (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 = unitaryTopSite B.lowestWeight i + δ)
    (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 = unitaryBottomSite B.lowestWeight j + δ) :
    Rows S B (S.componentShift a ha δ) :=
  S.unitaryRows a B _ ha (S.component_centres a ha B δ hB ht hb).1
    (S.component_centres a ha B δ hB ht hb).2 δ ht hb

include hB ht hb ha in
theorem component_isFundamental (hne : ∃ i, |S.unitaryGrade i| = a) : B.IsFundamental :=
  S.component_fundamental a ha B _ (S.component_centres a ha B δ hB ht hb).1
    (S.component_centres a ha B δ hB ht hb).2 hB hne

end Sites

end ClassicalFPP.SectionEight
