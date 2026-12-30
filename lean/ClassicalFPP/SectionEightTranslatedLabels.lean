import ClassicalFPP.SectionEightTranslatedSites
import ClassicalFPP.SectionEightComponentLabels
import ClassicalFPP.SectionEightUnitaryShift
import AlgebraicFPP.Symplectic.SiegelBlockSites
import AlgebraicFPP.Symplectic.SiegelBlockLowest

/-! The determinant translation of the sites translates the contents by a single constant. -/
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
open SectionFive
namespace Sites
variable (ha : 0 < a) (ho : StrictAnti S.val)
variable (k : Fin n)
local notation "ε₀" => ((Sites.radius S k % 2 : ℤ) : ℝ)
open SectionFive.SiegelBlocks
local notation "ρ₀" => Sites.componentTrace S a ha
local notation "u₀" => Sites.rowTwist S a ha k
local notation "δ₀" => (ρ₀ - u₀)
local notation "b₁" => Sites.componentShift S a ha (δ₀)
local notation "c₁" => quaternionicContentCoordinates (Sites.rowTop S a) (Sites.rowBottom S a)
local notation "offset₀" => offset p₀ q₀
local notation "idx" => Sites.componentIndex S a

include ho in
theorem translated_label (i : Fin p₀ ⊕ Fin q₀) :
    (c₁) i = S.content ((idx) i) + (b₁) - offset₀ := by
  have ht := S.rowTop_antitone a ha ho
  have hb := S.rowBottom_antitone a ha ho
  obtain ⟨d,h⟩ := exists_oriented ht hb
  have he : d.lowestWeight = S.rowWeight a := h.lowest ht hb
  have hv := h.valid ht hb
  obtain ⟨hp,hq⟩ := S.component_centres a ha d (δ₀) hv
    (fun j ↦ by rw [he]; exact S.rowTop_site a ha k j)
    (fun j ↦ by rw [he]; exact S.rowBottom_site a ha k j)
  rw [coordinate (S.rowTop a) (S.rowBottom a) hv he,label]
  cases i with
  | inl j => simp only [Sum.elim_inl,componentIndex,hp,sub_add_cancel]
  | inr j => simp only [Sum.elim_inr,componentIndex,hq,sub_add_cancel]

include ho in
theorem translated_label_eq (i : Fin p₀ ⊕ Fin q₀) :
    (c₁) i = S.content ((idx) i) + (u₀) - ρ₀ / 2 - offset₀ := by
  rw [S.translated_label a ha ho k,S.component_shift_eq]
  ring

end Sites

end ClassicalFPP.SectionEight
