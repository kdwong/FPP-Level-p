import AlgebraicFPP.Symplectic.SplitRetainedRow
import ClassicalFPP.SectionFourFineCoordinates

/-! Restriction of the signed compact and infinitesimal coordinates. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

namespace RealFineSupport
variable (d : RealFineSupport) (F : ℝ → ℝ)

theorem restrict_signed (ho : ∀ t, F (-t) = -F t) :
    (d.restrict F).signedBlocks = d.signedBlocks.filter (fun z ↦ F z.1 = 0) := by
  have h (x : ℝ) : F |x| = 0 ↔ F x = 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx, ho, neg_eq_zero]
  simp only [signedBlocks, restrict, Multiset.filter_add, Multiset.filter_map, Function.comp_def, h]

variable {n : ℕ} (u v : Fin n → ℝ)
local notation "w" => F ∘ u
local notation "ι" => contentLevelIndex w 0

theorem restrict_compact_row (ho : ∀ t, F (-t) = -F t)
    (hc : d.compact = Finset.univ.val.map u) :
    (d.restrict F).compact = Finset.univ.val.map (u ∘ (ι)) := by
  rw [d.restrict_compact F ho, hc, Multiset.filter_map, ← Multiset.map_map,
    level_zero_enumeration]
  rfl

theorem restrict_signed_row (ho : ∀ t, F (-t) = -F t)
    (hv : d.signedBlocks =
      (Finset.univ.filter fun i ↦ u i ≠ 0).val.map (signedPair u v)) :
    (d.restrict F).signedBlocks =
      (Finset.univ.filter fun i ↦ u ((ι) i) ≠ 0).val.map
        (signedPair (u ∘ (ι)) (v ∘ (ι))) := by
  have h (x : ℝ) : F |x| = 0 ↔ F x = 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx, ho, neg_eq_zero]
  have hf :
      (Finset.univ.filter fun i ↦ u i ≠ 0).filter (fun i ↦ F |u i| = 0) =
        (contentLevelIndexSet w 0).filter (fun i ↦ u i ≠ 0) := by
    ext i
    simp [contentLevelIndexSet, h, and_comm]
  rw [d.restrict_signed F ho, hv, Multiset.filter_map]
  change ((Finset.univ.filter fun i ↦ u i ≠ 0).filter (fun i ↦ F |u i| = 0)).val.map
    (signedPair u v) = _
  rw [hf, Finset.filter_val, ← level_zero_enumeration, Multiset.filter_map, Multiset.map_map]
  rfl

theorem restrict_retained (μ : Fin n → ℤ) (hμ : Antitone μ) (hm : Monotone F)
    (ho : ∀ t, F (-t) = -F t)
    (hc : d.compact = Finset.univ.val.map (signedContent μ))
    (hv : d.signedBlocks = (Finset.univ.filter fun i ↦ signedContent μ i ≠ 0).val.map
      (signedPair (signedContent μ) v)) :
    let ν := retainedRow μ F
    let e := contentLevelIndex (F ∘ signedContent μ) 0
    (d.restrict F).compact = Finset.univ.val.map (signedContent ν) ∧
    (d.restrict F).signedBlocks =
      (Finset.univ.filter fun i ↦ signedContent ν i ≠ 0).val.map
        (signedPair (signedContent ν) (v ∘ e)) := by
  dsimp only
  rw [retainedRow_content μ F hμ hm ho]
  exact ⟨d.restrict_compact_row F _ ho hc, d.restrict_signed_row F _ v ho hv⟩

end RealFineSupport

end ClassicalFPP.SectionFour
