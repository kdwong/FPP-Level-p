import AlgebraicFPP.Symplectic.SplitFibreSymmetry
import AlgebraicFPP.RestrictDifferences
import ClassicalFPP.SectionFourSiteContentComplement

/-! A positive level of an odd monotone coarsening contains whole
absolute content fibres. Hence reflection of the fine parameter
restricts to every such level. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000

namespace ClassicalFPP.SectionFour
open SectionSix RealFineSupport

variable {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card

def signedLevelIndex : (Fin p ⊕ Fin q) ↪ Fin n :=
  ((finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p+q)).trans
    (contentLocalFactorAxes s a ha)).toEmbedding.trans (Function.Embedding.subtype _)

theorem signedLevelIndex_left (i : Fin p) :
    signedLevelIndex s a ha (.inl i) = contentLevelIndex s a i :=
  (contentLocalProductAxes_inl s a ha _).symm.trans (contentLocalProductAxes_top s a ha i)

theorem signedLevelIndex_right (i : Fin q) :
    signedLevelIndex s a ha (.inr i) = contentNegativeLevelIndex s a i :=
  (contentLocalProductAxes_inl s a ha _).symm.trans (contentLocalProductAxes_bottom s a ha i)

theorem signedLevelIndex_range (j : Fin n) :
    j ∈ Set.range (signedLevelIndex s a ha) ↔ |s j| = a := by
  let e := (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p+q)).trans (contentLocalFactorAxes s a ha)
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro hj
  obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFour
open SectionSix RealFineSupport

variable {n : ℕ} (c : Fin n → ℝ) (F : ℝ → ℝ) (hm : Monotone F)
  (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "e" => signedLevelIndex (F ∘ c) a ha
local notation "p" => (contentLevelIndexSet (F ∘ c) a).card
local notation "q" => (contentLevelIndexSet (F ∘ c) (-a)).card

include hm ho in
theorem signed_level_positive (i : Fin p ⊕ Fin q) : 0 < |c ((e) i)| := by
  have ht := (signedLevelIndex_range (F ∘ c) a ha ((e) i)).mp ⟨i,rfl⟩
  rw [Function.comp_apply,oddMonotone_abs F hm ho] at ht
  have h₀ : F 0 = 0 := by have h := ho 0; rw [neg_zero] at h; linarith
  by_contra! h
  have hle := hm h
  rw [ht,h₀] at hle
  exact ha.not_ge hle

include hm ho in
theorem signed_level_symmetry (v : Fin n → ℝ)
    (hs : SymmetricDifferences (fun i ↦ |c i|) (signedExcess c v)) :
    SymmetricDifferences (fun i ↦ |c ((e) i)|)
      (fun i ↦ (signedPair c v ((e) i)).2 - |c ((e) i)|) := by
  have hh (i : Fin p ⊕ Fin q) (j : Fin n) (hj : |c j| = |c ((e) i)|) :
      j ∈ Set.range (e) := by
    rw [signedLevelIndex_range,Function.comp_apply,oddMonotone_abs F hm ho,hj,
      ← oddMonotone_abs F hm ho]
    exact (signedLevelIndex_range (F ∘ c) a ha ((e) i)).mp ⟨i,rfl⟩
  have hx (i : Fin p ⊕ Fin q) : signedExcess c v ((e) i) =
      (signedPair c v ((e) i)).2 - |c ((e) i)| :=
    if_neg (signed_level_positive c F hm ho a ha i).ne'
  rw [← funext hx]
  exact hs.restrict (e) hh

end ClassicalFPP.SectionFour
