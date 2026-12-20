import ClassicalFPP.SectionSixNilradical

/-! Independent rectangular coordinates for the actual noncompact nilradical. -/

noncomputable section
open Matrix Module
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def NoncompactPositiveRectangle {L R : Type*} (aL : L → ℝ) (aR : R → ℝ) :=
  {ij : L × R // aR ij.2 < aL ij.1}

def positiveRectangleFill {L R : Type*} (aL : L → ℝ) (aR : R → ℝ)
    (f : NoncompactPositiveRectangle aL aR → ℂ) : Matrix L R ℂ :=
  fun i j ↦ if h : aR j < aL i then f ⟨(i, j), h⟩ else 0

def noncompactRectangleExtension {L R : Type*} (oppL : L → L) (oppR : R → R)
    (F : Matrix L R ℂ) : Matrix (L ⊕ R) (L ⊕ R) ℂ
  | .inl i, .inr j => F i j
  | .inr i, .inl j => -F (oppL j) (oppR i)
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0

def positiveNoncompactRectangleEquiv {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (oppL : L → L) (hL : Function.Involutive oppL)
    (oppR : R → R) (hR : Function.Involutive oppR)
    (aL : L → ℝ) (haL : ∀ i, aL (oppL i) = -aL i)
    (aR : R → ℝ) (haR : ∀ j, aR (oppR j) = -aR j) :
    positiveNoncompactMatrices (Sum.map oppL oppR) (Sum.elim aL aR)
      (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) ≃ₗ[ℂ]
        (NoncompactPositiveRectangle aL aR → ℂ) where
  toFun M p := M.val (.inl p.val.1) (.inr p.val.2)
  invFun f := ⟨noncompactRectangleExtension oppL oppR (positiveRectangleFill aL aR f), by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) (j | j) <;> simp [noncompactRectangleExtension]
      rw [hL i, hR j]
    · rintro (i | i) (j | j) hij
      · rfl
      · change ¬ aR j < aL i at hij
        simp [noncompactRectangleExtension, positiveRectangleFill, hij]
      · change ¬ aL j < aR i at hij
        have hh : ¬ aR (oppR i) < aL (oppL j) := by
          rw [haR, haL]
          exact fun h ↦ hij (neg_lt_neg_iff.mp h)
        simp [noncompactRectangleExtension, positiveRectangleFill, hh]
      · rfl
    · rintro (i | i) (j | j) hc
      · rfl
      · cases hc
      · cases hc
      · rfl⟩
  left_inv M := by
    have hf (i : L) (j : R) :
        positiveRectangleFill aL aR (fun p ↦ M.val (.inl p.val.1) (.inr p.val.2)) i j =
          M.val (.inl i) (.inr j) := by
      by_cases h : aR j < aL i
      · simp [positiveRectangleFill, h]
      · simp only [positiveRectangleFill, dif_neg h]
        exact (M.property.2.1 (.inl i) (.inr j) h).symm
    apply Subtype.ext
    ext (i | i) (j | j)
    · exact (M.property.2.2 (.inl i) (.inl j) rfl).symm
    · exact hf i j
    · change -positiveRectangleFill aL aR (fun p ↦ M.val (.inl p.val.1) (.inr p.val.2)) (oppL j) (oppR i) =
        M.val (.inr i) (.inl j)
      rw [hf]
      have he := M.property.1 (.inr i) (.inl j)
      change M.val (.inl (oppL j)) (.inr (oppR i)) = -M.val (.inr i) (.inl j) at he
      rw [he, neg_neg]
    · exact (M.property.2.2 (.inr i) (.inr j) rfl).symm
  right_inv f := by
    funext p
    simp [noncompactRectangleExtension, positiveRectangleFill, p.property]
  map_add' M N := by funext p; rfl
  map_smul' z M := by funext p; rfl

theorem positiveNoncompactRectangleEquiv_apply {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (oppL : L → L) (hL : Function.Involutive oppL)
    (oppR : R → R) (hR : Function.Involutive oppR)
    (aL : L → ℝ) (haL : ∀ i, aL (oppL i) = -aL i)
    (aR : R → ℝ) (haR : ∀ j, aR (oppR j) = -aR j) (M) (p : NoncompactPositiveRectangle aL aR) :
    positiveNoncompactRectangleEquiv oppL hL oppR hR aL haL aR haR M p =
      M.val (.inl p.val.1) (.inr p.val.2) := rfl

end ClassicalFPP.SectionSix
