import AlgebraicFPP.Symplectic.SplitRefinedLevi
import AlgebraicFPP.Symplectic.SplitSignatureProjection
import AlgebraicFPP.UnitaryBlockFibre

/-! The refined compact Lie algebra preserves the angular row labels and contains both diagonal blocks of the compact factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "e" => contentLocalProductAxes s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "P" => originalGradedLeviPair m (s₁)
local notation "K" => (originalSymplecticCartanPair n).k

theorem refined_compact_entry {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D)
    (Y : originalRotationLeviLie n (t)) (hY : Y.val ∈ (K)) (i k : Fin m)
    (hne : B.blockRealization.matrix ((refinedBlockProduct μ hμ F hm ho a ha hC hd hw B).symm Y).1 i k ≠ 0) :
    d.angularWeight (finSumFinEquiv.symm i) = d.angularWeight (finSumFinEquiv.symm k) := by
  have hpre : ∃ w, refinedBlockProduct μ hμ F hm ho a ha hC hd hw B w = Y := (refinedBlockProduct μ hμ F hm ho a ha hC hd hw B).surjective Y
  obtain ⟨⟨x,y⟩,rfl⟩ := hpre
  rw [LieEquiv.symm_apply_apply] at hne
  change C.lie x.val i k ≠ 0 at hne
  have hb : d.coordinateBlock i = d.coordinateBlock k := by
    by_contra h
    exact hne ((B.levi_entries x.val).mp x.property i k h)
  rw [refinedBlockProduct_val] at hY
  rw [hC] at hne
  exact angular_on_signed_block d i k hb (compact_projection (s) a ha x.val y hY i k hne)

theorem refined_compact_include {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D)
    (x : B.levi) (b : Matrix (Fin p) (Fin p) ℂ) (b' : Matrix (Fin q) (Fin q) ℂ)
    (h : C.lie x.val = unitaryBlockDiagonal b b') :
    (refinedBlockProduct μ hμ F hm ho a ha hC hd hw B (x,0)).val ∈ (K) := by
  rw [refinedBlockProduct_val]
  rw [hC] at h
  exact compact_section (s) a ha x.val b b' h

end LevelRefinement
end ClassicalFPP.SectionFour
