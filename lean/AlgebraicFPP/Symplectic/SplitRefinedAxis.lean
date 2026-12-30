import AlgebraicFPP.Symplectic.SplitRefinedLevi
import AlgebraicFPP.Symplectic.SplitRowAxisImage
import AlgebraicFPP.Symplectic.SplitLevelNesting
import AlgebraicFPP.UnitaryBlockFibre

/-! The full compact Cartan gives all diagonal matrix units on the first inducing factor. -/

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

open Langlands.HarishChandra
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "G" => refineLevel F a
local notation "gm" => monotone hm a
local notation "go" => odd ho a
local notation "ht" => refine_ne_zero μ F ho hs a ha
local notation "s" => F ∘ signedContent μ
local notation "R" => contentTransformParabolic n μ hμ G gm go ht
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht

local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "P" => originalGradedLeviPair m (s₁)
local notation "Y₀" => splitRowAxis (s) a ha

theorem refined_axis {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) (i : Fin m) :
    ∃ x : B.levi, B.blockRealization.matrix x = single i i 1 ∧
      LieSubalgebra.inclusion (R).cartan_le_levi ((C₁).includeCompact ((Y₀) i)) =
        refinedBlockProduct μ hμ F hm ho a ha hC hd hw B (x,0) := by
  let z := (M).symm (single i i 1)
  have hz : C.lie z = single i i 1 := by
    rw [hC]
    exact (M).apply_symm_apply _
  have hz' : z ∈ B.levi := by
    rw [B.levi_entries,hz]
    intro j k hj
    rw [Matrix.single_apply,if_neg]
    rintro ⟨rfl,rfl⟩
    exact hj rfl
  refine ⟨⟨z,hz'⟩,hz,Subtype.ext ?_⟩
  rw [refinedBlockProduct_val]
  exact ((C₁).include_eq ((Y₀) i)).trans (splitRowAxis_image (s) a ha i)

end LevelRefinement
end ClassicalFPP.SectionFour
