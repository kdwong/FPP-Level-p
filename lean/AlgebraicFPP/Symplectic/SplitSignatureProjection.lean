import AlgebraicFPP.Symplectic.SplitCompactRows
import AlgebraicFPP.Symplectic.SplitLevelProduct
import AlgebraicFPP.Symplectic.TwoRowCommutator
import AlgebraicFPP.Symplectic.SplitCompactCentralizer

/-! Projection and inclusion of the compact subalgebra for an unordered signed level. -/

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

variable {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie m (s₁)
local notation "S" => originalRotationLeviLie r (s₂)
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "E" => splitLevelProduct s a ha
local notation "K" => (originalSymplecticCartanPair n).k
local notation "H" => originalNativeFullCartanParameter n 1
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n s)
local notation "ε" => fun i : Fin m ↦ (compactFactorSigns p q i : ℂ)

private theorem signed_projection :
    ((E).symm ((j) (H))).1 = Matrix.diagonal (ε) := by
  rw [splitLevelProduct_first]
  simp only [Pi.one_apply,mul_one]

theorem compact_projection (x : L) (y : S) (h : ((J) (x,y)).val ∈ (K))
    (i k : Fin m) (hne : (M) x i k ≠ 0) : (ε) i = (ε) k := by
  have he : ⁅(j) (H),(J) (x,y)⁆ = 0 := Subtype.ext ((split_compact_centralizer n _).mp h)
  refine centralizer_entry (E) ((j) (H)) (ε) (signed_projection s a ha) _ he i k ?_
  change (M) (((J).symm ((J) (x,y))).1) i k ≠ 0
  rwa [LieEquiv.symm_apply_apply]

theorem compact_section (x : L) (A : Matrix (Fin p) (Fin p) ℂ)
    (B : Matrix (Fin q) (Fin q) ℂ) (h : (M) x = unitaryBlockDiagonal A B) :
    ((J) (x,0)).val ∈ (K) := by
  have hj : (J) (x,0) = (E) (unitaryBlockDiagonal A B,0) := by
    change (J) (x,0) = (J) ((M).symm (unitaryBlockDiagonal A B),0)
    rw [← h,LieEquiv.symm_apply_apply]
  apply (split_compact_centralizer n _).mpr
  have he : ⁅(j) (H),(J) (x,0)⁆ = 0 := by
    apply (show Function.Injective (E).symm from (E).symm.injective)
    rw [hj,(E).symm.map_lie,(E).symm_apply_apply,map_zero]
    refine Prod.ext ?_ (show ⁅((E).symm ((j) (H))).2,(0 : S)⁆ = 0 from lie_zero _)
    change ⁅((E).symm ((j) (H))).1, unitaryBlockDiagonal A B⁆ = 0
    rw [signed_projection,signed_blocks_commute]
  exact congrArg Subtype.val he

end LevelRefinement
end ClassicalFPP.SectionFour
