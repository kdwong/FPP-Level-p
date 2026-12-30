import AlgebraicFPP.Symplectic.SplitStageMatch

/-! The intermediate Levi as a direct product of the unitary inducing Levi and the complementary factor. -/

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


open private productLieEquiv from ClassicalFPP.SectionFourOriginalNativeOrderedProjection

namespace LevelRefinement

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "e" => contentLocalProductAxes s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "S" => originalRotationLeviLie r (s₂)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "P" => originalGradedLeviPair m (s₁)
local notation "J₁" => contentLeviProductLieJoin t (e)
local notation "D₂" => complementaryCover c F ho a ha
local notation "habs" => refined_separate c F ho a ha
local notation "Jr" => contentLeviProductLieEquiv t (e) (habs)

def refinedBlockProduct {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) :
    (B.levi × (S)) ≃ₗ⁅ℂ⁆ originalRotationLeviLie n (t) :=
  (productLieEquiv (blockEquiv μ hμ F hm ho a ha hC hd hw B).symm (D₂).lie).trans (Jr)

theorem refinedBlockProduct_val {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) (x : B.levi) (y : S) :
    (refinedBlockProduct μ hμ F hm ho a ha hC hd hw B (x,y)).val = ((J) (x.val,y)).val :=
  blockEquiv_join μ hμ F hm ho a ha hC hd hw B x y

theorem refinedBlockProduct_first {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) (x : B.levi) :
    refinedBlockProduct μ hμ F hm ho a ha hC hd hw B (x,0) =
      (J₁) ((blockEquiv μ hμ F hm ho a ha hC hd hw B).symm x,0) := by
  change (J₁) ((blockEquiv μ hμ F hm ho a ha hC hd hw B).symm x,(D₂).lie 0) = _
  rw [map_zero]

end LevelRefinement
end ClassicalFPP.SectionFour
