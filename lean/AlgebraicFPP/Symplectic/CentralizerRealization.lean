import AlgebraicFPP.Symplectic.FibreRealization
import AlgebraicFPP.Symplectic.PositiveCentralizer

/-! Realization of the positive symplectic centralizer by its first diagonal block. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
local notation "P" => LieAlgebra.Symplectic.sp I ℂ
local notation "A" => Matrix I I ℂ
local notation "D" => Matrix.diagonal (fun i ↦ (w i : ℂ))

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  (E : g ≃ₗ⁅ℂ⁆ (LieAlgebra.Symplectic.sp I ℂ)) (L : LieSubalgebra ℂ g)
  (hw : ∀ i, 0 < w i) (hL : ∀ Y, Y ∈ L ↔ ⁅symplecticLevi (Matrix.diagonal (fun i ↦ (w i : ℂ))),E Y⁆ = 0)

include hw hL in
theorem block_image (Y : L) :
    E Y.val = symplecticLevi (E Y.val).val.toBlocks₁₁ :=
  centralizer_block w hw ((hL _).mp Y.property)

def blockMatrix (hw : ∀ i, 0 < w i)
    (hL : ∀ Y, Y ∈ L ↔ ⁅symplecticLevi (D),E Y⁆ = 0) : L →ₗ⁅ℂ⁆ A where
  toFun Y := (E Y.val).val.toBlocks₁₁
  map_add' Y Z := by
    change (E (Y.val + Z.val)).val.toBlocks₁₁ = _
    rw [map_add]
    rfl
  map_smul' c Y := by
    change (E (c • Y.val)).val.toBlocks₁₁ = _
    rw [map_smul]
    rfl
  map_lie' {Y Z} := by
    change (E ⁅Y.val,Z.val⁆).val.toBlocks₁₁ = _
    rw [E.map_lie]
    conv_lhs => rw [block_image w E L hw hL Y,block_image w E L hw hL Z,
      ← symplecticLevi.map_lie]
    rfl

def centralizerRealization (hw : ∀ i, 0 < w i)
    (hL : ∀ Y, Y ∈ L ↔ ⁅symplecticLevi (D),E Y⁆ = 0) : Realization L w where
  matrix := blockMatrix w E L hw hL
  inj := by
    intro Y Z h
    exact Subtype.ext (E.injective ((block_image w E L hw hL Y).trans
      ((congrArg symplecticLevi h).trans (block_image w E L hw hL Z).symm)))
  support Y := centralizer_support w ((hL _).mp Y.property)
  onto U hu := by
    have hm : E.symm (symplecticLevi U) ∈ L := by
      rw [hL,E.apply_symm_apply]
      exact supported_centralizes w hu
    refine ⟨⟨_,hm⟩,?_⟩
    change (E (E.symm (symplecticLevi U))).val.toBlocks₁₁ = _
    rw [E.apply_symm_apply]
    rfl

end ClassicalFPP.PolarRestriction.Fibre
