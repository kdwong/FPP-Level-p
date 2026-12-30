import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.TwoRowCommutator
import AlgebraicFPP.Symplectic.SplitCompactCentralizer
import ClassicalFPP.SectionFourOriginalNativeOrderedProjection
import AlgebraicFPP.Symplectic.RowSlots

/-! The compact axes in an arbitrary positive signed level of the
original split symplectic Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "ι" => (σ).trans (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm
local notation "s" => SectionFive.Rows.side ∘ (ι)
local notation "ε" => fun i : Fin m ↦ (compactFactorSigns p q ((σ) i) : ℂ)
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "L" => originalRotationLeviLie n c
local notation "K" => (originalSymplecticCartanPair n).k
local notation "H" => originalNativeFullCartanParameter n 1
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)

private theorem split_level_sign (i l : Fin m) :
    (ε) i = (ε) l ↔ (s) i = (s) l := by
  change ((compactFactorSigns p q ((σ) i) : ℝ) : ℂ) =
      (compactFactorSigns p q ((σ) l) : ℂ) ↔
    SectionFive.Rows.side ((finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm ((σ) i)) =
      SectionFive.Rows.side ((finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm ((σ) l))
  cases hi : (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm ((σ) i) <;>
    cases hl : (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm ((σ) l) <;>
      norm_num [compactFactorSigns,compactFactorSignedLevel,SectionFive.Rows.side,hi,hl]

private theorem split_level_projection :
    ((E).symm ((j) (H))).1 = Matrix.diagonal (ε) := by
  change contentLocalNativeOrderedProjection c a ha μ hμ ((j) (H)) = _
  rw [contentLocalNativeOrderedProjection_eq,contentLocalNativeFactorProjection_fullCartan,
    originalNativeFullCartanCoordinates_parameter]
  ext i l
  change Matrix.diagonal (fun i₀ : Fin m ↦ (compactFactorSigns p q i₀ : ℂ) *
    (((1 : Fin n → ℝ) ((contentLocalProductAxes c a ha).symm (.inl i₀))) : ℂ)) ((σ) i) ((σ) l) = _
  simp only [Matrix.diagonal_apply,(σ).injective.eq_iff,Pi.one_apply,
    Complex.ofReal_one,mul_one]

theorem split_level_compact_entry (Y : L) (hY : Y.val ∈ (K)) (i l : Fin m)
    (hil : ((E).symm Y).1 i l ≠ 0) : (s) i = (s) l := by
  have he : ⁅(j) (H),Y⁆ = 0 := Subtype.ext ((split_compact_centralizer n Y.val).mp hY)
  exact (split_level_sign c a ha μ hμ i l).mp
    (centralizer_entry (E) ((j) (H)) (ε) (split_level_projection c a ha μ hμ) Y he i l hil)

theorem split_level_compact_unit (i l : Fin m) (h : (s) i = (s) l) :
    ((E) (single i l 1,0)).val ∈ (K) := by
  apply (split_compact_centralizer n _).mpr
  exact congrArg Subtype.val
    (centralizer_unit (E) ((j) (H)) (ε) (split_level_projection c a ha μ hμ)
      i l ((split_level_sign c a ha μ hμ i l).mpr h))

end ClassicalFPP.SectionFour
