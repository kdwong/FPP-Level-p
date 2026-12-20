import ClassicalFPP.SectionFourMovingBlockCentralCharacter

/-! The actual moving direction on the derived algebra of the larger Levi. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hpos : 0 < s)
    (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ

/-- The extension of the moving direction to the ambient Lie algebra
by the orthogonal split projection of the chosen induction. -/
def centralAmbientMovingLineDirection
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (E : Finset Line) :
    Module.Dual ℂ g :=
  (centralMovingLineDirection hs hpos η hη hlen hform E).comp J.splitProjection

/-- The deformation of the prescribed ordinary induction is central
on the larger Levi of the moving block. -/
theorem centralAmbientMovingLineDirection_zero_on_derived
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (E : Finset Line)
    (Y : centralMovingLineLevi hs E)
    (hY : Y ∈ LieAlgebra.derivedSeries ℂ (centralMovingLineLevi hs E) 1) :
    centralAmbientMovingLineDirection hs hpos η hη hlen hform J E Y.val = 0 := by
  unfold centralAmbientMovingLineDirection centralMovingLineDirection
  rw [LinearMap.comp_apply, LinearMap.sum_apply]
  have h := Finset.sum_congr (s₂ := E) rfl fun q _ ↦
    centralSignSplitProjection_apply_geometry hs hpos η hη hlen hform J q Y.val
  exact h.trans (centralMovingLineSum_zero_on_derived hs E Y hY)

end ClassicalFPP.SectionFour
