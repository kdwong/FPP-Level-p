import ClassicalFPP.SectionFourCentralCommonCartan
import ClassicalFPP.MixedCartanCoordinates

/-! Matrix expression for the change of Cartan coordinates. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => centralCommonCoordinates s hs
local notation "S" => MixedCartanCoordinates.element (centralPairedMatrix s hs)
  (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)

/-- The specified common coordinates are conjugation by the actual
mixed-Cartan change of frame. -/
theorem centralCommonCoordinates_matrix (X : g) :
    ((C) X).val = ((S)⁻¹).val * (symplecticComplexification X).val * (S).val := by
  change (MixedCartanCoordinates.lieCoordinates (centralPairedMatrix s hs)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)
      (symplecticComplexification X)).val = _
  exact MixedCartanCoordinates.lieCoordinates_matrix _ _ _ _

end ClassicalFPP.SectionFour
