import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourOriginalRealWeights

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

open LieAlgebra
open scoped ComplexConjugate

namespace CompactWeightData

open SectionFour
set_option maxHeartbeats 480000

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "b" => originalNativeCompactCartanBasis n

theorem split_basis_matrix (i : Fin n) :
    (originalNativeSymplecticMatrixCoordinates n).lie ((b) i).val.val =
      symplecticLevi (Matrix.diagonal (Pi.single i 1)) := by
  rw [originalNativeCompactCartanBasis_original_element,originalNativeParameterElement_coordinates]
  have he : (fun j : Fin n ↦ ((Pi.single i 1 : Fin n → ℝ) j : ℂ)) = Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply,h]
  rw [he]

theorem split_basis_conjugate (i : Fin n) :
    complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) ((b) i).val.val =
      -((b) i).val.val := by
  rw [originalNativeCompactCartanBasis_original_element,originalNativeParameterElement_conjugation]

end CompactWeightData
end ClassicalFPP
