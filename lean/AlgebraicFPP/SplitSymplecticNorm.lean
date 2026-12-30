import SharedGK.Modules.Basic
import AlgebraicFPP.SymplecticAxisNorm
import AlgebraicFPP.SplitBasisMatrices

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

/-- The native Euclidean norm on the split compact Cartan is the
invariant norm up to one positive constant for the whole Cartan. -/
theorem split_hasKillingNorm [NeZero n] : (originalNativeCompactWeightData n).HasKillingNorm :=
  hasKillingNorm_of_imaginary_symplectic_axes (originalNativeCompactWeightData n)
    (b) 0 (originalNativeSymplecticMatrixCoordinates n).lie (split_basis_matrix n)
    (split_basis_conjugate n) (fun μ ↦ originalNativeCompactWeightForm_apply n μ μ)

end CompactWeightData
end ClassicalFPP
