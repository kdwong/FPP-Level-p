import SharedGK.Modules.Basic
import AlgebraicFPP.CartanBasisNorm
import AlgebraicFPP.Symplectic.AxisKillingForm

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

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g]
  [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g}
  (D : CompactWeightData P)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (ℂ ⊗[ℝ] g)

open SectionFour

/-- The invariant form in symplectic matrix coordinates is scalar
on the standard coordinate axes. -/
theorem hasKillingNorm_of_imaginary_symplectic_axes {I : Type} [Fintype I] [LinearOrder I]
    (b : Module.Basis I ℂ D.h) (o : I)
    (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ)
    (he : ∀ i, e (b i).val.val = symplecticLevi (Matrix.diagonal (Pi.single i 1)))
    (hc : ∀ i, complexificationConjugation g (b i).val.val = -(b i).val.val)
    (hf : ∀ μ : Module.Dual ℂ D.h, D.weightForm μ μ =
      (∑ i, conj (μ (b i)) * μ (b i)).re) : D.HasKillingNorm := by
  refine D.hasKillingNorm_of_basis b o hc (fun i k ↦ ?_) hf
  rw [← killingForm_of_equiv_apply e (b i).val.val (b k).val.val,
    ← killingForm_of_equiv_apply e (b o).val.val (b o).val.val,he,he,he]
  exact symplecticAxisPairing i k o

end CompactWeightData
end ClassicalFPP
