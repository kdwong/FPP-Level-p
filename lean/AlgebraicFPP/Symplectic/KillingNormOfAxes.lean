import AlgebraicFPP.Symplectic.CompactBasisNorm
import AlgebraicFPP.Symplectic.AxisKillingForm

/-! The compact weight norm in symplectic matrix coordinates. -/

noncomputable section
open Module LieAlgebra Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData

attribute [local instance 100] LieRing.ofAssociativeRing

private def eqFromOrder {ι : Type} (o : LinearOrder ι) : DecidableEq ι :=
  letI : LinearOrder ι := o
  inferInstance

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g}
  (D : CompactWeightData P)
  {I : Type} [Fintype I] [dI : DecidableEq I] (B : Basis I ℂ D.h)

local notation "L" => ℂ ⊗[ℝ] g

theorem hasKillingNorm_of_symplectic_axes (o : LinearOrder I)
    (E : (L) ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ)
    (hE : ∀ i, E (B i).val.val = symplecticLevi (diagonal (Pi.single i 1)))
    (him : ∀ i, ∃ Y : P.kReal, (B i).val.val = Complex.I ⊗ₜ[ℝ] (Y : g))
    (hnorm : ∀ μ : Dual ℂ D.h,
      D.weightForm μ μ = (∑ i, conj (μ (B i)) * μ (B i)).re) :
    D.HasKillingNorm := by
  have he : dI = eqFromOrder o := Subsingleton.elim _ _
  subst dI
  letI : LinearOrder I := o
  refine hasKillingNorm_of_orthogonal_basis D B him ?_ hnorm
  intro i j k
  rw [← killingForm_of_equiv_apply E (B i).val.val (B j).val.val,
    ← killingForm_of_equiv_apply E (B k).val.val (B k).val.val, hE, hE, hE]
  exact symplecticAxisPairing i j k

end ClassicalFPP.CompactWeightData
