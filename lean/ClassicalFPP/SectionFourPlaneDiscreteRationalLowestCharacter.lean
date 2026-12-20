import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints

/-! The lowest coefficient functional after restriction to a compact
Cartan subgroup, as an identity of rational coactions. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix

/-- On a subgroup whose upper off-diagonal defining coefficient vanishes,
the positive lowest functional transforms by the k-th power of the
positive diagonal coefficient. This is an identity in the coordinate
algebra of the subgroup. -/
theorem planeDiscreteLowestFunctional_rational_restriction
    {B : Type*} [CommRing B] [Algebra ℂ B]
    (r : O →ₐ[ℂ] B) (hr : r ((M) 0 1) = 0) (k : ℕ) (hk : 0 < k) :
    (TensorProduct.map planeDiscreteLowestFunctional r.toLinearMap).comp
        (planeDiscreteRationalCompactCoact k) =
      ((TensorProduct.mk ℂ ℂ B).flip (r ((M) 0 0) ^ k)).comp
        planeDiscreteLowestFunctional := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ z
  rw [← Finsupp.smul_single_one (s, n) z, map_smul, map_smul]
  congr 1
  change TensorProduct.map planeDiscreteLowestFunctional r.toLinearMap
      (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n)) =
    planeDiscreteLowestFunctional (planeDiscreteBasis s n) ⊗ₜ[ℂ]
      (r ((M) 0 0) ^ k)
  rw [planeDiscreteRationalCompactCoact_basis k s n]
  simp only [planeOrthogonalPowerCoefficient, Fintype.sum_bool,
    map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_pow]
  cases s <;> cases n <;>
    simp [planeDiscreteLowestFunctional, planeDiscreteBasis,
      hr, Nat.ne_of_gt hk]

end ClassicalFPP.SectionFour.RealPlane
