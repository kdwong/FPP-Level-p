import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneTensorBasis
import ClassicalFPP.SectionFourPlaneOrthogonalRelations

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour.RealPlane
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

open Matrix

/-- A nonzero coefficient on the full orthogonal plane changes the
orientation by the determinant. The power must be positive. -/
theorem sign_of_plane_coefficient
    (r : planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ) (d : ℕ) (hd : 0 < d)
    (t s : Bool) (h : r (planeOrthogonalPowerCoefficient d t s) ≠ 0) :
    sign t = r planeOrthogonalGenericMatrix.det * sign s := by
  have hmul : planeOrthogonalGenericMatrix.det * planeOrthogonalPowerCoefficient d t s =
      if t = s then planeOrthogonalPowerCoefficient d t s
      else -planeOrthogonalPowerCoefficient d t s := by
    unfold planeOrthogonalPowerCoefficient
    rw [planeOrthogonalGenericMatrix_det_power _ hd]
    cases t <;> cases s <;> simp
  have he : r planeOrthogonalGenericMatrix.det = if t = s then 1 else -1 := by
    apply mul_right_cancel₀ h
    rw [← map_mul, hmul]
    split <;> simp
  rw [he]
  cases t <;> cases s <;> simp [sign]

theorem tensor_orientation {n : ℕ}
    (r : Fin n → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t s : Fin n → Bool)
    (h : ∏ i, r i (planeOrthogonalPowerCoefficient (d i) (t i) (s i)) ≠ 0)
    (i : Fin n) :
    sign (t i) = r i planeOrthogonalGenericMatrix.det * sign (s i) := by
  apply sign_of_plane_coefficient _ _ (hd i)
  intro hz
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) hz)

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
