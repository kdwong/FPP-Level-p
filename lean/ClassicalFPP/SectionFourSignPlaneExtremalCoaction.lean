import ClassicalFPP.OrdinaryDiscretePlaneTensor
import ClassicalFPP.SectionFourPlaneOrthogonalRelations

/-! The determinant twist on the extremal inducing fibre of the discrete planes. -/

noncomputable section

open Module Matrix ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

private def orientation (t : Bool) : ℂ :=
  if t then 1 else -1

private theorem orientation_sq (t : Bool) : orientation t * orientation t = 1 := by
  cases t <;> norm_num [orientation]

private theorem det_square_coefficient (t u : Bool) :
    planeOrthogonalGenericMatrix.det * planeOrthogonalPowerCoefficient 2 t u =
      (orientation t * orientation u) • planeOrthogonalPowerCoefficient 2 t u := by
  have h := planeOrthogonalGenericMatrix_det_power 2 (by omega)
    (if t then 0 else 1) (if u then 0 else 1)
  cases t <;> cases u <;>
    simpa [planeOrthogonalPowerCoefficient, orientation,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] using h

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B}

/-- The tensor of extremal circle vectors, with the negative circle
vector on each plane multiplied by minus one. -/
def orientedExtremalVector
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ) (u : I → Bool) : X.V :=
  (∏ i, orientation (u i)) • Z.basis (fun i ↦ (u i, 0))

/-- In the oriented extremal basis, the compact coaction uses the
square of each defining isotropic coefficient times the determinant
on that plane. The line character is unchanged. -/
theorem orientedExtremalVector_coact
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ) (u : I → Bool) :
    X.coact (Z.orientedExtremalVector u) = ∑ t : I → Bool,
      Z.orientedExtremalVector t ⊗ₜ[ℂ]
        ((χ : B) * ∏ i, compact i
          (planeOrthogonalGenericMatrix.det * planeOrthogonalPowerCoefficient 2 (t i) (u i))) := by
  let ε (t : I → Bool) := ∏ i, orientation (t i)
  have hε (t : I → Bool) : ε t * ε t = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [orientation_sq, Finset.prod_const_one]
  change X.coact (ε u • Z.basis (fun i ↦ (u i, 0))) = _
  rw [map_smul, Z.coaction, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have he : (∏ i, compact i
      (planeOrthogonalGenericMatrix.det * planeOrthogonalPowerCoefficient 2 (t i) (u i))) =
      (ε t * ε u) • ∏ i, compact i (planeOrthogonalPowerCoefficient 2 (t i) (u i)) := by
    calc
      _ = ∏ i, (orientation (t i) * orientation (u i)) •
          compact i (planeOrthogonalPowerCoefficient 2 (t i) (u i)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [det_square_coefficient]
        exact (compact i).toLinearMap.map_smul _ _
      _ = _ := by
        simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
        rfl
  change ε u • (Z.basis (fun i ↦ (t i, 0)) ⊗ₜ[ℂ]
      ((χ : B) * ∏ i, compact i (planeOrthogonalPowerCoefficient (2 + 2 * 0) (t i) (u i)))) =
    (ε t • Z.basis (fun i ↦ (t i, 0))) ⊗ₜ[ℂ] _
  rw [he, mul_smul_comm, TensorProduct.smul_tmul_smul, ← mul_assoc, hε, one_mul,
    TensorProduct.smul_tmul']

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization
