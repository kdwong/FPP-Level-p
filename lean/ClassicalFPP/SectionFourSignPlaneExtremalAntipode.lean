import ClassicalFPP.SectionFourPlaneOrthogonalRelations
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact
import TauCeti.Algebra.HopfAlgebra.Basic

/-! The contragredient of the oriented extremal plane coefficients. -/

noncomputable section

open Matrix TauCeti.Comodule
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "S" => HopfAlgebra.antipodeAlgHom ℂ O

private theorem planeOrthogonalGenericMatrix_map_antipode :
    (M).map (S) = Matrix.of (fun i j : Fin 2 ↦ (M) j.rev i.rev) := by
  let K : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j ↦ (M) j.rev i.rev
  have hK : (M) * K = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · change (M) 0 0 * (M) 1 1 + (M) 0 1 * (M) 1 0 = 1
      exact planeOrthogonalGenericMatrix_opposite_sum
    · change (M) 0 0 * (M) 0 1 + (M) 0 1 * (M) 0 0 = 0
      rw [mul_comm ((M) 0 1) ((M) 0 0), planeOrthogonalGenericMatrix_row_product, add_zero]
    · change (M) 1 0 * (M) 1 1 + (M) 1 1 * (M) 1 0 = 0
      rw [mul_comm ((M) 1 1) ((M) 1 0), planeOrthogonalGenericMatrix_row_product, add_zero]
    · change (M) 1 0 * (M) 0 1 + (M) 1 1 * (M) 0 0 = 1
      simpa only [add_comm, mul_comm] using planeOrthogonalGenericMatrix_opposite_sum
  let _ := definingMatrixComodule (M) planeOrthogonalGenericMatrix_comul planeOrthogonalGenericMatrix_counit
  have hM := map_antipode_mul_coefficientMatrix (C := O) (Pi.basisFun ℂ (Fin 2))
  rw [definingMatrixComodule_coefficients (M) planeOrthogonalGenericMatrix_comul
    planeOrthogonalGenericMatrix_counit] at hM
  have hS : (M).map (S) * (M) = 1 := hM
  change (M).map (S) = K
  calc
    _ = (M).map (S) * ((M) * K) := by rw [hK, Matrix.mul_one]
    _ = K := by rw [← Matrix.mul_assoc, hS, Matrix.one_mul]

private theorem planeOrthogonalGenericMatrix_antipode_det :
    (S) (M).det = (M).det := by
  rw [(S).map_det]
  change ((M).map (S)).det = _
  rw [planeOrthogonalGenericMatrix_map_antipode]
  simp only [Matrix.det_fin_two, Matrix.of_apply, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl]
  ring

/-- The antipode exchanges the two opposite circle indices and
transposes the oriented extremal coefficient. -/
theorem planeOrthogonalExtremalCoefficient_antipode (t u : Bool) :
    (S) ((M).det * planeOrthogonalPowerCoefficient 2 t u) =
      (M).det * planeOrthogonalPowerCoefficient 2 (!u) (!t) := by
  have h (i j : Fin 2) : (S) ((M) i j) = (M) j.rev i.rev :=
    congrFun (congrFun planeOrthogonalGenericMatrix_map_antipode i) j
  rw [map_mul, planeOrthogonalGenericMatrix_antipode_det]
  change (M).det * (S) (((M) (if t then 0 else 1) (if u then 0 else 1)) ^ 2) = _
  rw [map_pow, h]
  cases t <;> cases u <;> rfl

/-- The same antipode identity holds for the full matrix coefficient of
the prescribed tensor, including its order-two line character. -/
theorem planeOrthogonalExtremalTensorCoefficient_antipode
    {I B : Type*} [Fintype I] [CommRing B] [HopfAlgebra ℂ B]
    (f : I → O →ₐc[ℂ] B) (χ : GroupLike ℂ B) (hχ : (χ : B) * (χ : B) = 1)
    (t u : I → Bool) :
    let C (a b : I → Bool) :=
      (χ : B) * ∏ i, f i ((M).det * planeOrthogonalPowerCoefficient 2 (a i) (b i))
    HopfAlgebra.antipode ℂ (C t u) = C (fun i ↦ !u i) (fun i ↦ !t i) := by
  intro C
  let S' := HopfAlgebra.antipodeAlgHom ℂ B
  have hS : S' (χ : B) = (χ : B) := by
    have h1 : S' (χ : B) * (χ : B) = 1 := χ.2.antipode_mul_cancel
    calc
      S' (χ : B) = S' (χ : B) * ((χ : B) * (χ : B)) := by rw [hχ, mul_one]
      _ = (χ : B) := by rw [← mul_assoc, h1, one_mul]
  change S' ((χ : B) * ∏ i, f i ((M).det * planeOrthogonalPowerCoefficient 2 (t i) (u i))) = _
  rw [map_mul, hS, map_prod]
  change (χ : B) * (∏ i, S' (f i ((M).det * planeOrthogonalPowerCoefficient 2 (t i) (u i)))) =
    (χ : B) * ∏ i, f i ((M).det * planeOrthogonalPowerCoefficient 2 (!u i) (!t i))
  apply congrArg ((χ : B) * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [show S' (f i ((M).det * planeOrthogonalPowerCoefficient 2 (t i) (u i))) =
    f i ((S) ((M).det * planeOrthogonalPowerCoefficient 2 (t i) (u i))) from
      (BialgHomClass.map_antipode (f i) _).symm, planeOrthogonalExtremalCoefficient_antipode]

end ClassicalFPP.SectionFour.RealPlane
