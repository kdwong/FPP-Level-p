import ClassicalFPP.SectionFourPlaneDiscreteRationalCompact
import ClassicalFPP.SectionFourPlaneDiscreteLowestFunctional
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCircle

/-! The diagonal and reflection actions of the constructed rational
orthogonal-plane representation, including its lowest coefficient. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "J" => planeOrthogonalIsotropicForm
local notation "M" => planeOrthogonalGenericMatrix

def planeOrthogonalDiagonalMatrix (z : ℂˣ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), 0; 0, (↑(z⁻¹) : ℂ)]

private def planeOrthogonalDiagonalElement (z : ℂˣ) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (planeOrthogonalDiagonalMatrix z)
    (by simp [planeOrthogonalDiagonalMatrix, Matrix.det_fin_two])

private theorem planeOrthogonalDiagonalElement_preserves (z : ℂˣ) :
    (planeOrthogonalDiagonalElement z).val * (J).map (algebraMap ℂ ℂ) *
      (planeOrthogonalDiagonalElement z).val.transpose = (J).map (algebraMap ℂ ℂ) := by
  change planeOrthogonalDiagonalMatrix z * (J).map (algebraMap ℂ ℂ) *
    (planeOrthogonalDiagonalMatrix z).transpose = (J).map (algebraMap ℂ ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeOrthogonalDiagonalMatrix, planeOrthogonalIsotropicForm,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The diagonal orthogonal point with isotropic eigenvalues z and z inverse. -/
def planeOrthogonalDiagonalPoint (z : ℂˣ) : O →ₐ[ℂ] ℂ :=
  bilinearStabilizerEval ℂ (J) (planeOrthogonalDiagonalElement z)
    (planeOrthogonalDiagonalElement_preserves z)

theorem planeOrthogonalDiagonalPoint_matrix (z : ℂˣ) :
    (M).map (planeOrthogonalDiagonalPoint z) = planeOrthogonalDiagonalMatrix z :=
  map_bilinearStabilizerGenericMatrix_eval ℂ (J) (planeOrthogonalDiagonalElement z)
    (planeOrthogonalDiagonalElement_preserves z)

private def planeOrthogonalReflectionElement : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (J)
    (by norm_num [planeOrthogonalIsotropicForm, Matrix.det_fin_two])

private theorem planeOrthogonalReflectionElement_preserves :
    planeOrthogonalReflectionElement.val * (J).map (algebraMap ℂ ℂ) *
      planeOrthogonalReflectionElement.val.transpose = (J).map (algebraMap ℂ ℂ) := by
  change (J) * (J).map (algebraMap ℂ ℂ) * (J).transpose = (J).map (algebraMap ℂ ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeOrthogonalIsotropicForm, Matrix.mul_apply, Fin.sum_univ_two]

/-- The orientation-reversing point interchanging the two isotropic axes. -/
def planeOrthogonalReflectionPoint : O →ₐ[ℂ] ℂ :=
  bilinearStabilizerEval ℂ (J) planeOrthogonalReflectionElement
    planeOrthogonalReflectionElement_preserves

theorem planeOrthogonalReflectionPoint_matrix :
    (M).map planeOrthogonalReflectionPoint = (J) :=
  map_bilinearStabilizerGenericMatrix_eval ℂ (J) planeOrthogonalReflectionElement
    planeOrthogonalReflectionElement_preserves

/-- Each torus line of the finite compact weight pair keeps its
prescribed weight under the algebraic point action. -/
theorem planeOrthogonalWeightPair_diagonal_basis
    (d : ℕ) (hd : 0 < d) (z : ℂˣ) (s : Bool) :
    atPoint (planeOrthogonalDiagonalPoint z) (planeOrthogonalWeightPair d hd) (Pi.basisFun ℂ Bool s) =
      (if s then (z : ℂ) else (↑(z⁻¹) : ℂ)) ^ d • Pi.basisFun ℂ Bool s := by
  have hp (i j : Fin 2) : planeOrthogonalDiagonalPoint z ((M) i j) =
      planeOrthogonalDiagonalMatrix z i j :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j) (planeOrthogonalDiagonalPoint_matrix z)
  change LinearMap.tensorComponent (planeOrthogonalDiagonalPoint z).toLinearMap
    ((planeOrthogonalWeightPair d hd).coact (Pi.basisFun ℂ Bool s)) = _
  rw [planeOrthogonalWeightPair_coact_basis]
  simp only [map_sum, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
    planeOrthogonalPowerCoefficient, Fintype.sum_bool, map_pow, hp]
  cases s <;> simp [hp, planeOrthogonalDiagonalMatrix, hd.ne', inv_pow]

/-- Reflection exchanges the two weight lines of the finite compact pair. -/
theorem planeOrthogonalWeightPair_reflection_basis (d : ℕ) (hd : 0 < d) (s : Bool) :
    atPoint planeOrthogonalReflectionPoint (planeOrthogonalWeightPair d hd) (Pi.basisFun ℂ Bool s) =
      Pi.basisFun ℂ Bool (!s) := by
  have hp (i j : Fin 2) : planeOrthogonalReflectionPoint ((M) i j) = (J) i j :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j) planeOrthogonalReflectionPoint_matrix
  change LinearMap.tensorComponent planeOrthogonalReflectionPoint.toLinearMap
    ((planeOrthogonalWeightPair d hd).coact (Pi.basisFun ℂ Bool s)) = _
  have hcoeff (t : Bool) :
      planeOrthogonalReflectionPoint (planeOrthogonalPowerCoefficient d t s) =
        if t = !s then 1 else 0 := by
    rw [planeOrthogonalPowerCoefficient, map_pow, hp]
    cases t <;> cases s <;> simp [planeOrthogonalIsotropicForm, hd.ne']
  rw [planeOrthogonalWeightPair_coact_basis]
  simp only [Fintype.sum_bool]
  change planeOrthogonalReflectionPoint (planeOrthogonalPowerCoefficient d true s) •
      Pi.basisFun ℂ Bool true +
    planeOrthogonalReflectionPoint (planeOrthogonalPowerCoefficient d false s) •
      Pi.basisFun ℂ Bool false = Pi.basisFun ℂ Bool (!s)
  rw [hcoeff true, hcoeff false]
  cases s <;> simp

theorem planeDiscreteRationalCompact_atPoint_basis
    (k : ℕ) (hk : 0 < k) (p : O →ₐ[ℂ] ℂ) (s : Bool) (n : ℕ) :
    atPoint p (planeDiscreteRationalCompact k hk) (planeDiscreteBasis s n) =
      ∑ t : Bool, p (planeOrthogonalPowerCoefficient (k + 2 * n) t s) •
        planeDiscreteBasis t n := by
  change LinearMap.tensorComponent p.toLinearMap
    (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n)) = _
  rw [planeDiscreteRationalCompactCoact_basis]
  simp only [map_sum, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply]

/-- The two rational compact strings have exactly the prescribed
positive and negative integral diagonal weights. -/
theorem planeDiscreteRationalCompact_diagonal_basis
    (k : ℕ) (hk : 0 < k) (z : ℂˣ) (s : Bool) (n : ℕ) :
    atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk)
        (planeDiscreteBasis s n) =
      (if s then (z : ℂ) else (↑(z⁻¹) : ℂ)) ^ (k + 2 * n) •
        planeDiscreteBasis s n := by
  have hp (i j : Fin 2) : planeOrthogonalDiagonalPoint z ((M) i j) =
      planeOrthogonalDiagonalMatrix z i j :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j)
      (planeOrthogonalDiagonalPoint_matrix z)
  have hd : k + 2 * n ≠ 0 := by omega
  rw [planeDiscreteRationalCompact_atPoint_basis]
  simp only [planeOrthogonalPowerCoefficient, Fintype.sum_bool, map_pow, hp]
  cases s <;>
    simp [planeOrthogonalDiagonalMatrix, hd, Nat.ne_of_gt hk]

/-- Reflection exchanges the actual existing two discrete-series strings. -/
theorem planeDiscreteRationalCompact_reflection_basis
    (k : ℕ) (hk : 0 < k) (s : Bool) (n : ℕ) :
    atPoint planeOrthogonalReflectionPoint (planeDiscreteRationalCompact k hk)
      (planeDiscreteBasis s n) = planeDiscreteBasis (!s) n := by
  have hp (i j : Fin 2) : planeOrthogonalReflectionPoint ((M) i j) = (J) i j :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j)
      planeOrthogonalReflectionPoint_matrix
  have hd : k + 2 * n ≠ 0 := by omega
  rw [planeDiscreteRationalCompact_atPoint_basis]
  simp only [planeOrthogonalPowerCoefficient, Fintype.sum_bool, map_pow, hp]
  cases s <;>
    simp [planeOrthogonalIsotropicForm, hd, Nat.ne_of_gt hk]

theorem planeDiscreteRationalCompact_reflection
    (k : ℕ) (hk : 0 < k) :
    atPoint planeOrthogonalReflectionPoint (planeDiscreteRationalCompact k hk) =
      planeDiscreteReflection := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  change atPoint planeOrthogonalReflectionPoint (planeDiscreteRationalCompact k hk)
    (planeDiscreteBasis s n) = planeDiscreteReflection (planeDiscreteBasis s n)
  rw [planeDiscreteRationalCompact_reflection_basis, planeDiscreteReflection_basis]

/-- The existing lowest functional has the required full diagonal
character under the rational compact action. -/
theorem planeDiscreteLowestFunctional_diagonal
    (k : ℕ) (hk : 0 < k) (z : ℂˣ) :
    planeDiscreteLowestFunctional.comp
        (atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk)) =
      (z : ℂ) ^ k • planeDiscreteLowestFunctional := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  change planeDiscreteLowestFunctional
      (atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk)
        (planeDiscreteBasis s n)) =
    (z : ℂ) ^ k * planeDiscreteLowestFunctional (planeDiscreteBasis s n)
  rw [planeDiscreteRationalCompact_diagonal_basis, map_smul]
  cases s <;> cases n <;>
    simp [planeDiscreteLowestFunctional, planeDiscreteBasis]

end ClassicalFPP.SectionFour.RealPlane
