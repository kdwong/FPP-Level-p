import ClassicalFPP.SectionFourLemma47ComplexPlanePoints
import ClassicalFPP.SectionFourCompactPointSeparation
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.MvPolynomial.Funext

/-! Separation of the compact plane coordinate algebra by its two
Laurent components. -/

noncomputable section

open Matrix WithConv TauCeti.GeneralLinear Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.RationalComodule
open scoped Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "A" => coordinateHopfAlgebra ℂ 1
local notation "Q" => planeOrthogonalIsotropicForm
local notation "a" => M 0 0
local notation "b" => M 0 1
local notation "c" => M 1 0
local notation "d" => M 1 1
local notation "e" => a * d

private def planeSumUnit : (O : Type)ˣ where
  val := a + b
  inv := c + d
  val_inv := by
    have h₀ := planeOrthogonalGenericMatrix_column_product 0
    have h₁ := planeOrthogonalGenericMatrix_column_product 1
    linear_combination planeOrthogonalGenericMatrix_opposite_sum + h₀ + h₁
  inv_val := by
    have h₀ := planeOrthogonalGenericMatrix_column_product 0
    have h₁ := planeOrthogonalGenericMatrix_column_product 1
    linear_combination planeOrthogonalGenericMatrix_opposite_sum + h₀ + h₁

private theorem planeIdempotent_mul_self : e * e = e := by
  have h := planeOrthogonalGenericMatrix_branch 0 0
  change e * a = a at h
  exact (mul_assoc e a d).symm.trans (congrArg (fun x : O ↦ x * d) h)

private def singleMatrixUnit {S : Type} [CommRing S] (u : Sˣ) :
    Matrix.GeneralLinearGroup (Fin 1) S :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal (fun _ ↦ (u : S)))
    (by simp)

/-- Evaluation at any infinite set of nonzero numbers separates the
coordinate algebra of the one-dimensional general linear group. -/
theorem generalLinearOne_points_separate {U : Type} (z : U → ℂˣ)
    (hz : (Set.range fun u ↦ (z u : ℂ)).Infinite) (x y : A)
    (h : ∀ u, (generalLinearToPoint (R := ℂ) 1 (singleMatrixUnit (z u))).ofConv x =
      (generalLinearToPoint (R := ℂ) 1 (singleMatrixUnit (z u))).ofConv y) : x = y := by
  let E := coordinateHopfAlgebraAlgEquiv ℂ 1
  let D := (Matrix.mvPolynomialX (Fin 1) (Fin 1) ℂ).det
  obtain ⟨N, P, hP⟩ := IsLocalization.Away.surj D (E.symm (x - y))
  have hE : (x - y) * E (coordinateRingMap ℂ 1 D) ^ N = E (coordinateRingMap ℂ 1 P) := by
    simpa only [← coordinateRingMap_apply, map_mul, map_pow, AlgEquiv.apply_symm_apply]
      using congrArg E hP
  have hPev (u : U) : MvPolynomial.eval (fun _ ↦ (z u : ℂ)) P = 0 := by
    let p := (generalLinearToPoint (R := ℂ) 1 (singleMatrixUnit (z u))).ofConv
    have hp := congrArg p hE
    rw [map_mul, map_sub, h u, sub_self, zero_mul] at hp
    have hv : (fun ij : Fin 1 × Fin 1 ↦ (singleMatrixUnit (z u)).val ij.1 ij.2) =
        fun _ ↦ (z u : ℂ) := by
      funext ⟨i, j⟩
      fin_cases i
      fin_cases j
      rfl
    simpa [p, E, generalLinearToPoint_coordinateRingMap, hv, MvPolynomial.aeval_eq_eval]
      using hp.symm
  have hzero : P = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range fun u ↦ (z u : ℂ)) (fun _ ↦ hz)
    intro t ht
    obtain ⟨u, hu⟩ := ht (0, 0) (Set.mem_univ _)
    have he : t = fun _ ↦ (z u : ℂ) := funext fun k ↦ by
      rw [Subsingleton.elim k ((0, 0) : Fin 1 × Fin 1)]
      exact hu.symm
    simpa [he] using hPev u
  have hunit : IsUnit (E (coordinateRingMap ℂ 1 D) ^ N) :=
    ((IsLocalization.Away.algebraMap_isUnit (S := CoordinateRing ℂ 1) D).map E.toRingHom).pow N
  rw [hzero, map_zero, map_zero] at hE
  exact sub_eq_zero.mp (hunit.mul_left_inj.mp (hE.trans (zero_mul _).symm))

private def planeSumCoordinate : A →ₐ[ℂ] O :=
  (generalLinearToPoint (R := ℂ) 1 (singleMatrixUnit planeSumUnit)).ofConv

private def universalLineUnit : Aˣ where
  val := (generalLinearUniversalUnit 1).val 0 0
  inv := ((generalLinearUniversalUnit 1)⁻¹).val 0 0
  val_inv := by
    have h := congrArg (fun X : Matrix (Fin 1) (Fin 1) A ↦ X 0 0)
      (generalLinearUniversalUnit 1).mul_inv
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using h
  inv_val := by
    have h := congrArg (fun X : Matrix (Fin 1) (Fin 1) A ↦ X 0 0)
      (generalLinearUniversalUnit 1).inv_mul
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using h

private theorem planeSumCoordinate_unit : planeSumCoordinate (universalLineUnit : A) = a + b :=
  generalLinearToPoint_apply (R := ℂ) 1 (singleMatrixUnit planeSumUnit) 0 0

private theorem planeSumCoordinate_inv : planeSumCoordinate (↑(universalLineUnit⁻¹) : A) = c + d := by
  have h := congrArg planeSumCoordinate (Units.mul_inv universalLineUnit)
  rw [map_mul, map_one, planeSumCoordinate_unit] at h
  have hw : (a + b) * (c + d) = 1 := planeSumUnit.val_inv
  calc
    planeSumCoordinate (↑(universalLineUnit⁻¹) : A) =
        ((a + b) * (c + d)) * planeSumCoordinate (↑(universalLineUnit⁻¹) : A) := by rw [hw, one_mul]
    _ = c + d := by rw [mul_right_comm, h, one_mul]

private def planeBranchMatrix (s : Bool) : Matrix (Fin 2) (Fin 2) A :=
  if s then !![(universalLineUnit : A), 0; 0, ↑(universalLineUnit⁻¹)]
  else !![0, (universalLineUnit : A); ↑(universalLineUnit⁻¹), 0]

private def planeBranchUnit (s : Bool) : Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.mk'' (planeBranchMatrix s) (by
    cases s <;> simp [planeBranchMatrix, Matrix.det_fin_two])

private theorem planeBranch_preserves (s : Bool) :
    (planeBranchUnit s).val * (Q).map (algebraMap ℂ A) *
      (planeBranchUnit s).val.transpose = (Q).map (algebraMap ℂ A) := by
  change planeBranchMatrix s * (Q).map (algebraMap ℂ A) *
    (planeBranchMatrix s).transpose = (Q).map (algebraMap ℂ A)
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [planeBranchMatrix, planeOrthogonalIsotropicForm, Matrix.mul_apply,
      Matrix.vecMul_apply, dotProduct, Matrix.map_apply, Fin.sum_univ_two]

private def planeBranchCoordinate (s : Bool) : O →ₐ[ℂ] A :=
  bilinearStabilizerEval (A : Type) (Q) (planeBranchUnit s) (planeBranch_preserves s)

private theorem planeBranchCoordinate_matrix (s : Bool) :
    (M).map (planeBranchCoordinate s) = planeBranchMatrix s :=
  map_bilinearStabilizerGenericMatrix_eval (A : Type) (Q) (planeBranchUnit s) (planeBranch_preserves s)

/-- A point on the rotation component or its reflected translate. -/
def planeOrthogonalBranchPoint (s : Bool) (z : ℂˣ) : O →ₐ[ℂ] ℂ :=
  if s then planeOrthogonalDiagonalPoint z
  else (toConv (planeOrthogonalDiagonalPoint z) * toConv planeOrthogonalReflectionPoint).ofConv

private theorem planeOrthogonalBranchPoint_eval (s : Bool) (z : ℂˣ) :
    (generalLinearToPoint (R := ℂ) 1 (singleMatrixUnit z)).ofConv.comp (planeBranchCoordinate s) =
      planeOrthogonalBranchPoint s z := by
  let p := (generalLinearToPoint (R := ℂ) 1 (singleMatrixUnit z)).ofConv
  have hu : p (universalLineUnit : A) = (z : ℂ) :=
    generalLinearToPoint_apply (R := ℂ) 1 (singleMatrixUnit z) 0 0
  have hv : p (↑(universalLineUnit⁻¹) : A) = (↑(z⁻¹) : ℂ) := by
    change (Units.map p.toMonoidHom universalLineUnit⁻¹ : ℂˣ).val = _
    rw [map_inv, show Units.map p.toMonoidHom universalLineUnit = z from Units.ext hu]
  apply bilinearStabilizerCoordinate_ext ℂ (Q)
  change ((M).map (planeBranchCoordinate s)).map p = (M).map (planeOrthogonalBranchPoint s z)
  rw [planeBranchCoordinate_matrix]
  cases s with
  | false =>
    rw [planeOrthogonalBranchPoint, if_neg Bool.false_ne_true, planeOrthogonalPoint_mul_matrix,
      planeOrthogonalDiagonalPoint_matrix, planeOrthogonalReflectionPoint_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeBranchMatrix, planeOrthogonalDiagonalMatrix, planeOrthogonalIsotropicForm,
        Matrix.mul_apply, Fin.sum_univ_two, hu, hv]
  | true =>
    rw [planeOrthogonalBranchPoint, if_pos rfl, planeOrthogonalDiagonalPoint_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeBranchMatrix, planeOrthogonalDiagonalMatrix, hu, hv]

private def planeComponentSections : A × A →ₐ[ℂ] O where
  toFun x := e * planeSumCoordinate x.1 + (1 - e) * planeSumCoordinate x.2
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by
    change e * planeSumCoordinate (x.1 * y.1) + (1 - e) * planeSumCoordinate (x.2 * y.2) =
      (e * planeSumCoordinate x.1 + (1 - e) * planeSumCoordinate x.2) *
        (e * planeSumCoordinate y.1 + (1 - e) * planeSumCoordinate y.2)
    rw [map_mul, map_mul]
    linear_combination
      -(planeSumCoordinate x.1 - planeSumCoordinate x.2) *
      (planeSumCoordinate y.1 - planeSumCoordinate y.2) * planeIdempotent_mul_self
  map_add' x y := by
    change e * planeSumCoordinate (x.1 + y.1) + (1 - e) * planeSumCoordinate (x.2 + y.2) = _
    rw [map_add, map_add]
    ring
  commutes' z := by
    change e * planeSumCoordinate (algebraMap ℂ A z) +
      (1 - e) * planeSumCoordinate (algebraMap ℂ A z) = _
    rw [planeSumCoordinate.commutes]
    ring

private theorem planeComponentSections_comp :
    planeComponentSections.comp ((planeBranchCoordinate true).prod (planeBranchCoordinate false)) =
      AlgHom.id ℂ O := by
  apply bilinearStabilizerCoordinate_ext (O : Type) (Q)
  ext i j
  have h (s : Bool) : planeBranchCoordinate s ((M) i j) = planeBranchMatrix s i j :=
    congrArg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X i j) (planeBranchCoordinate_matrix s)
  change e * planeSumCoordinate (planeBranchCoordinate true ((M) i j)) +
    (1 - e) * planeSumCoordinate (planeBranchCoordinate false ((M) i j)) = (M) i j
  rw [h true, h false]
  have ha := planeOrthogonalGenericMatrix_branch 0 0
  have hb := planeOrthogonalGenericMatrix_branch 0 1
  have hc := planeOrthogonalGenericMatrix_branch 1 0
  have hd := planeOrthogonalGenericMatrix_branch 1 1
  change e * a = a at ha
  change (b * c) * b = b at hb
  change (c * b) * c = c at hc
  change (d * a) * d = d at hd
  have h₀ := planeOrthogonalGenericMatrix_row_product 0
  have h₁ := planeOrthogonalGenericMatrix_row_product 1
  have hop := planeOrthogonalGenericMatrix_opposite_sum
  fin_cases i <;> fin_cases j
  · change e * planeSumCoordinate (universalLineUnit : A) + (1 - e) * planeSumCoordinate 0 = a
    rw [planeSumCoordinate_unit, map_zero, mul_zero, add_zero]
    linear_combination ha + d * h₀
  · change e * planeSumCoordinate 0 + (1 - e) * planeSumCoordinate (universalLineUnit : A) = b
    rw [planeSumCoordinate_unit, map_zero, mul_zero, zero_add]
    linear_combination -ha + hb - b * hop
  · change e * planeSumCoordinate 0 + (1 - e) * planeSumCoordinate (↑(universalLineUnit⁻¹) : A) = c
    rw [planeSumCoordinate_inv, map_zero, mul_zero, zero_add]
    linear_combination -hd + hc - c * hop
  · change e * planeSumCoordinate (↑(universalLineUnit⁻¹) : A) + (1 - e) * planeSumCoordinate 0 = d
    rw [planeSumCoordinate_inv, map_zero, mul_zero, add_zero]
    linear_combination hd + a * h₁

/-- Both components of the orthogonal plane are separated by the
complex points of the diagonal torus and its reflected translate. -/
theorem planeOrthogonalAlgebraicPointsSeparate : AlgebraicPointsSeparate (O) := by
  intro x y h
  have hs (s : Bool) : planeBranchCoordinate s x = planeBranchCoordinate s y := by
    apply generalLinearAlgebraicPointsSeparate 1
    intro p
    exact h (p.comp (planeBranchCoordinate s))
  have he : ((planeBranchCoordinate true).prod (planeBranchCoordinate false)) x =
      ((planeBranchCoordinate true).prod (planeBranchCoordinate false)) y :=
    Prod.ext (hs true) (hs false)
  have hx := AlgHom.congr_fun planeComponentSections_comp x
  have hy := AlgHom.congr_fun planeComponentSections_comp y
  exact hx.symm.trans ((congrArg planeComponentSections he).trans hy)

/-- An infinite set of rotation parameters, together with its reflected
translate, separates the coordinate algebra of the orthogonal plane. -/
theorem planeOrthogonalBranchPoints_separate {U : Type} (z : U → ℂˣ)
    (hz : (Set.range fun u ↦ (z u : ℂ)).Infinite) (x y : O)
    (h : ∀ s u, planeOrthogonalBranchPoint s (z u) x = planeOrthogonalBranchPoint s (z u) y) :
    x = y := by
  have hs (s : Bool) : planeBranchCoordinate s x = planeBranchCoordinate s y := by
    apply generalLinearOne_points_separate z hz
    intro u
    exact (congrArg (fun f : O →ₐ[ℂ] ℂ ↦ f x) (planeOrthogonalBranchPoint_eval s (z u))).trans
      ((h s u).trans (congrArg (fun f : O →ₐ[ℂ] ℂ ↦ f y) (planeOrthogonalBranchPoint_eval s (z u))).symm)
  have hxy : ((planeBranchCoordinate true).prod (planeBranchCoordinate false)) x =
      ((planeBranchCoordinate true).prod (planeBranchCoordinate false)) y := Prod.ext (hs true) (hs false)
  exact (AlgHom.congr_fun planeComponentSections_comp x).symm.trans
    ((congrArg planeComponentSections hxy).trans (AlgHom.congr_fun planeComponentSections_comp y))

end ClassicalFPP.SectionFour.RealPlane
