import ClassicalFPP.SectionFourLemma47PlanePointSeparation
import ClassicalFPP.SectionFourPlaneIsotropicConjugation
import ClassicalFPP.FiniteCoordinateTensor

/-! Universal defining matrices for the one- and two-dimensional split
compact factors. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open scoped Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The coordinate algebra of the two signs. -/
abbrev orthogonalLineCoordinate := ℂ × ℂ

/-- The universal sign, with value $1$ and $-1$ on its two points. -/
def orthogonalLineGenericSign : orthogonalLineCoordinate := (1, -1)

theorem orthogonalLineGenericSign_square : orthogonalLineGenericSign ^ 2 = 1 := by
  ext <;> norm_num [orthogonalLineGenericSign]

theorem orthogonalLinePointsSeparate : AlgebraicPointsSeparate orthogonalLineCoordinate := by
  intro x y h
  exact Prod.ext (h (AlgHom.fst ℂ ℂ ℂ)) (h (AlgHom.snd ℂ ℂ ℂ))

section Line

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (x : B) (hx : x ^ 2 = 1)

private def signIdempotent : B :=
  algebraMap ℂ B (1 / 2) * (1 + x)

private theorem signIdempotent_spec : 2 * signIdempotent x = 1 + x := by
  have h : (2 : B) * algebraMap ℂ B (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul]
    norm_num
  rw [signIdempotent, ← mul_assoc, h, one_mul]

include hx in
private theorem signIdempotent_mul_self : signIdempotent x * signIdempotent x = signIdempotent x := by
  have h₂ : IsUnit (2 : B) := by
    rw [← map_ofNat (algebraMap ℂ B) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map _
  apply ((h₂.mul h₂).mul_right_inj).mp
  have h := signIdempotent_spec x
  linear_combination (2 * signIdempotent x + 1 + x - 2) * h + hx

/-- A square-one element specifies a point of the sign group. -/
def orthogonalLineCoordinateEval (hx : x ^ 2 = 1) : orthogonalLineCoordinate →ₐ[ℂ] B where
  toFun z := signIdempotent x * algebraMap ℂ B z.1 + (1 - signIdempotent x) * algebraMap ℂ B z.2
  map_one' := by simp
  map_zero' := by simp
  map_mul' z v := by
    change signIdempotent x * algebraMap ℂ B (z.1 * v.1) +
      (1 - signIdempotent x) * algebraMap ℂ B (z.2 * v.2) = _
    rw [map_mul, map_mul]
    linear_combination
      -(algebraMap ℂ B z.1 - algebraMap ℂ B z.2) *
        (algebraMap ℂ B v.1 - algebraMap ℂ B v.2) * signIdempotent_mul_self x hx
  map_add' z v := by
    change signIdempotent x * algebraMap ℂ B (z.1 + v.1) +
      (1 - signIdempotent x) * algebraMap ℂ B (z.2 + v.2) = _
    rw [map_add, map_add]
    ring
  commutes' z := by
    change signIdempotent x * algebraMap ℂ B z +
      (1 - signIdempotent x) * algebraMap ℂ B z = _
    ring

theorem orthogonalLineCoordinateEval_sign :
    orthogonalLineCoordinateEval x hx orthogonalLineGenericSign = x := by
  change signIdempotent x * algebraMap ℂ B 1 + (1 - signIdempotent x) * algebraMap ℂ B (-1) = x
  rw [map_one, map_neg, map_one]
  linear_combination signIdempotent_spec x

end Line

namespace RealPlane

variable {B : Type} [CommRing B] [Algebra ℂ B]
local notation "S" => planeIsotropicChange.map (algebraMap ℂ B)
local notation "T" => planeIsotropicChangeInverse.map (algebraMap ℂ B)
local notation "J" => planeOrthogonalIsotropicForm.map (algebraMap ℂ B)

/-- In the real plane basis the universal matrix preserving the
isotropic form is orthogonal. -/
theorem planeIsotropicChange_reverse_preserves (Y : Matrix (Fin 2) (Fin 2) B)
    (hY : Y * (J) * Y.transpose = J) :
    (S * Y * T).transpose * (S * Y * T) = 1 := by
  have hTS : (T) * (S) = 1 := planeIsotropicChange_scalar_inverse
  have hJ : (S) * (J) * (S).transpose = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) B) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.map (algebraMap ℂ B))
      planeIsotropicChange_form
    have he : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map (algebraMap ℂ B) =
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) B) := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
      congr 1
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) B ↦ M i j)
        (Matrix.map_one (algebraMap ℂ B) (map_zero _) (map_one _))
    simpa only [Matrix.map_mul, Matrix.transpose_map, he] using h
  have hT : (T) * ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) B)) * (T).transpose = J := by
    rw [← hJ]
    simp only [← Matrix.mul_assoc, hTS, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hTS, Matrix.transpose_one, Matrix.mul_one]
  apply mul_eq_one_comm.mp
  apply smul_right_injective (M := Matrix (Fin 2) (Fin 2) B) (by norm_num : (2 : ℂ) ≠ 0)
  calc
    _ = (S) * (Y * (T * ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) B)) * (T).transpose) *
        Y.transpose) * (S).transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) B) := by rw [hT, hY, hJ]

end RealPlane

end ClassicalFPP.SectionFour
