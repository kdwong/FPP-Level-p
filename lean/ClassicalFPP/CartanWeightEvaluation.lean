import ClassicalFPP.RealWeightCoordinates
import Mathlib.Algebra.Lie.Weights.Cartan

/-! Evaluation of a Cartan weight in dual coordinates. -/
noncomputable section
open Module LieAlgebra LieModule
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSix

variable {M : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]

theorem cartanRoot_toLinear_injective :
    Function.Injective (fun α : h.root ↦ α.val.toLinear) := by
  intro α β he
  apply Subtype.ext
  apply Weight.ext
  intro T
  exact LinearMap.congr_fun he T

end ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionSeven
open ClassicalFPP.SectionSix

variable {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  (e : Basis I ℂ (Dual ℂ H))

theorem axis_eval (x : I → ℝ) (Y : H) (i : I) (c : ℂ)
    (hy : ∀ j, e j Y = if i = j then c else 0) :
    realCoordinateWeightMap e x Y = (x i : ℂ) * c := by
  have he := LinearMap.congr_fun (show ∑ j, e.repr (realCoordinateWeightMap e x) j • e j =
    realCoordinateWeightMap e x from e.sum_repr _) Y
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hy,
    realCoordinateWeightMap_coefficients] using he.symm

theorem pair_eval (x : I → ℝ) (Y : H) (i k : I) (c : ℂ)
    (hy : ∀ j, e j Y = (if i = j then 1 else 0) + (if k = j then c else 0)) :
    realCoordinateWeightMap e x Y = (x i : ℂ) + (x k : ℂ) * c := by
  have he := LinearMap.congr_fun (show ∑ j, e.repr (realCoordinateWeightMap e x) j • e j =
    realCoordinateWeightMap e x from e.sum_repr _) Y
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hy,
    realCoordinateWeightMap_coefficients, mul_add, Finset.sum_add_distrib] using he.symm

end ClassicalFPP.SectionSeven
