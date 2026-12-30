import SharedGK.Modules.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! The standard positive Hermitian form on finite coordinate spaces. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false

namespace ClassicalFPP

variable (I : Type*) [Fintype I]

/-- The ordinary coordinate form, transported from the existing Euclidean space. -/
def finiteCoordinateHermitianForm : (I → ℂ) →ₗ⋆[ℂ] (I → ℂ) →ₗ[ℂ] ℂ :=
  let e := (EuclideanSpace.equiv I ℂ).symm.toLinearEquiv
  ((innerₛₗ ℂ).compl₂ e.toLinearMap).comp e.toLinearMap

theorem finiteCoordinateHermitianForm_apply (u v : I → ℂ) :
    finiteCoordinateHermitianForm I u v = ∑ i, conj (u i) * v i := by
  simp [finiteCoordinateHermitianForm, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem finiteCoordinateHermitianForm_symm : (finiteCoordinateHermitianForm I).IsSymm := by
  constructor
  intro u v
  change conj ⟪(EuclideanSpace.equiv I ℂ).symm u,
    (EuclideanSpace.equiv I ℂ).symm v⟫_ℂ =
      ⟪(EuclideanSpace.equiv I ℂ).symm v, (EuclideanSpace.equiv I ℂ).symm u⟫_ℂ
  exact inner_conj_symm _ _

theorem finiteCoordinateHermitianForm_positive (u : I → ℂ) (hu : u ≠ 0) :
    0 < (finiteCoordinateHermitianForm I u u).re := by
  change 0 < (⟪(EuclideanSpace.equiv I ℂ).symm u,
    (EuclideanSpace.equiv I ℂ).symm u⟫_ℂ).re
  apply (re_inner_self_pos (𝕜 := ℂ)).mpr
  intro hz
  apply hu
  exact (EuclideanSpace.equiv I ℂ).symm.injective
    (hz.trans (EuclideanSpace.equiv I ℂ).symm.map_zero.symm)

/-- The adjoint in the same coordinates is the conjugate transpose. -/
theorem finiteCoordinateHermitianForm_mulVec (M : Matrix I I ℂ) (u v : I → ℂ) :
    finiteCoordinateHermitianForm I (M.mulVec u) v =
      finiteCoordinateHermitianForm I u (M.conjTranspose.mulVec v) := by
  rw [finiteCoordinateHermitianForm_apply, finiteCoordinateHermitianForm_apply]
  change dotProduct (star (M.mulVec u)) v = dotProduct (star u) (M.conjTranspose.mulVec v)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

end ClassicalFPP
