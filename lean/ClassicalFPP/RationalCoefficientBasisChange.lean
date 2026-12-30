import SharedGK.Modules.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
import Mathlib.LinearAlgebra.Matrix.Basis

/-! Change of basis for the coefficient matrix of a rational representation. -/

noncomputable section

open Module TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.RationalComodule

variable {R C M I : Type*} [CommRing R] [CommRing C] [Algebra R C]
  [Coalgebra R C] [AddCommGroup M] [Module R M] [TauCeti.Comodule R C M]
  [Fintype I] [DecidableEq I]

/-- A change of basis conjugates the full rational coefficient matrix,
not merely its evaluations at group points. -/
theorem coefficientMatrix_change_basis (b c : Basis I R M) :
    coefficientMatrix (C := C) c =
      (c.toMatrix b).map (algebraMap R C) * coefficientMatrix (C := C) b *
        (b.toMatrix c).map (algebraMap R C) := by
  ext i j
  have he : coefficientMatrix (C := C) c i j =
      ∑ m, b.repr (c j) m •
        ∑ l, c.repr (b l) i • coefficientMatrix (C := C) b l m := by
    rw [coefficientMatrix_apply]
    change matrixCoefficientLinear (C := C) (c.coord i) (c j) = _
    conv_lhs => rw [← b.sum_repr (c j), map_sum]
    simp only [map_smul, matrixCoefficientLinear_apply, matrixCoefficient_def,
      coact_basis_eq_sum_coefficientMatrix b, map_sum, TensorProduct.map_tmul,
      TensorProduct.lid_tmul, LinearMap.id_apply, Basis.coord_apply]
  rw [he]
  simp only [Matrix.mul_apply, Matrix.map_apply, Basis.toMatrix_apply,
    Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

end ClassicalFPP.RationalComodule
