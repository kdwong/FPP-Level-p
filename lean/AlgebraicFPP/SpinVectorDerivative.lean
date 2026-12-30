import AlgebraicFPP.SpinRowDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The infinitesimal action on the complexified defining module
is the skew matrix with coefficients $1,-1$ in positions $ij,ji$. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open Variation

def definingGenerator (i j : Fin n) : End ℂ (Fin n → ℂ) :=
  (LinearMap.proj j).smulRight (Pi.basisFun ℂ _ i) -
    (LinearMap.proj i).smulRight (Pi.basisFun ℂ _ j)

variable {i j : Fin n}

theorem definingGenerator_apply (v : Fin n → ℂ) :
    definingGenerator i j v =
      v j • Pi.basisFun ℂ _ i - v i • Pi.basisFun ℂ _ j := rfl

private theorem vector_basis_derivative (h : i ≠ j) (k : Fin n) :
    Derivative (fun t ↦ vectorRepresentation (coordinatePlane h (Multiplicative.ofAdd t))
      (Pi.basisFun ℂ _ k)) (definingGenerator i j (Pi.basisFun ℂ _ k)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ vectorRepresentation
      (coordinatePlane h (Multiplicative.ofAdd t)) (Pi.basisFun ℂ _ k))
      (definingGenerator i j (Pi.basisFun ℂ _ k)) 0 := by
    apply hasDerivAt_pi.mpr
    intro r
    have hv := (hasDerivAt_pi.mp
      (coordinatePlane_vector_hasDerivAt h (Pi.basisFun ℝ _ k)) r).ofReal_comp
    change HasDerivAt (fun t : ℝ ↦ complexCoordinateSpinLinear (fun _ : Fin n ↦ (-1 : ℝ))
      (coordinatePlane h (Multiplicative.ofAdd t)) (Pi.basisFun ℂ _ k) r) _ _
    simp only [complexCoordinateSpinLinear,Basis.constr_basis]
    simpa [definingGenerator_apply, vectorRotation, Pi.basisFun_apply, Pi.single_apply,
      ite_apply, apply_ite Complex.ofReal] using hv
  intro l
  exact (l.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd

theorem vector_plane_derivative (h : i ≠ j) (v : Fin n → ℂ) :
    Derivative (fun t ↦ vectorRepresentation (coordinatePlane h (Multiplicative.ofAdd t)) v)
      (definingGenerator i j v) := by
  let b := Pi.basisFun ℂ (Fin n)
  intro l
  rw [← b.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun k _ ↦
    (vector_basis_derivative h k l).const_mul (b.repr v k)

end ClassicalFPP.SectionSeven.Axes
