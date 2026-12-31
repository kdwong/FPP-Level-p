import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixMatrixCongruence
import AlgebraicFPP.PlaneSimultaneousAxes
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Invariance of the Killing form under changes of signs and of order in a real row. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  {D : Matrix J J ℂ} (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
local notation "κ" => killingForm ℂ g

theorem invariance {U V : Matrix J J ℂ} (hu : U * V = 1) (hv : V * U = 1)
    (hd : U.transpose * D * U = D) {x y a b : g}
    (hx : V * (φ x).val * U = (φ a).val)
    (hy : V * (φ y).val * U = (φ b).val) :
    κ a b = κ x y := by
  let i := invertibleOfRightInverse U V hu
  let e := orthogonalFormCongruence D D U i hd
  let f := φ.trans (e.trans φ.symm)
  have he (z : g) : (φ (f z)).val = V * (φ z).val * U := by
    change (φ (φ.symm (e (φ z)))).val = _
    rw [LieEquiv.apply_symm_apply]
    exact orthogonalFormCongruence_val_of_inverse _ _ _ _ _ V hv _
  have h₁ : f x = a := φ.injective (Subtype.ext ((he x).trans hx))
  have h₂ : f y = b := φ.injective (Subtype.ext ((he y).trans hy))
  rw [← h₁,← h₂]
  exact killingForm_of_equiv_apply f x y

theorem permute (σ : Equiv.Perm J) (X : Matrix J J ℂ) :
    (σ⁻¹).permMatrix ℂ * X * σ.permMatrix ℂ = X.submatrix σ.symm σ.symm := by
  ext i j
  simp only [Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv,
    Equiv.Perm.inv_def,Matrix.submatrix_apply,id_eq]

theorem move_pair (σ : Equiv.Perm J) (hd : D.submatrix σ.symm σ.symm = D)
    {i j : J} {x y : g} (hx : (φ x).val = symmetricUnit i j)
    (hy : (φ y).val = symmetricUnit (σ i) (σ j)) :
    κ y y = κ x x := by
  have h : (σ⁻¹).permMatrix ℂ * (φ x).val * σ.permMatrix ℂ = (φ y).val := by
    rw [permute,hx,hy]
    exact congrArg₂ (· + ·) (submatrix_single_equiv σ.symm σ.symm i j (1:ℂ))
      (submatrix_single_equiv σ.symm σ.symm j i (1:ℂ))
  exact invariance φ (by rw [← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one])
    (by rw [← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one])
    (by rw [Matrix.transpose_permMatrix,permute,hd]) h h

#print axioms move_pair
end PairedLines
end ClassicalFPP.OrdinaryGrading
