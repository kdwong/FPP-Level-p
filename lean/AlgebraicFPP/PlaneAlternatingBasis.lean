import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAlternatingLevi

/-! Simultaneous diagonalization in the defining representation gives
the alternating coordinates of the ordinary Levi. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
variable {ι Ω g : Type} [LieRing g] [LieAlgebra ℂ g]
    {d h : ι → ℝ} {H : g}


attribute [local instance 100] LieRing.ofAssociativeRing
namespace Alternating
variable [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ}
    (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
    (hs : Dᵀ = D) {U : Matrix ι ι ℂ} (hu : U * D = 1)

open SectionSix

variable {m : Type} [LieRing m] [LieAlgebra ℂ m]
    (j : m →ₗ⁅ℂ⁆ g) (hi : Function.Injective j)
    (T : g) (hr : ∀ X, (∃ Y, j Y = X) ↔ ⁅T,X⁆ = 0)
    (Y : m) (L : (Matrix ι ι ℂ)ˣ)
    (hd : L.val * (φ T).val = Matrix.diagonal (fun i ↦ (d i:ℂ)) * L.val)
    (hh : L.val * (φ (j Y)).val = Matrix.diagonal (fun i ↦ (h i:ℂ)) * L.val)

include hi hs hu hr hd hh in
theorem simultaneous : Nonempty (SkewChart d h Y) := by
  let Q := L.invᵀ * D * L.inv
  let A := L.val * U * L.valᵀ
  have hQ : Qᵀ = Q := by
    simp only [Q,transpose_mul,transpose_transpose,hs,Matrix.mul_assoc]
  have hA : A * Q = 1 := by
    have h₀ : L.valᵀ * L.invᵀ = 1 := by rw [← transpose_mul,Units.inv_val,transpose_one]
    simp only [A,Q,←Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ L.valᵀ L.invᵀ,h₀,Matrix.mul_one,
      Matrix.mul_assoc L.val U D,hu,Matrix.mul_one,Units.val_inv]
  let r := invertibleOfRightInverse L.inv L.val (Units.inv_val L)
  let ψ := φ.trans (orthogonalFormCongruence D Q L.inv r rfl)
  have diag (X : g) (W : Matrix ι ι ℂ) (hw : L.val * (φ X).val = W * L.val) :
      (ψ X).val = W := by
    have he := orthogonalFormCongruence_val_of_inverse D Q L.inv r rfl
      L.val (Units.val_inv L) (φ X)
    exact he.trans (by rw [hw,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one])
  exact chart_nonempty ψ hQ hA j hi T hr (diag T _ hd) Y (diag (j Y) _ hh)

#print axioms simultaneous
end Alternating
end ClassicalFPP.SectionSeven.PlaneEnd
