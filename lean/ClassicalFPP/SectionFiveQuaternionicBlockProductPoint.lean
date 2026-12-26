import ClassicalFPP.SectionFiveQuaternionicNoncompactPointTensor
import ClassicalFPP.SectionFiveQuaternionicDefiningPointBlocks
import ClassicalFPP.ProductRationalCompactIsomorphisms

/-! Algebraic-point action on the tensor product of the two block-indexed
defining representations. -/

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open Langlands.ClassicalAndExceptionalGroups Matrix TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.SectionFive

/-- The inverse of a compact block diagonal matrix has the inverses of
its two blocks. -/
theorem quaternionicCompactBlock_inverse
    {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (P : Matrix.symplecticGroup (I ⊕ J) ℂ)
    (A : Matrix.symplecticGroup I ℂ) (B : Matrix.symplecticGroup J ℂ)
    (h : (quaternionicCompactBlockCoordinates I J) P.val =
      Matrix.fromBlocks A.val 0 0 B.val) :
    (quaternionicCompactBlockCoordinates I J) (P⁻¹).val =
      Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val := by
  let E := quaternionicCompactBlockCoordinates I J
  have h₁ : E P.val * E (P⁻¹).val = 1 := by
    calc
      _ = E (P.val * (P⁻¹).val) := (map_mul E _ _).symm
      _ = E ((P * P⁻¹).val) := rfl
      _ = 1 := by rw [mul_inv_cancel]; exact map_one E
  have h₂ : E P.val *
      Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val = 1 := by
    rw [h]
    have hA : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have hB : B.val * (B⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel B)
    simp [Matrix.fromBlocks_multiply, hA, hB]
  exact Matrix.right_inv_eq_right_inv h₁ h₂

/-- The rational product coaction is the tensor of the two symplectic
point actions in block coordinates. -/
theorem quaternionicBlockProduct_atPoint (p q : ℕ)
    (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] ℂ)
    (t : (Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)) :
    let f₁ := k.comp (productCoordinateInl
      (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).toAlgHom
    let f₂ := k.comp (productCoordinateInr
      (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).toAlgHom
    let A := toSymplecticBlocks p ℂ ((quaternionicCompactUniversal p).val.map f₁)
    let B := toSymplecticBlocks q ℂ ((quaternionicCompactUniversal q).val.map f₂)
    atPoint k (productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)) t =
    TensorProduct.map A.mulVecLin B.mulVecLin t := by
  intro f₁ f₂ A B
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa [map_add] using congrArg₂ (· + ·) hx hy
  | tmul v w =>
      rw [productRationalTensor_atPoint]
      rw [quaternionicCompactBlockDefining_atPoint,
        quaternionicCompactBlockDefining_atPoint]
      rfl

end ClassicalFPP.SectionFive
