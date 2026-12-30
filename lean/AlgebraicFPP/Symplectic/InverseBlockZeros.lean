import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Inversion preserves the block support of a regular matrix. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP

theorem block_inverse_zero {I J R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (b : I → J) (M : Matrix.GeneralLinearGroup I R)
    (h : ∀ i j, b i ≠ b j → M.val i j = 0) (i j : I) (hij : b i ≠ b j) :
    (M⁻¹).val i j = 0 := by
  let d : I → R := fun k ↦ if b k = b i then 1 else 0
  have he : Matrix.diagonal d * M.val = M.val * Matrix.diagonal d := by
    apply Matrix.ext
    intro x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hc : b x = b y
    · simp only [d,hc,mul_comm]
    · rw [h _ _ hc,mul_zero,zero_mul]
  have hi : Matrix.diagonal d * (M⁻¹).val = (M⁻¹).val * Matrix.diagonal d := by
    calc
      _ = ((M⁻¹).val * M.val) * (Matrix.diagonal d * (M⁻¹).val) := by
        rw [show (M⁻¹).val * M.val = 1 from M.inv_val,one_mul]
      _ = (M⁻¹).val * ((M.val * Matrix.diagonal d) * (M⁻¹).val) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [← he, Matrix.mul_assoc (Matrix.diagonal d),show M.val * (M⁻¹).val = 1 from M.val_inv, mul_one]
  have e := congrArg (fun X : Matrix I I R ↦ X i j) hi
  simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal,d,if_pos rfl,if_true,if_neg (Ne.symm hij),
    one_mul,mul_zero] using e

theorem block_inverse_map_zero {I J R S : Type} [Fintype I] [DecidableEq I]
    [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (b : I → J) (M : Matrix.GeneralLinearGroup I R) (r : R →ₐ[ℂ] S)
    (h : ∀ i j, b i ≠ b j → r (M.val i j) = 0) (i j : I) (hij : b i ≠ b j) :
    r ((M⁻¹).val i j) = 0 :=
  block_inverse_zero b (Units.map r.mapMatrix.toMonoidHom M) h i j hij

end ClassicalFPP
