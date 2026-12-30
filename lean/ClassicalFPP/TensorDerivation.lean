import SharedGK.Modules.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.Complex.Basic

/-! Scalar extension of derivations along a commutative complex algebra. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.TensorDerivation

variable {S B : Type*} [CommRing S] [Algebra ℂ S] [CommRing B] [Algebra ℂ B]

/-- A derivation acts on the first factor and kills the coefficient algebra. -/
def rTensor (D : Derivation ℂ S S) : Derivation ℂ (S ⊗[ℂ] B) (S ⊗[ℂ] B) where
  toLinearMap := D.toLinearMap.rTensor B
  map_one_eq_zero' := by
    change D.toLinearMap.rTensor B ((1 : S) ⊗ₜ[ℂ] (1 : B)) = 0
    rw [LinearMap.rTensor_tmul]
    simp
  leibniz' x y := by
    change D.toLinearMap.rTensor B (x * y) =
      x * D.toLinearMap.rTensor B y + y * D.toLinearMap.rTensor B x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz =>
      simp only [add_mul, map_add, mul_add, hx, hz]
      abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz =>
        simp only [mul_add, map_add, add_mul, hy, hz]
        abel
      | tmul c e =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm e b]

@[simp] theorem rTensor_tmul (D : Derivation ℂ S S) (a : S) (b : B) :
    rTensor D (a ⊗ₜ[ℂ] b) = D a ⊗ₜ[ℂ] b := rfl

private def rTensorLinear : Derivation ℂ S S →ₗ[ℂ]
    Derivation ℂ (S ⊗[ℂ] B) (S ⊗[ℂ] B) where
  toFun := rTensor
  map_add' D E := by
    apply Derivation.ext
    intro z
    change (D.toLinearMap + E.toLinearMap).rTensor B z = _
    rw [LinearMap.rTensor_add, LinearMap.add_apply]
    rfl
  map_smul' c D := by
    apply Derivation.ext
    intro z
    change (c • D.toLinearMap).rTensor B z = _
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply]
    rfl

/-- A derivation with coefficients in $B$ acts on the scalar extension. -/
def scalarExtension : (Derivation ℂ S S) ⊗[ℂ] B →ₗ[ℂ]
    Derivation ℂ (S ⊗[ℂ] B) (S ⊗[ℂ] B) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun D b ↦ ((1 : S) ⊗ₜ[ℂ] b) • rTensorLinear D)
      (fun D E b ↦ by rw [map_add, smul_add])
      (fun c D b ↦ by rw [map_smul, smul_comm])
      (fun D b c ↦ by rw [TensorProduct.tmul_add, add_smul])
      (fun c D b ↦ by rw [TensorProduct.tmul_smul, smul_assoc]))

@[simp] theorem scalarExtension_tmul (D : Derivation ℂ S S) (b : B) (a : S) (c : B) :
    scalarExtension (D ⊗ₜ[ℂ] b) (a ⊗ₜ[ℂ] c) = D a ⊗ₜ[ℂ] (b * c) := by
  simp only [scalarExtension, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Derivation.smul_apply]
  change ((1 : S) ⊗ₜ[ℂ] b) * (D a ⊗ₜ[ℂ] c) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end ClassicalFPP.TensorDerivation
