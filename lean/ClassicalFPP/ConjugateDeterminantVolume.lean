import ClassicalFPP.ConjugateExteriorPower
import ClassicalFPP.ExteriorDirectSumDeterminant
import Mathlib.Algebra.Star.Module

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

variable {A C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

/-- Conjugating a scalar coordinate after a conjugate-linear inverse gives a linear coordinate. -/
def conjugateLineCoordinate (e : A ≃ₛₗ[starRingEnd ℂ] C) (φ : A ≃ₗ[ℂ] ℂ) : C ≃ₗ[ℂ] ℂ :=
  (e.symm.trans φ).trans (starLinearEquiv ℂ)

@[simp] theorem conjugateLineCoordinate_apply (e : A ≃ₛₗ[starRingEnd ℂ] C)
    (φ : A ≃ₗ[ℂ] ℂ) (x : A) : conjugateLineCoordinate e φ (e x) = conj (φ x) := by
  simp only [conjugateLineCoordinate, LinearEquiv.trans_apply, e.symm_apply_apply]
  rfl

/-- A coordinate on a line gives the dual coordinate by evaluation on its unit vector. -/
def dualLineCoordinate (φ : A ≃ₗ[ℂ] ℂ) : Module.Dual ℂ A ≃ₗ[ℂ] ℂ :=
  φ.symm.dualMap.trans (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ)

@[simp] theorem dualLineCoordinate_apply (φ : A ≃ₗ[ℂ] ℂ) (ω : Module.Dual ℂ A) :
    dualLineCoordinate φ ω = ω (φ.symm 1) := rfl

@[simp] theorem dualLineCoordinate_symm_one (φ : A ≃ₗ[ℂ] ℂ) :
    (dualLineCoordinate φ).symm 1 = φ.toLinearMap := by
  apply (dualLineCoordinate φ).injective
  rw [LinearEquiv.apply_symm_apply, dualLineCoordinate_apply]
  exact (φ.apply_symm_apply 1).symm

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The determinant coordinate on a paired direct sum, normalized by a specified
coordinate on the second determinant line. -/
def pairedDeterminantCoordinate {n : ℕ} (E : (U × V) ≃ₗ[ℂ] W)
    (bU : Module.Basis (Fin n) ℂ U) (bV : Module.Basis (Fin n) ℂ V)
    (c : V ≃ₛₗ[starRingEnd ℂ] U) (φ : (⋀[ℂ]^n V) ≃ₗ[ℂ] ℂ) :
    (⋀[ℂ]^(n + n) W) ≃ₗ[ℂ] ℂ :=
  (exteriorSumEquivOfBases E bU bV).symm.trans
    ((TensorProduct.congr (conjugateLineCoordinate (conjugateExteriorEquiv c n) φ) φ).trans
      (TensorProduct.lid ℂ ℂ))

/-- The normalized volume pairs the actual conjugate exterior vector with the
second exterior vector by the positive scalar line pairing. -/
theorem pairedDeterminantCoordinate_pair {n : ℕ} (E : (U × V) ≃ₗ[ℂ] W)
    (bU : Module.Basis (Fin n) ℂ U) (bV : Module.Basis (Fin n) ℂ V)
    (c : V ≃ₛₗ[starRingEnd ℂ] U) (φ : (⋀[ℂ]^n V) ≃ₗ[ℂ] ℂ)
    (x y : ⋀[ℂ]^n V) :
    pairedDeterminantCoordinate E bU bV c φ
        (exteriorSumMap E n n (conjugateExteriorEquiv c n x ⊗ₜ[ℂ] y)) = conj (φ x) * φ y := by
  rw [← exteriorSumEquivOfBases_apply E bU bV]
  change TensorProduct.lid ℂ ℂ
    (TensorProduct.congr (conjugateLineCoordinate (conjugateExteriorEquiv c n) φ) φ
      ((exteriorSumEquivOfBases E bU bV).symm
        (exteriorSumEquivOfBases E bU bV (conjugateExteriorEquiv c n x ⊗ₜ[ℂ] y)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    conjugateLineCoordinate_apply, smul_eq_mul]

end ClassicalFPP
