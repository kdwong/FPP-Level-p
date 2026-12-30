import ClassicalFPP.SphericalMomentsValue
import Mathlib.RingTheory.Derivation.Basic

/-! Weighted integration by parts for regular functions. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] (Λ : Module.Dual ℂ B) (z : B)

/-- Integration with the weight `z^m`. -/
def weight (m : ℕ) : Module.Dual ℂ B :=
  Λ.comp (LinearMap.mul ℂ B (z^m))

theorem weight_apply (m : ℕ) (f : B) : weight Λ z m f = Λ (z^m*f) := rfl

theorem weight_mul (m : ℕ) (f : B) :
    weight Λ z m (z*f) = weight Λ z (m+1) f := by
  rw [weight_apply,weight_apply,pow_succ,mul_assoc]

/-- Integration with mass one. -/
def average (m : ℕ) : Module.Dual ℂ B :=
  (Λ (z^m))⁻¹ • weight Λ z m

theorem average_apply (m : ℕ) (f : B) :
    average Λ z m f = (Λ (z^m))⁻¹ * Λ (z^m*f) := rfl

theorem average_one (m : ℕ) (h : Λ (z^m) ≠ 0) : average Λ z m 1 = 1 := by
  rw [average_apply,mul_one,inv_mul_cancel₀ h]

theorem derivative_power (V : Derivation ℂ B B) {r : B} (hz : V z = -(z*r)) (m : ℕ) :
    V (z^m) = -(m • (z^m*r)) := by
  cases m with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ m =>
    rw [V.leibniz_pow,Nat.succ_sub_one,hz,smul_eq_mul,mul_neg,smul_neg,pow_succ,mul_assoc]

/-- If the derivative of the weight is `-z*r`, its `m`th power
contributes `m*r` to the integration by parts identity. -/
theorem weight_derivation (V : Derivation ℂ B B) {c r : B}
    (hV : ∀ f, Λ (V f) = Λ (c*f)) (hz : V z = -(z*r)) (m : ℕ) (f : B) :
    weight Λ z m (V f) = weight Λ z m (c*f) + (m : ℂ) * weight Λ z m (r*f) := by
  have h := hV (z^m*f)
  rw [V.leibniz,derivative_power z V hz,smul_eq_mul,smul_eq_mul,mul_neg,mul_smul_comm,
    map_add,map_neg,map_nsmul,nsmul_eq_mul,mul_left_comm c,mul_left_comm f,mul_comm f] at h
  exact sub_eq_iff_eq_add.mp (by simpa only [weight_apply,sub_eq_add_neg] using h)

theorem average_derivation (V : Derivation ℂ B B) {c r : B}
    (hV : ∀ f, Λ (V f) = Λ (c*f)) (hz : V z = -(z*r)) (m : ℕ) (f : B) :
    average Λ z m (V f) = average Λ z m (c*f) + (m : ℂ) * average Λ z m (r*f) := by
  simp only [average,LinearMap.smul_apply,smul_eq_mul,weight_derivation Λ z V hV hz,
    mul_add,mul_left_comm ((Λ (z^m))⁻¹) (m : ℂ)]

end ClassicalFPP.SphericalMoments
