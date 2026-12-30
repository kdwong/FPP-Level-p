import ClassicalFPP.ComplexMomentsAverage

/-! Invariance and integration by parts at regular complex exponents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] {ι : Type*} [Fintype ι]
variable (Λ : Module.Dual ℂ B) {z w : B} {T : Derivation ℂ B B}
  {E F : ι → Derivation ℂ B B} {a : ℝ}
variable {x y : ℂ} {φ : Module.Dual ℂ B}

theorem invariant (hφ : ∀ f, Value x y (fun m n ↦ normalized Λ z w m n f) (φ f))
    (σ : B →ₐ[ℂ] B) (hσ : ∀ f, Λ (σ f) = Λ f) (hz : σ z = z) (hw : σ w = w) (f : B) :
    φ (σ f) = φ f := by
  apply (hφ _).unique
  apply (hφ f).congr
  intro m n
  have hk : σ (kernel z w m n) = kernel z w m n := by
    rw [kernel,map_mul,map_pow,map_pow,hz,hw]
  rw [normalized_apply,normalized_apply,← hσ (kernel z w m n * f),map_mul σ,hk]

theorem kernel_derivation (V : Derivation ℂ B B) {r s : B}
    (hz : V z = -(z*r)) (hw : V w = -(w*s)) (m n : ℕ) :
    V (kernel z w m n) =
      -(m • (kernel z w m n * r)) - n • (kernel z w m n * s) := by
  unfold kernel
  rw [V.leibniz,derivative_power z V hz,derivative_power w V hw]
  simp only [smul_eq_mul,nsmul_eq_mul]
  ring

theorem normalized_derivation (V : Derivation ℂ B B) {c r s : B}
    (h : ∀ f, Λ (V f) = Λ (c*f)) (hz : V z = -(z*r)) (hw : V w = -(w*s))
    (m n : ℕ) (f : B) :
    normalized Λ z w m n (V f) =
      normalized Λ z w m n (c*f) +
      (m:ℂ) * normalized Λ z w m n (r*f) + (n:ℂ) * normalized Λ z w m n (s*f) := by
  let b := kernel z w m n
  have hv := h (b*f)
  rw [V.leibniz,show V b = -(m • (b*r)) - n • (b*s) from kernel_derivation V hz hw m n,
    smul_eq_mul,smul_eq_mul,mul_sub,mul_neg,mul_smul_comm,mul_smul_comm,
    mul_comm f (b*r),mul_comm f (b*s),mul_assoc b r f,mul_assoc b s f,
    mul_left_comm c,map_add,map_sub,map_neg,map_nsmul,map_nsmul,
    nsmul_eq_mul,nsmul_eq_mul] at hv
  simp only [normalized_apply]
  linear_combination (Λ b)⁻¹ * hv

theorem infinitesimal (hφ : ∀ f, Value x y (fun m n ↦ normalized Λ z w m n f) (φ f))
    (V : Derivation ℂ B B) {c r s : B} (h : ∀ f, Λ (V f) = Λ (c*f))
    (hz : V z = -(z*r)) (hw : V w = -(w*s)) (f : B) :
    φ (V f) = φ (c*f) + x * φ (r*f) + y * φ (s*f) := by
  apply (hφ _).unique
  apply (((hφ (c*f)).add ((Value.first x y).mul (hφ (r*f)))).add
    ((Value.second x y).mul (hφ (s*f)))).congr
  exact fun m n ↦ (normalized_derivation Λ V h hz hw m n f).symm

end ClassicalFPP.ComplexMoments
