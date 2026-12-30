import ClassicalFPP.SphericalMomentsOperator
import ClassicalFPP.SphericalMomentsWeights

/-! The infinitesimal and compact equivariance identities for the continued integral. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] (Λ : Module.Dual ℂ B) (z : B)

variable {x : ℂ} {φ : Module.Dual ℂ B}

/-- A change of variables fixing the weight preserves the continued integral. -/
theorem invariant (hφ : ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f))
    (e : B →ₐ[ℂ] B) (he : ∀ f, Λ (e f) = Λ f) (hz : e z = z) (f : B) :
    φ (e f) = φ f := by
  apply (hφ (e f)).unique
  apply (hφ f).congr
  intro m
  rw [average_apply,average_apply,← he (z^m*f),map_mul e,map_pow e,hz]

/-- The infinitesimal character equation is affine in the exponent.
Integration by parts at the nonnegative integers determines the result. -/
theorem infinitesimal (hφ : ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f))
    (V : Derivation ℂ B B) (c r : B)
    (hV : ∀ f, Λ (V f) = Λ (c*f)) (hz : V z = -(z*r)) (f : B) :
    φ (V f) = φ (c*f) + x * φ (r*f) := by
  apply (hφ (V f)).unique
  apply ((hφ (c*f)).add ((HasValue.parameter x).mul (hφ (r*f)))).congr
  exact fun m ↦ (average_derivation Λ z V hV hz m f).symm

/-- A parabolic element acts on the integral by its target character
if its action on functions has the stated differential expression. -/
theorem character (hφ : ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f))
    (V : Derivation ℂ B B) (c r : B)
    (hV : ∀ f, Λ (V f) = Λ (c*f)) (hz : V z = -(z*r))
    (f g : B) (χ : ℂ) (hg : g = χ • f + (c + x • r) * f - V f) :
    φ g = χ * φ f := by
  rw [hg,add_mul,smul_mul_assoc,map_sub,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,infinitesimal Λ z hφ V c r hV hz,add_sub_cancel_right]

end ClassicalFPP.SphericalMoments
