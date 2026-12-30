import ClassicalFPP.SphericalMomentsRadial
import ClassicalFPP.SphericalMomentsOperator

/-! Normalized Mellin integrals for a compact spherical coordinate. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] (Λ : Module.Dual ℂ B) (z : B)

variable {d : ℝ} {D : Module.End ℂ B}

private theorem normalized_step {a b u v c e y : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : e*a = c*b) (hy : y = e*u-c*v) :
    a⁻¹ * y = e * (a⁻¹ * u - b⁻¹ * v) := by
  rw [hy]
  field_simp
  <;> linear_combination v * h

/-- Dividing by the mass gives a recurrence with the same scalar on
both terms. -/
theorem average_recurrence (h0 : ∀ f, Λ (D f) = 0) (h1 : D 1 = 0)
    (hne : ∀ m : ℕ, Λ (z^m) ≠ 0)
    (h : ∀ m f, weight Λ z (m+1) (D f) =
      eigen d (m+1) * weight Λ z (m+1) f - previous d m * weight Λ z m f)
    (m : ℕ) (f : B) :
    average Λ z m (D f) = eigen d m * (average Λ z m f - average Λ z (m-1) f) := by
  cases m with
  | zero => simp [average_apply,h0,eigen]
  | succ m =>
    rw [Nat.succ_sub_one]
    exact normalized_step (hne (m+1)) (hne m) (mass_step h1 h m) (h m f)

/-- The normalized compact integral has a unique value, by rational
continuation, at each parameter away from the possible poles. -/
theorem compact_integral {x : ℂ} (hd : 0 < d) (hx : Regular d x)
    (hΛ : Λ 1 = 1) (hf : LocallyFinite D) (h0 : ∀ f, Λ (D f) = 0) (h1 : D 1 = 0)
    (V : Derivation ℂ B B) (hV : ∀ f, Λ (V f) = Λ (((d : ℂ) • (1-z))*f))
    (hz : V z = -(z*(2-z)))
    (hD : ∀ m f, weight Λ z (m+1) (D f) = -((m : ℂ)+1) * weight Λ z m (V f)) :
    ∃ φ : Module.Dual ℂ B, φ 1 = 1 ∧
      ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f) := by
  have h := radial Λ z V hV hz hD
  have hne := mass_ne_zero hd hΛ (mass_step h1 h)
  obtain ⟨φ,hφ,_⟩ := continuation hd hx hf (average_recurrence Λ z h0 h1 hne h)
  refine ⟨φ,(hφ 1).unique ?_,hφ⟩
  exact (HasValue.const x 1).congr fun m ↦ (average_one Λ z m (hne m)).symm

end ClassicalFPP.SphericalMoments
