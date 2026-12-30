import ClassicalFPP.SphericalMomentsWeights
import ClassicalFPP.SphericalMomentsRatio
import Mathlib.Tactic.LinearCombination

/-! The radial equation for powers of one minus the polar coordinate. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] (Λ : Module.Dual ℂ B) (z : B)

variable {d : ℝ} {D : Module.End ℂ B}

/-- The coefficient of the preceding power of the weight. -/
def previous (d : ℝ) (m : ℕ) : ℂ :=
  ((m : ℂ) + 1) * (2*m + d)

theorem previous_ne_zero (hd : 0 < d) (m : ℕ) : previous d m ≠ 0 := by
  have h : 0 < ((m : ℝ) + 1) * (2*m+d) := by positivity
  unfold previous
  exact_mod_cast h.ne'

/-- Integration by parts for the radial component of the Laplacian. -/
theorem radial (V : Derivation ℂ B B)
    (hV : ∀ f, Λ (V f) = Λ (((d : ℂ) • (1-z))*f))
    (hz : V z = -(z*(2-z)))
    (hD : ∀ m f, weight Λ z (m+1) (D f) = -((m : ℂ)+1) * weight Λ z m (V f))
    (m : ℕ) (f : B) :
    weight Λ z (m+1) (D f) =
      eigen d (m+1) * weight Λ z (m+1) f - previous d m * weight Λ z m f := by
  rw [hD,weight_derivation Λ z V hV hz,smul_mul_assoc,map_smul,smul_eq_mul,
    sub_mul,one_mul,map_sub,sub_mul,two_mul,map_sub,map_add,weight_mul]
  unfold eigen previous
  rw [Nat.cast_add,Nat.cast_one]
  ring

variable {Λ z}

theorem mass_step (h1 : D 1 = 0)
    (h : ∀ m f, weight Λ z (m+1) (D f) =
      eigen d (m+1) * weight Λ z (m+1) f - previous d m * weight Λ z m f) (m : ℕ) :
    eigen d (m+1) * Λ (z^(m+1)) = previous d m * Λ (z^m) := by
  have e := h m 1
  rw [h1,map_zero,weight_apply,weight_apply,mul_one,mul_one] at e
  exact sub_eq_zero.mp e.symm

theorem mass_ne_zero (hd : 0 < d) (hΛ : Λ 1 = 1)
    (h : ∀ m : ℕ, eigen d (m+1) * Λ (z^(m+1)) = previous d m * Λ (z^m)) (m : ℕ) :
    Λ (z^m) ≠ 0 := by
  induction m with
  | zero => rw [pow_zero,hΛ]; exact one_ne_zero
  | succ m ih =>
    exact right_ne_zero_of_mul (by rw [h m]; exact mul_ne_zero (previous_ne_zero hd m) ih :
      eigen d (m+1) * Λ (z^(m+1)) ≠ 0)

end ClassicalFPP.SphericalMoments
