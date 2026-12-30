import ClassicalFPP.ComplexMomentsIntegral

/-! Nonvanishing of the mass at all nonnegative integral exponents. -/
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
variable (hT : ∀ f, Λ (T f) = 0)
  (hE : ∀ i f, Λ (E i f) = 0) (hF : ∀ i f, Λ (F i f) = 0)
include hT hE hF

theorem mass_right (h : Coordinates z w T E F a) (m n : ℕ) :
    (n:ℂ)*(n+a)*Λ (kernel z w m n) =
      (n:ℂ)*(m+n+a)*Λ (kernel z w m (n-1)) := by
  have hv := integral_right Λ hT hE hF h m n 1
  simp only [horizontal_unit,Derivation.map_one_eq_zero,mul_zero,map_zero,
    add_zero,mul_one] at hv
  exact sub_eq_zero.mp hv.symm

theorem mass_left (h : Coordinates z w T E F a) (m n : ℕ) :
    (m:ℂ)*(m+a)*Λ (kernel z w m n) =
      (m:ℂ)*(m+n+a)*Λ (kernel z w (m-1) n) := by
  have hv := integral_left Λ hT hE hF h m n 1
  simp only [horizontal_unit,Derivation.map_one_eq_zero,mul_zero,map_zero,
    sub_zero,mul_one] at hv
  exact sub_eq_zero.mp hv.symm

theorem mass_nonzero (h : Coordinates z w T E F a) (ha : 0 ≤ a) (h₁ : Λ 1 = 1)
    (m n : ℕ) : Λ (kernel z w m n) ≠ 0 := by
  induction n with
  | zero =>
    induction m with
    | zero => simp [kernel,h₁]
    | succ m ih =>
      have he := mass_left Λ hT hE hF h (m+1) 0
      rw [Nat.add_sub_cancel,Nat.cast_zero,add_zero] at he
      have hc : (↑(m+1):ℂ) * (↑(m+1)+a) ≠ 0 := by
        exact_mod_cast (show 0 < (↑(m+1):ℝ) * (↑(m+1)+a) by positivity).ne'
      exact right_ne_zero_of_mul (ne_of_eq_of_ne he (mul_ne_zero hc ih))
  | succ n ih =>
    have he := mass_right Λ hT hE hF h m (n+1)
    rw [Nat.add_sub_cancel] at he
    have hc : (↑(n+1):ℂ) * (m+↑(n+1)+a) ≠ 0 := by
      exact_mod_cast (show 0 < (↑(n+1):ℝ) * (m+↑(n+1)+a) by positivity).ne'
    exact right_ne_zero_of_mul (ne_of_eq_of_ne he (mul_ne_zero hc ih))

end ClassicalFPP.ComplexMoments
