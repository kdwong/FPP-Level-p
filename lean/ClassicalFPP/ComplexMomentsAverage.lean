import ClassicalFPP.ComplexMomentsMass
import ClassicalFPP.ComplexMomentsDual

/-! The normalized moments satisfy the bidegree recurrence. -/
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

def normalized (z w : B) (m n : ℕ) : Module.Dual ℂ B :=
  (Λ (kernel z w m n))⁻¹ • Λ.comp (LinearMap.mul ℂ B (kernel z w m n))

theorem normalized_apply (m n : ℕ) (f : B) :
    normalized Λ z w m n f = (Λ (kernel z w m n))⁻¹ * Λ (kernel z w m n * f) := rfl

private theorem rescale {u v b c e r s : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : e*u = c*v) (hy : b = e*r-c*s) :
    u⁻¹ * b = e * (u⁻¹ * r - v⁻¹ * s) := by
  rw [hy]
  field_simp
  <;> linear_combination s * h

variable (hT : ∀ f, Λ (T f) = 0)
  (hE : ∀ i f, Λ (E i f) = 0) (hF : ∀ i f, Λ (F i f) = 0)
include hT hE hF

theorem normalized_recurs (h : Coordinates z w T E F a) (ha : 0 ≤ a) (h₁ : Λ 1 = 1) :
    Recurs a (horizontal E F).dualMap T.toLinearMap.dualMap (normalized Λ z w) := by
  have hn := mass_nonzero Λ hT hE hF h ha h₁
  constructor
  · ext f
    change normalized Λ z w 0 0 (T f) = 0
    simp [normalized_apply,kernel,hT]
  · intro m n
    ext f
    change normalized Λ z w m n (horizontal E F f) + (n:ℂ)*normalized Λ z w m n (T f) =
      (n:ℂ)*(n+a)*(normalized Λ z w m n f - normalized Λ z w m (n-1) f)
    simp only [normalized_apply]
    rw [mul_left_comm (n:ℂ) (Λ (kernel z w m n))⁻¹,← mul_add]
    exact rescale (hn m n) (hn m (n-1)) (mass_right Λ hT hE hF h m n)
      (integral_right Λ hT hE hF h m n f)
  intro m n
  ext f
  change normalized Λ z w m n (horizontal E F f) - ((m:ℂ)+a)*normalized Λ z w m n (T f) =
    (m:ℂ)*(m+a)*(normalized Λ z w m n f - normalized Λ z w (m-1) n f)
  simp only [normalized_apply]
  rw [mul_left_comm ((m:ℂ)+a) (Λ (kernel z w m n))⁻¹,← mul_sub]
  exact rescale (hn m n) (hn (m-1) n) (mass_left Λ hT hE hF h m n)
    (integral_left Λ hT hE hF h m n f)

/-- The continued functional is normalized at the constant function. -/
theorem integral (h : Coordinates z w T E F a) (ha : 0 ≤ a) (h₁ : Λ 1 = 1)
    (hl : FiniteOrbits (horizontal E F) T.toLinearMap)
    {x y : ℂ} (hx : Regular (a+1) x) (hy : Regular (a+1) y) :
    ∃ φ : Module.Dual ℂ B, φ 1 = 1 ∧ ∀ f, Value x y (fun m n ↦ normalized Λ z w m n f) (φ f) := by
  obtain ⟨φ,hφ,_⟩ := continued_dual ha hx hy hl _
    (normalized_recurs Λ hT hE hF h ha h₁)
  refine ⟨φ,(hφ 1).unique ?_,hφ⟩
  apply (Value.const x y 1).congr
  intro m n
  rw [normalized_apply,mul_one,inv_mul_cancel₀ (mass_nonzero Λ hT hE hF h ha h₁ m n)]

end ClassicalFPP.ComplexMoments
