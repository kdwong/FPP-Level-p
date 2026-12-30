import ClassicalFPP.SphericalMomentsWeights

/-! Infinitesimal compact rotations and vector fields with regular coefficients. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] (Λ : Module.Dual ℂ B) (z : B)

variable {ι : Type*} [Fintype ι] (A : ι → Derivation ℂ B B) (b : ι → B)

/-- A vector field in terms of compact infinitesimal rotations. -/
def field : Derivation ℂ B B where
  toLinearMap := ∑ i, b i • (A i).toLinearMap
  map_one_eq_zero' := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      change b i * A i 1 = 0
      rw [(A i).map_one_eq_zero,mul_zero]
  leibniz' f g := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change b i * A i (f*g) = f * (b i * A i g) + g * (b i * A i f)
    rw [(A i).leibniz,smul_eq_mul,smul_eq_mul]
    ring

theorem field_apply (f : B) : field A b f = ∑ i, b i * A i f := by
  change (∑ i, b i • (A i).toLinearMap) f = _
  rw [LinearMap.sum_apply]
  rfl

theorem skew (V : Derivation ℂ B B) (h : ∀ f, Λ (V f) = 0) (f g : B) :
    Λ (f * V g) = -Λ (V f * g) := by
  have e := h (f*g)
  rw [V.leibniz,smul_eq_mul,smul_eq_mul,mul_comm g,map_add] at e
  exact eq_neg_of_add_eq_zero_left e

/-- The negative divergence is the sum of the negatives of the
directional derivatives of the coefficients. -/
theorem field_integral (h : ∀ i f, Λ (A i f) = 0) (f : B) :
    Λ (field A b f) = Λ ((-(∑ i, A i (b i))) * f) := by
  rw [field_apply,map_sum,neg_mul,Finset.sum_mul,map_neg,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ skew Λ (A i) (h i) (b i) f

/-- The negative sum of the squares of the indicated compact rotations. -/
def laplacian : Module.End ℂ B :=
  -(∑ i, (A i).toLinearMap.comp (A i).toLinearMap)

theorem laplacian_apply (f : B) : laplacian A f = -(∑ i, A i (A i f)) := by
  rw [laplacian,LinearMap.neg_apply,LinearMap.sum_apply]
  rfl

theorem laplacian_one : laplacian A 1 = 0 := by
  simp only [laplacian_apply,Derivation.map_one_eq_zero,map_zero,Finset.sum_const_zero,neg_zero]

theorem laplacian_integral (h : ∀ i f, Λ (A i f) = 0) (f : B) :
    Λ (laplacian A f) = 0 := by
  simp only [laplacian_apply,map_neg,map_sum,h,Finset.sum_const_zero,neg_zero]

end ClassicalFPP.SphericalMoments
