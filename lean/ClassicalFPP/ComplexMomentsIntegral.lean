import ClassicalFPP.ComplexMomentsRadial

/-! Integration by parts on the complex sphere. -/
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

/-- Composition of the two transverse derivatives, summed over the
complex coordinates orthogonal to the distinguished one. -/
def horizontal (E F : ι → Derivation ℂ B B) : Module.End ℂ B :=
  ∑ i, (F i).toLinearMap.comp (E i).toLinearMap

theorem horizontal_apply (f : B) :
    horizontal E F f = ∑ i, F i (E i f) := by
  rw [horizontal,LinearMap.sum_apply]
  rfl

theorem horizontal_unit : horizontal E F 1 = 0 := by
  simp [horizontal_apply,Derivation.map_one_eq_zero]

theorem transpose_derivation (h : ∀ f, Λ (T f) = 0) (u f : B) :
    Λ (u * T f) = -Λ (T u * f) := by
  have he := h (u*f)
  rw [T.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,map_add] at he
  exact eq_neg_of_add_eq_zero_left he

variable (hT : ∀ f, Λ (T f) = 0)
  (hE : ∀ i f, Λ (E i f) = 0) (hF : ∀ i f, Λ (F i f) = 0)

include hE hF in
theorem transpose_horizontal (u f : B) :
    Λ (u * horizontal E F f) = Λ ((∑ i, E i (F i u)) * f) := by
  rw [horizontal_apply,Finset.mul_sum,Finset.sum_mul,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_derivation Λ (hF i),transpose_derivation Λ (hE i),neg_neg]

include hT hE hF in
theorem transpose_radial (u f : B) (c : ℂ) :
    Λ (u * horizontal E F f) + c * Λ (u * T f) =
      Λ (((∑ i, E i (F i u)) - c • T u) * f) := by
  rw [transpose_horizontal Λ hE hF,transpose_derivation Λ hT,sub_mul,smul_mul_assoc,
    map_sub,map_smul,smul_eq_mul,mul_neg,sub_eq_add_neg]

include hT hE hF in
theorem integral_right (h : Coordinates z w T E F a) (m n : ℕ) (f : B) :
    Λ (kernel z w m n * horizontal E F f) + (n:ℂ) * Λ (kernel z w m n * T f) =
      (n:ℂ)*(n+a)*Λ (kernel z w m n * f) -
      (n:ℂ)*(m+n+a)*Λ (kernel z w m (n-1) * f) := by
  rw [transpose_radial Λ hT hE hF,h.right,sub_mul,smul_mul_assoc,smul_mul_assoc,
    map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

include hT hE hF in
theorem integral_left (h : Coordinates z w T E F a) (m n : ℕ) (f : B) :
    Λ (kernel z w m n * horizontal E F f) - ((m:ℂ)+a) * Λ (kernel z w m n * T f) =
      (m:ℂ)*(m+a)*Λ (kernel z w m n * f) -
      (m:ℂ)*(m+n+a)*Λ (kernel z w (m-1) n * f) := by
  rw [sub_eq_add_neg,← neg_mul,transpose_radial Λ hT hE hF,neg_smul,sub_neg_eq_add,
    h.left,sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul]

end ClassicalFPP.ComplexMoments
