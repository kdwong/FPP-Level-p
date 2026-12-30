import ClassicalFPP.SphericalMomentsFields
import ClassicalFPP.SphericalMomentsNormalized

/-! Normalized continuation for the polar coordinate of a compact sphere. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] (Λ : Module.Dual ℂ B) (z : B)

variable {ι : Type*} [Fintype ι] (A : ι → Derivation ℂ B B) (b : ι → B)

theorem field_height (ha : ∀ i, A i z = -(b i)) (hb : ∑ i, b i * b i = z * (2-z)) :
    field A b z = -(z * (2-z)) := by
  simp only [field_apply,ha,mul_neg,Finset.sum_neg_distrib,hb]

theorem field_divergence (hΛ : ∀ i f, Λ (A i f) = 0) (hc : ∀ i, A i (b i) = z-1)
    (f : B) :
    Λ (field A b f) = Λ (((Fintype.card ι : ℂ) • (1-z))*f) := by
  rw [field_integral Λ A b hΛ]
  simp only [hc, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, ← smul_neg,
    neg_sub]

/-- The angular derivatives of the polar weight give the radial
component of the compact Laplacian. -/
theorem green (hΛ : ∀ i f, Λ (A i f) = 0) (ha : ∀ i, A i z = -(b i))
    (m : ℕ) (f : B) :
    weight Λ z (m+1) (laplacian A f) = -((m : ℂ)+1) * weight Λ z m (field A b f) := by
  rw [weight_apply,laplacian_apply,mul_neg,map_neg,Finset.mul_sum,map_sum,
    weight_apply,field_apply,Finset.mul_sum,map_sum,neg_mul,Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [skew Λ (A i) (hΛ i),(A i).leibniz_pow,Nat.add_sub_cancel,ha,smul_eq_mul,mul_neg,
    smul_neg,neg_mul,smul_mul_assoc,map_neg,neg_neg,map_nsmul,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_assoc]

/-- The power of the polar weight has a normalized integral for every
regular complex parameter. Neither completeness nor a classification
of the compact harmonics is required. -/
theorem spherical_integral [Nonempty ι] {x : ℂ} (hx : Regular (Fintype.card ι) x)
    (h1 : Λ 1 = 1) (hΛ : ∀ i f, Λ (A i f) = 0) (hf : LocallyFinite (laplacian A))
    (ha : ∀ i, A i z = -(b i)) (hb : ∑ i, b i * b i = z * (2-z))
    (hc : ∀ i, A i (b i) = z-1) :
    ∃ φ : Module.Dual ℂ B, φ 1 = 1 ∧
      ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f) :=
  compact_integral Λ z (by positivity) hx h1 hf (laplacian_integral Λ A hΛ)
    (laplacian_one A) (field A b) (field_divergence Λ z A b hΛ hc)
    (field_height z A b ha hb) (green Λ z A b hΛ ha)

end ClassicalFPP.SphericalMoments
