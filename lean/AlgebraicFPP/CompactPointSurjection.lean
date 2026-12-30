import AlgebraicFPP.CompactRealization
import ClassicalFPP.CompactCosets
import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.ComplexPointFamily

/-! Compact separating families exhaust the real points. -/
noncomputable section
open WithConv MeasureTheory TopologicalSpace
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV.CompactRealization
open SectionTen CompactHecke RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealization.complexPoints K

theorem real_translate_eval (g : G) (k : K.K) (a : A) :
    ((ε) k).ofConv (leftTranslate (complexPointHom A g) (1 ⊗ₜ[ℝ] a)) =
      ((g * K.point k).ofConv a : ℂ) := by
  rw [leftTranslate_eval]
  change (complexPointHom A g * complexPointHom A (K.point k)).ofConv _ = _
  rw [← map_mul]
  change complexPoint A _ (1 ⊗ₜ[ℝ] a) = _
  rw [complexPoint_tmul,one_mul]

theorem continuous_real_translate (g : G) (a : A) :
    Continuous fun k ↦ (g * K.point k).ofConv a := by
  have h := Complex.continuous_re.comp
    (K.regular (leftTranslate (complexPointHom A g) (1 ⊗ₜ[ℝ] a)))
  change Continuous (fun k ↦ (((ε) k).ofConv
    (leftTranslate (complexPointHom A g) (1 ⊗ₜ[ℝ] a))).re) at h
  simp_rw [K.real_translate_eval,Complex.ofReal_re] at h
  exact h

theorem continuous_real_point (a : A) : Continuous fun k ↦ (K.point k).ofConv a := by
  simpa only [one_mul] using K.continuous_real_translate 1 a

/-- A compact group of real points which separates all regular functions
already contains every real algebraic point. -/
theorem point_onto : Function.Surjective K.point := by
  intro g
  by_contra hn
  have hd (x y : K.K) : (K.point x).ofConv ≠ (g * K.point y).ofConv := by
    intro he
    have h := WithConv.ofConv_injective he
    exact hn ⟨x * y⁻¹,by rw [map_mul,map_inv,h,mul_inv_cancel_right]⟩
  obtain ⟨a,h₁,h₂⟩ := CompactFactor.separate_compact_families
    (fun x ↦ (K.point x).ofConv) (fun y ↦ (g * K.point y).ofConv)
    K.continuous_real_point (K.continuous_real_translate g) hd
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let μ : Measure K.K :=
    Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K.K)
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let y := (compactIntegral (ε) K.regular).ofConv
  have hy := (integral_iff K.algebraicPoints y).mp
    (compactIntegral_isLeftIntegral (ε) K.regular K.separating)
  have ht (p : G) :
      ((∫ k, (p * K.point k).ofConv a ∂μ : ℝ) : ℂ) = y (1 ⊗ₜ[ℝ] a) := by
    rw [← hy (complexPointHom A p),← integral_complex_ofReal]
    change _ = ∫ k, ((ε) k).ofConv (leftTranslate (complexPointHom A p) (1 ⊗ₜ[ℝ] a)) ∂μ
    simp_rw [K.real_translate_eval]
  have he := Complex.ofReal_injective ((ht g).trans (ht 1).symm)
  simp only [one_mul] at he
  have hu := integral_mono (μ := μ)
    ((K.continuous_real_point a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const (1/4 : ℝ)) h₁
  have hl := integral_mono (μ := μ) (integrable_const (3/4 : ℝ))
    ((K.continuous_real_translate g a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) h₂
  rw [he] at hl
  have hc := hl.trans hu
  norm_num at hc

end ClassicalFPP.ABPTV.CompactRealization
