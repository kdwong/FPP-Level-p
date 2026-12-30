import SharedGK.Modules.Basic
import AlgebraicFPP.CompactFibreRestriction
import AlgebraicFPP.CompactFibreMoments

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open MeasureTheory TopologicalSpace SectionTen CompactHecke
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (K : CompactRealization B) (r : A →ₐc[ℝ] B)

local notation "s" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
local notation "ε" => K.complexPoints

variable [MeasurableSpace K.K] [BorelSpace K.K]

/-- On a compact real form, regular test functions detect all regular
functions which are constant on the fibres of the morphism. -/
theorem regular_moments (y : ℂ ⊗[ℝ] B)
    (he : ∀ p q : Points (ℂ ⊗[ℝ] B), pointPullback (F := ℂ) (s) p = pointPullback (s) q →
      p.ofConv y = q.ofConv y)
    (hm : ∀ a, (compactIntegral (ε) K.regular).ofConv ((s) a * y) = 0) :
    y = 0 := by
  let μ : Measure K.K :=
    Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K.K)
  letI : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure _
  let f : K.K → ℂ := fun k ↦ ((ε) k).ofConv y
  let p := imagePoint K r
  have hc : Continuous f := K.regular y
  have hp (a : A) : Continuous fun k ↦ p k a := K.continuous_real_point (r a)
  have hf (k l : K.K) (h : p k = p l) : f k = f l := he _ _ (image_points K r k l h)
  have hi (a : A) : Integrable (fun k ↦ (p k a : ℂ) * f k) μ :=
    ((Complex.continuous_ofReal.comp (hp a)).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz (a : A) : ∫ k, (p k a : ℂ) * f k ∂μ = 0 := by
    have h := hm (1 ⊗ₜ[ℝ] a)
    change ∫ k, ((ε) k).ofConv ((s) (1 ⊗ₜ[ℝ] a) * y) ∂μ = 0 at h
    simp only [map_mul,image_eval,one_mul] at h
    exact h
  apply K.separating y 0
  intro k
  change f k = ((ε) k).ofConv 0
  rw [map_zero]
  apply Complex.ext
  · apply zero_of_fibre_moments p hp (fun k ↦ (f k).re) (Complex.continuous_re.comp hc)
      (fun k l h ↦ congrArg Complex.re (hf k l h)) μ _ k
    intro a
    have h := integral_re (hi a)
    rw [hz] at h
    change (∫ k, ((p k a : ℂ) * f k).re ∂μ) = (0 : ℂ).re at h
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im,zero_mul,add_zero,sub_zero] using h
  · apply zero_of_fibre_moments p hp (fun k ↦ (f k).im) (Complex.continuous_im.comp hc)
      (fun k l h ↦ congrArg Complex.im (hf k l h)) μ _ k
    intro a
    have h := integral_im (hi a)
    rw [hz] at h
    change (∫ k, ((p k a : ℂ) * f k).im ∂μ) = (0 : ℂ).im at h
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im,zero_mul,add_zero,sub_zero] using h

end CompactQuotient
end ABPTV
end ClassicalFPP
