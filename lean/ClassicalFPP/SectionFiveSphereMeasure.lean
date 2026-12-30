import SharedGK.Modules.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Orthogonal invariance of the spherical measure used at a quaternionic end. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise

namespace ClassicalFPP.SectionFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def endSphereEquiv (e : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  e.toHomeomorph.subtype (fun x ↦ by simp)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem endSphereEquiv_coe (e : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) :
    (endSphereEquiv e x : E) = e x := rfl

theorem endSphereEquiv_measurePreserving (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (endSphereEquiv e) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  refine ⟨(endSphereEquiv e).measurable, Measure.ext (fun s hs ↦ ?_)⟩
  rw [Measure.map_apply (endSphereEquiv e).measurable hs,
    Measure.toSphere_apply' _ ((endSphereEquiv e).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' (endSphereEquiv e ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r, hr, e z, ⟨endSphereEquiv e z, hz, rfl⟩, (e.map_smul r z).symm⟩
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hx⟩
      refine ⟨r, hr, e.symm z, ⟨(endSphereEquiv e).symm z, ?_, rfl⟩, ?_⟩
      · simpa using hz
      · apply e.injective
        simpa using hx
  rw [hc]
  exact e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding _

theorem endSphere_average_comp (e : E ≃ₗᵢ[ℝ] E)
    (f : sphere (0 : E) 1 → ℝ) :
    (⨍ z, f (endSphereEquiv e z) ∂(volume : Measure E).toSphere) =
      ⨍ z, f z ∂(volume : Measure E).toSphere := by
  simp only [average_eq]
  congr 1
  exact (endSphereEquiv_measurePreserving e).integral_comp
    (endSphereEquiv e).toMeasurableEquiv.measurableEmbedding f

def endSphereMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance endSphereMeasure_probability [Nontrivial E] :
    IsProbabilityMeasure (endSphereMeasure E) where
  measure_univ := by
    simp only [endSphereMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (Measure.measure_univ_ne_zero.mpr (volume : Measure E).toSphere_ne_zero) (measure_ne_top _ _)

theorem endSphereMeasure_preserving (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (endSphereEquiv e) (endSphereMeasure E) (endSphereMeasure E) :=
  (endSphereEquiv_measurePreserving e).smul_measure _

theorem endSphere_integral_comp (e : E ≃ₗᵢ[ℝ] E)
    (f : sphere (0 : E) 1 → ℝ) :
    (∫ z, f (endSphereEquiv e z) ∂endSphereMeasure E) =
      ∫ z, f z ∂endSphereMeasure E :=
  (endSphereMeasure_preserving e).integral_comp
    (endSphereEquiv e).toMeasurableEquiv.measurableEmbedding f

theorem endSphere_integrable [Nontrivial E] {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : E) 1 → F} (hf : Continuous f) :
    Integrable f (endSphereMeasure E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

end ClassicalFPP.SectionFive
