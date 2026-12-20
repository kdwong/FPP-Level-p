import ClassicalFPP.SectionFiveQuaternionicEnd

/-! Injectivity and dimension of the quaternionic spherical coefficient space. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

instance endSphereMeasure_openPos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    (endSphereMeasure E).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

omit [NeZero d] in
theorem endQuaternion_single (i j : Fin d) :
    endQuaternion (EuclideanSpace.single (j, 0) 1) i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i
    ext <;> norm_num [endQuaternion, PiLp.single_apply, Prod.mk.injEq, Fin.ext_iff]
  · ext <;> simp [endQuaternion, Prod.mk.injEq, h]

theorem endQuaternionInsertion_injective :
    Function.Injective (endQuaternionInsertion (d := d)) := by
  intro v u h
  have hc : (∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (v i)) =
      ∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (u i) := by
    apply ContinuousMap.toLp_injective (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E)
    simpa [endQuaternionInsertion_apply, endQuaternionLp, map_sum] using h
  funext j
  let z : S := ⟨EuclideanSpace.single (j, 0) 1, by simp⟩
  have hz := congrArg (fun f : C(S, ℍ) ↦ f z) hc
  simpa [z, endQuaternionContinuous, endQuaternion_single, apply_ite] using hz

def endQuaternionTypeEquiv : (Fin d → ℍ) ≃ₗ[ℝ] endQuaternionType d :=
  LinearEquiv.ofInjective _ endQuaternionInsertion_injective

@[simp] theorem endQuaternionTypeEquiv_coe (v : Fin d → ℍ) :
    (endQuaternionTypeEquiv v : Lp ℍ 2 (endSphereMeasure E)) = endQuaternionInsertion v := rfl

theorem endQuaternionType_finrank : Module.finrank ℝ (endQuaternionType d) = 4 * d := by
  change Module.finrank ℝ (endQuaternionInsertion (d := d)).range = _
  rw [LinearMap.finrank_range_of_inj endQuaternionInsertion_injective,
    Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four, mul_comm]

end ClassicalFPP.SectionFive
