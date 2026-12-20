import ClassicalFPP.SectionFiveSphereMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Second coordinate moments of normalized spherical measure. -/

noncomputable section
open MeasureTheory Metric

namespace ClassicalFPP.SectionFive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "S" => sphere (0 : E) 1

theorem endSphere_square_equal (i j : ι) :
    (∫ z : S, ((z : E) i) ^ 2 ∂endSphereMeasure E) =
      ∫ z : S, ((z : E) j) ^ 2 ∂endSphereMeasure E := by
  have h := endSphere_integral_comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j))
    (fun z : S ↦ ((z : E) i) ^ 2)
  simpa [endSphereEquiv, Homeomorph.subtype, Equiv.piCongrLeft'] using h.symm

theorem endSphere_cross_zero (i j : ι) (hij : i ≠ j) :
    (∫ z : S, (z : E) i * (z : E) j ∂endSphereMeasure E) = 0 := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrRight 2
    (fun k : ι ↦ if k = i then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
  have h := endSphere_integral_comp e (fun z : S ↦ (z : E) i * (z : E) j)
  have he : (fun z : S ↦ ((endSphereEquiv e z : S) : E) i *
      ((endSphereEquiv e z : S) : E) j) = fun z : S ↦ -((z : E) i * (z : E) j) := by
    funext z
    simp [e, endSphereEquiv, Homeomorph.subtype, hij.symm]
  rw [he, integral_neg] at h
  linarith

theorem endSphere_square (i : ι) :
    (∫ z : S, ((z : E) i) ^ 2 ∂endSphereMeasure E) = (Fintype.card ι : ℝ)⁻¹ := by
  let : Nonempty ι := ⟨i⟩
  have hs (z : S) : ∑ j, ((z : E) j) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
  have h := congrArg (fun f : S → ℝ ↦ ∫ z, f z ∂endSphereMeasure E) (funext hs)
  rw [integral_finsetSum _ (fun j _ ↦ endSphere_integrable (by fun_prop))] at h
  have heq (j : ι) := endSphere_square_equal j i
  simp only [heq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_eq_one_div]
  apply (eq_div_iff hn).mpr
  simpa [mul_comm] using h

theorem endSphere_second_moment (i j : ι) :
    (∫ z : S, (z : E) i * (z : E) j ∂endSphereMeasure E) =
      if i = j then (Fintype.card ι : ℝ)⁻¹ else 0 := by
  by_cases h : i = j
  · subst j; simpa [pow_two] using endSphere_square i
  · simpa [h] using endSphere_cross_zero i j h

end ClassicalFPP.SectionFive
