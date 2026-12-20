import ClassicalFPP.SectionFourPlaneCasimir
import Mathlib.LinearAlgebra.Trace

/-! The actual nilradical and the parameter `x±t` in Lemma 4.9. -/

noncomputable section
open scoped Matrix

namespace ClassicalFPP.SectionFour.RealPlane

/-- Coordinates on the nilradical spanned by `E₂₀,E₂₁`. -/
def nilradicalMap : (Fin 2 → ℂ) →ₗ[ℂ] Mat where
  toFun u := !![0, 0, 0; 0, 0, 0; u 0, u 1, 0]
  map_add' u v := by ext a b; fin_cases a <;> fin_cases b <;> simp
  map_smul' c u := by ext a b; fin_cases a <;> fin_cases b <;> simp

theorem nilradicalMap_injective : Function.Injective nilradicalMap := by
  intro u v h
  funext i
  fin_cases i
  · simpa [nilradicalMap] using congrArg (fun Y : Mat ↦ Y 2 0) h
  · simpa [nilradicalMap] using congrArg (fun Y : Mat ↦ Y 2 1) h

def planeLeviPart (Y : Mat) : Mat :=
  !![Y 0 0, Y 0 1, 0; Y 1 0, Y 1 1, 0; 0, 0, Y 2 2]

def nilradicalAction (Y : Mat) : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' !![Y 2 2 - Y 0 0, -Y 1 0; -Y 0 1, Y 2 2 - Y 1 1]

/-- The coordinate action is the adjoint action on the actual nilradical. -/
theorem nilradicalAction_intertwines (Y : Mat) (u : Fin 2 → ℂ) :
    planeLeviPart Y * nilradicalMap u - nilradicalMap u * planeLeviPart Y =
      nilradicalMap (nilradicalAction Y u) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [planeLeviPart, nilradicalMap, nilradicalAction, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem nilradicalAction_trace (Y : Mat) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (nilradicalAction Y) = 2 * Y 2 2 - Y 0 0 - Y 1 1 := by
  simp only [nilradicalAction, Matrix.trace_toLin'_eq]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  ring

/-- The normalization has half-trace `3Y₂₂/2` on traceless matrices. -/
theorem nilradical_halfTrace (Y : Mat) (ht : Y.trace = 0) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (Fin 2 → ℂ) (nilradicalAction Y) = (3 / 2 : ℂ) * Y 2 2 := by
  have h : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using ht
  rw [nilradicalAction_trace]
  linear_combination (norm := ring_nf) (-1 / 2 : ℂ) * h

/-- The determinant exponent of the plane and the exponent of the line
give precisely the two relative parameters in the manuscript. -/
theorem normalized_plane_line_parameters (Y : Mat) (ht : Y.trace = 0) (x t : ℂ) :
    (t * (Y 0 0 + Y 1 1) + x * Y 2 2 +
        (1 / 2 : ℂ) * LinearMap.trace ℂ (Fin 2 → ℂ) (nilradicalAction Y) =
      (x - t + 3 / 2) * Y 2 2) ∧
    ((-t) * (Y 0 0 + Y 1 1) + x * Y 2 2 +
        (1 / 2 : ℂ) * LinearMap.trace ℂ (Fin 2 → ℂ) (nilradicalAction Y) =
      (x + t + 3 / 2) * Y 2 2) := by
  have h : Y 0 0 + Y 1 1 = -Y 2 2 := by
    have hh : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using ht
    linear_combination hh
  rw [nilradical_halfTrace Y ht, h]
  constructor <;> ring

end ClassicalFPP.SectionFour.RealPlane
