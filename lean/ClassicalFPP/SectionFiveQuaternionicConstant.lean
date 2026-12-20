import ClassicalFPP.SectionFiveQuaternionicComplexAction
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The complex constant subrepresentation in the quaternionic compact picture. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "H" => Lp ℍ 2 (endSphereMeasure E)
local notation "K" => endQuaternionUnitaryGroup d × unitary ℍ

def endQuaternionConstant : ℍ →ₗ[ℂ] H := Lp.constₗ 2 (endSphereMeasure E) ℂ

theorem endQuaternionConstant_eq (w : ℍ) :
    endQuaternionConstant w = endQuaternionLp (ContinuousMap.const S w) := rfl

theorem endQuaternionConstant_norm (w : ℍ) : ‖endQuaternionConstant (d := d) w‖ = ‖w‖ := by
  change ‖Lp.const 2 (endSphereMeasure E) w‖ = ‖w‖
  simpa [measureReal_def] using
    (Lp.norm_const (p := 2) (μ := endSphereMeasure E) (c := w) (by norm_num))

def endQuaternionConstantIsometry : ℍ →ₗᵢ[ℂ] H where
  toLinearMap := endQuaternionConstant
  norm_map' := endQuaternionConstant_norm

theorem endQuaternionConstant_covariant (A : endQuaternionUnitaryGroup d) (u : unitary ℍ) (w : ℍ) :
    endQuaternionComplexProductRepresentation (A, u) (endQuaternionConstant w) =
      endQuaternionConstant ((u : ℍ) * w) := by
  change endQuaternionProductRepresentation (A, u) (endQuaternionConstant w) = _
  simp only [endQuaternionConstant_eq, endQuaternionProductRepresentation_const]

def endQuaternionConstantType : Subrepresentation
    (endQuaternionComplexProductRepresentation (d := d)) where
  toSubmodule := endQuaternionConstant.range
  apply_mem_toSubmodule g {f} hf := by
    obtain ⟨w, rfl⟩ := hf
    exact ⟨(g.2 : ℍ) * w, (endQuaternionConstant_covariant g.1 g.2 w).symm⟩

instance endQuaternionConstantType_finite :
    Module.Finite ℂ (endQuaternionConstantType (d := d)).toSubmodule := Module.Finite.range _

def endQuaternionConstantTypeEquiv : (endQuaternionComplexFiberRepresentation (d := d)).Equiv
    (endQuaternionConstantType (d := d)).toRepresentation where
  toLinearEquiv := LinearEquiv.ofInjective _ (endQuaternionConstantIsometry (d := d)).injective
  isIntertwining' g := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change endQuaternionConstant ((g.2 : ℍ) * w) =
      endQuaternionComplexProductRepresentation g (endQuaternionConstant w)
    exact (endQuaternionConstant_covariant g.1 g.2 w).symm

theorem endQuaternionConstantType_finrank :
    Module.finrank ℂ (endQuaternionConstantType (d := d)).toSubmodule = 2 := by
  rw [← (endQuaternionConstantTypeEquiv (d := d)).toLinearEquiv.finrank_eq]
  exact endQuaternionComplex_finrank

end ClassicalFPP.SectionFive
