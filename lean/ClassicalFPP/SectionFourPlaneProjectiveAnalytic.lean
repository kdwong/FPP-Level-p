import ClassicalFPP.SectionFourPlaneProjectiveFunctions
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Units

/-! Analytic dependence of the projective circle coordinate in the uniform norm. -/

noncomputable section

open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "B" => C(Circle, ℂ)
local notation "L" => ℂ →L[ℝ] ℂ

/-- Restriction of a real linear operator on the plane to the unit circle. -/
def planeCircleRestriction : L →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun T := ⟨fun u ↦ T (u : ℂ), T.continuous.comp continuous_subtype_val⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    1 (fun T ↦ by
      simp only [one_mul]
      apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro u
      change ‖T (u : ℂ)‖ ≤ ‖T‖
      simpa only [Circle.norm_coe, mul_one] using T.le_opNorm (u : ℂ))

def planeCircleConjugation : B →L[ℝ] B :=
  ContinuousLinearMap.compLeftContinuous ℝ Circle Complex.conjCLE.toContinuousLinearMap

@[simp] theorem planeCircleConjugation_apply (f : B) (u : Circle) :
    planeCircleConjugation f u = conj (f u) := rfl

private theorem inverse_continuousMap_apply_of_ne_zero (f : B) (h : ∀ u, f u ≠ 0) (u : Circle) :
    Ring.inverse f u = (f u)⁻¹ := by
  obtain ⟨a, rfl⟩ := (ContinuousMap.isUnit_iff_forall_ne_zero f).mpr h
  rw [Ring.inverse_unit]
  have he := congrArg (fun q : B ↦ q u) (Units.mul_inv a)
  change (a : B) u * (↑a⁻¹ : B) u = 1 at he
  apply mul_left_cancel₀ (h u)
  exact he.trans (mul_inv_cancel₀ (h u)).symm

/-- The squared projective circle coordinate, expressed as the ratio of
a linear image and its complex conjugate. -/
def planeProjectiveSquare (T : L) : B :=
  planeCircleRestriction T * Ring.inverse (planeCircleConjugation (planeCircleRestriction T))

/-- The squared projective coordinate is real analytic in the operator
near every operator which is nonzero at each point of the circle. -/
theorem analyticAt_planeProjectiveSquare (T : L) (hT : ∀ u : Circle, T (u : ℂ) ≠ 0) :
    AnalyticAt ℝ planeProjectiveSquare T := by
  let p : L →L[ℝ] B := planeCircleConjugation.comp planeCircleRestriction
  have hunit : IsUnit (p T) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro u
    change conj (T (u : ℂ)) ≠ 0
    exact fun h ↦ hT u (Complex.conjCLE.injective (h.trans (map_zero Complex.conjCLE).symm))
  have hi : AnalyticAt ℝ (Ring.inverse : B → B) (p T) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hunit.unit)
  exact (planeCircleRestriction.analyticAt T).mul (hi.comp (p.analyticAt T))

theorem planeProjectiveSquare_apply_eq_div (T : L) (hT : ∀ u : Circle, T (u : ℂ) ≠ 0)
    (u : Circle) : planeProjectiveSquare T u = T (u : ℂ) / conj (T (u : ℂ)) := by
  have hc (v : Circle) : planeCircleConjugation (planeCircleRestriction T) v ≠ 0 :=
    (map_ne_zero Complex.conjAe).2 (hT v)
  simp only [planeProjectiveSquare, ContinuousMap.mul_apply, inverse_continuousMap_apply_of_ne_zero _ hc]
  rfl

theorem planeProjectiveSquare_apply (T : L) (hT : ∀ u : Circle, T (u : ℂ) ≠ 0) (u : Circle) :
    planeProjectiveSquare T u = (‖T (u : ℂ)‖⁻¹ • T (u : ℂ)) ^ 2 := by
  rw [planeProjectiveSquare_apply_eq_div T hT u]
  let z := T (u : ℂ)
  have hz : z ≠ 0 := hT u
  change z / conj z = (‖z‖⁻¹ • z) ^ 2
  have hnorm : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := (Complex.mul_conj' z).symm
  rw [Complex.real_smul, mul_pow, Complex.ofReal_inv, inv_pow, hnorm]
  field_simp [hz, show conj z ≠ 0 from (map_ne_zero Complex.conjAe).2 hz]

private def planeCircleEvenPart : B →L[ℂ] B :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ B +
    ContinuousMap.compCLM ℂ ℂ ⟨Neg.neg, continuous_neg⟩)

private theorem planeCircleEvenPart_apply (f : B) (u : Circle) :
    planeCircleEvenPart f u = (2 : ℂ)⁻¹ * (f u + f (-u)) := rfl

/-- Projection onto the even functions, followed by subtraction of their
value at the base point. -/
def planeBasedEvenProjection : B →L[ℂ] planeBasedEvenFunctions :=
  ((ContinuousLinearMap.id ℂ B -
    (ContinuousLinearMap.const ℂ Circle).comp (ContinuousMap.evalCLM ℂ (1 : Circle))).comp
    planeCircleEvenPart).codRestrict planeBasedEvenFunctions (fun f ↦ by
      change (planeCircleEvenPart f 1 - planeCircleEvenPart f 1 = 0) ∧
        ∀ u : Circle, planeCircleEvenPart f (-u) - planeCircleEvenPart f 1 =
          planeCircleEvenPart f u - planeCircleEvenPart f 1
      exact ⟨sub_self _, fun u ↦ by simp only [planeCircleEvenPart_apply, neg_neg, add_comm]⟩)

theorem planeBasedEvenProjection_apply_of_even (f : B) (hf : ∀ u : Circle, f (-u) = f u)
    (u : Circle) : (planeBasedEvenProjection f).val u = f u - f 1 := by
  change planeCircleEvenPart f u - planeCircleEvenPart f 1 = _
  have h (v : Circle) : planeCircleEvenPart f v = f v := by
    rw [planeCircleEvenPart_apply, hf v, ← two_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  rw [h u, h 1]

end ClassicalFPP.SectionFour.RealPlane
