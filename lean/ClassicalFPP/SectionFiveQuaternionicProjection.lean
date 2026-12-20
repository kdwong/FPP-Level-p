import ClassicalFPP.SectionFiveQuaternionicMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The orthogonal projection at the weight-one quaternionic end. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion RealInnerProductSpace InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "H" => Lp ℍ 2 (endSphereMeasure E)

def endQuaternionContinuous (i : Fin d) : C(S, ℍ) :=
  ⟨fun z ↦ endQuaternion z i, by simp_rw [endQuaternion_expansion]; fun_prop⟩

def endQuaternionLp : C(S, ℍ) →L[ℝ] H :=
  ContinuousMap.toLp 2 (endSphereMeasure E) ℝ

theorem endQuaternionLp_inner (f g : C(S, ℍ)) :
    ⟪endQuaternionLp f, endQuaternionLp g⟫_ℝ =
      ∫ z, ⟪f z, g z⟫_ℝ ∂endSphereMeasure E := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E) f,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := endSphereMeasure E) g] with z hf hg
  simpa only [endQuaternionLp] using! congrArg₂ (inner ℝ) hf hg

def endQuaternionCoefficient (conjugate : Bool) (i : Fin d) : ℍ →ₗ[ℝ] H :=
  endQuaternionLp.toLinearMap.comp
    ((LinearMap.mul ℝ C(S, ℍ)
      (if conjugate then star (endQuaternionContinuous i) else endQuaternionContinuous i)).comp
      (ContinuousLinearMap.const ℝ S : ℍ →L[ℝ] C(S, ℍ)).toLinearMap)

@[simp] theorem endQuaternionCoefficient_apply (conjugate : Bool) (i : Fin d) (w : ℍ) :
    endQuaternionCoefficient conjugate i w = endQuaternionLp
      ((if conjugate then star (endQuaternionContinuous i) else endQuaternionContinuous i) *
        ContinuousMap.const S w) := rfl

def endQuaternionInsertion : (Fin d → ℍ) →ₗ[ℝ] H :=
  ∑ i, (endQuaternionCoefficient true i).comp (LinearMap.proj i)

@[simp] theorem endQuaternionInsertion_apply (v : Fin d → ℍ) :
    endQuaternionInsertion v = ∑ i, endQuaternionCoefficient true i (v i) := by
  simp [endQuaternionInsertion, LinearMap.sum_apply]

variable (d) in
def endQuaternionType : Submodule ℝ H :=
  (endQuaternionInsertion (d := d)).range

instance endQuaternionType_finite : Module.Finite ℝ (endQuaternionType d) :=
  Module.Finite.range _

theorem endQuaternionCoefficient_mem (i : Fin d) (w : ℍ) :
    endQuaternionCoefficient true i w ∈ endQuaternionType d := by
  refine ⟨Pi.single i w, ?_⟩
  rw [endQuaternionInsertion_apply]
  simp only [Pi.single_apply, apply_ite, map_zero]
  simp

omit [NeZero d] in
theorem endQuaternion_orthogonal_integral (i j : Fin d) (v w : ℍ) :
    (∫ z : S, ⟪star (endQuaternion z i) * v,
      (endQuaternion z j + (1 / 2 : ℝ) • star (endQuaternion z j)) * w⟫_ℝ
      ∂endSphereMeasure E) = 0 := by
  let c : ℍ →ₗ[ℝ] ℍ := (starLinearEquiv ℝ).toLinearMap
  let B : ℍ →ₗ[ℝ] ℍ →ₗ[ℝ] ℝ := (innerₗ ℍ).compl₁₂
    (((LinearMap.mul ℝ ℍ).flip v).comp c)
    (((LinearMap.mul ℝ ℍ).flip w).comp (LinearMap.id + (1 / 2 : ℝ) • c))
  have hs : ∑ a, B (endQuaternionBasis a) (endQuaternionBasis a) = 0 := by
    simp only [Fin.sum_univ_four]
    simp [B, c, endQuaternionBasis, Fin.ext_iff, Quaternion.inner_def,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  have h := endQuaternion_bilinear_moment i j B
  rw [hs] at h
  simpa [B, c, add_mul, smul_mul_assoc] using h

theorem endQuaternionCoefficient_orthogonal (i j : Fin d) (v w : ℍ) :
    ⟪endQuaternionCoefficient true i v, endQuaternionCoefficient false j w +
      (1 / 2 : ℝ) • endQuaternionCoefficient true j w⟫_ℝ = 0 := by
  let g : C(S, ℍ) := (endQuaternionContinuous j + (1 / 2 : ℝ) •
    star (endQuaternionContinuous j)) * ContinuousMap.const S w
  have he : endQuaternionCoefficient false j w + (1 / 2 : ℝ) •
      endQuaternionCoefficient true j w = endQuaternionLp g := by
    simp [g, add_mul]
  rw [he]
  simp only [endQuaternionCoefficient_apply, ↓reduceIte, endQuaternionLp_inner]
  simpa [g, endQuaternionContinuous] using endQuaternion_orthogonal_integral i j v w

theorem endQuaternionInsertion_orthogonal (i : Fin d) (w : ℍ) (v : Fin d → ℍ) :
    ⟪endQuaternionInsertion v, endQuaternionCoefficient false i w +
      (1 / 2 : ℝ) • endQuaternionCoefficient true i w⟫_ℝ = 0 := by
  rw [endQuaternionInsertion_apply, sum_inner]
  exact Finset.sum_eq_zero (fun j _ ↦ endQuaternionCoefficient_orthogonal j i (v j) w)

theorem endQuaternion_projection (i : Fin d) (w : ℍ) :
    (endQuaternionType d).starProjection (endQuaternionCoefficient false i w) =
      -((1 / 2 : ℝ) • endQuaternionCoefficient true i w) := by
  apply (endQuaternionType d).eq_starProjection_of_mem_of_inner_eq_zero
    ((endQuaternionType d).neg_mem
      ((endQuaternionType d).smul_mem _ (endQuaternionCoefficient_mem i w)))
  rintro y ⟨v, rfl⟩
  rw [sub_neg_eq_add, real_inner_comm]
  exact endQuaternionInsertion_orthogonal i w v

theorem endQuaternion_projection_conjugate (i : Fin d) (w : ℍ) :
    (endQuaternionType d).starProjection (endQuaternionCoefficient true i w) =
      endQuaternionCoefficient true i w :=
  Submodule.starProjection_eq_self_iff.mpr (endQuaternionCoefficient_mem i w)

theorem endQuaternion_projected_multiplier (x : ℝ) (i : Fin d) (w : ℍ) :
    (endQuaternionType d).starProjection
      (((x + d + 1) • endQuaternionCoefficient false i w) +
        (x + d) • endQuaternionCoefficient true i w) =
      ((x + d - 1) / 2) • endQuaternionCoefficient true i w := by
  rw [map_add, map_smul, map_smul, endQuaternion_projection, endQuaternion_projection_conjugate]
  module

end ClassicalFPP.SectionFive
