import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! Real coordinate subspaces of a complex weight space. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Dual
variable {I H : Type*} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  (q : H ≃ₗ[ℂ] (I → ℂ))

theorem coordinate_dual_evaluation (μ : Module.Dual ℂ H) (T : H) :
    μ T = ∑ p : I, (Basis.ofEquivFun q).dualBasis.repr μ p * q T p := by
  have he := congrArg (fun ν : Module.Dual ℂ H ↦ ν T) ((Basis.ofEquivFun q).dualBasis.sum_repr μ)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Basis.dualBasis_apply,
    Basis.ofEquivFun_repr_apply, smul_eq_mul] using he.symm

theorem coordinate_dual_real_iff (μ : Module.Dual ℂ H) :
    (∀ p, ((Basis.ofEquivFun q).dualBasis.repr μ p).im = 0) ↔
      ∀ T : H, (∀ p, (q T p).im = 0) → (μ T).im = 0 := by
  constructor
  · intro hμ T hT
    change Complex.imLm (μ T) = 0
    rw [coordinate_dual_evaluation q μ T, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    change (((Basis.ofEquivFun q).dualBasis.repr μ p) * q T p).im = 0
    simp only [Complex.mul_im, hμ p, hT p, mul_zero, zero_mul, zero_add]
  · intro h p
    rw [Basis.dualBasis_repr]
    apply h
    intro k
    simp only [Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    simp only [Pi.single_apply]
    split_ifs <;> rfl

end Dual

def realFunctionComplexEmbedding (I : Type*) : (I → ℝ) →ₗ[ℝ] (I → ℂ) :=
  LinearMap.pi (fun p ↦ (Algebra.linearMap ℝ ℂ).comp (LinearMap.proj p))

section WeightMap
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] (e : Basis I ℂ V)

def realCoordinateWeightMap : (I → ℝ) →ₗ[ℝ] V :=
  (e.equivFun.symm.toLinearMap.restrictScalars ℝ).comp (realFunctionComplexEmbedding I)

theorem realCoordinateWeightMap_coordinates (t : I → ℝ) :
    e.equivFun (realCoordinateWeightMap e t) = fun p ↦ (t p : ℂ) := by
  change e.equivFun (e.equivFun.symm (realFunctionComplexEmbedding I t)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem realCoordinateWeightMap_coefficients (t : I → ℝ) (p : I) :
    e.repr (realCoordinateWeightMap e t) p = (t p : ℂ) := by
  change e.equivFun (realCoordinateWeightMap e t) p = (t p : ℂ)
  rw [realCoordinateWeightMap_coordinates]

theorem realCoordinateWeightMap_injective : Function.Injective (realCoordinateWeightMap e) := by
  intro t s he
  have hc := congrArg e.equivFun he
  rw [realCoordinateWeightMap_coordinates, realCoordinateWeightMap_coordinates] at hc
  funext p
  exact Complex.ofReal_injective (congrFun hc p)

theorem realCoordinateWeightMap_range_iff (μ : V) :
    (∃ t : I → ℝ, realCoordinateWeightMap e t = μ) ↔ ∀ p, (e.repr μ p).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ p
    rw [realCoordinateWeightMap_coefficients]
    exact Complex.ofReal_im _
  · intro hμ
    refine ⟨fun p ↦ (e.repr μ p).re, e.equivFun.injective ?_⟩
    funext p
    change e.repr (realCoordinateWeightMap e (fun p ↦ (e.repr μ p).re)) p = e.repr μ p
    rw [realCoordinateWeightMap_coefficients]
    apply Complex.ext
    · simp
    · simp [hμ p]

end WeightMap

end ClassicalFPP.SectionSix
