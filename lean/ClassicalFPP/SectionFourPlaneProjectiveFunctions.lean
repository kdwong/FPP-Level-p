import SharedGK.Modules.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-! The real projective-line action in based even circle functions. -/

noncomputable section

open Matrix
open scoped MatrixGroups

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ

/-- The defining real action in the complex coordinate $x+iy$. -/
abbrev planeRealLinear (g : G) : ℂ →ₗ[ℝ] ℂ :=
  (Matrix.GeneralLinearGroup.toLin' Complex.basisOneI g).val

theorem planeRealLinear_ne_zero (g : G) (u : Circle) : planeRealLinear g u ≠ 0 := by
  intro h
  have he : (Matrix.GeneralLinearGroup.toLin' Complex.basisOneI g).toLinearEquiv u = 0 := h
  exact u.coe_ne_zero ((Matrix.GeneralLinearGroup.toLin' Complex.basisOneI g).toLinearEquiv.injective
    (he.trans (map_zero _).symm))

private def normalizeCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg z),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

/-- An invertible real matrix acts on unit vectors by taking the unit
vector on the image of the original positive ray. -/
def planeProjectiveCircleMap (g : G) : C(Circle, Circle) where
  toFun u := normalizeCircle (planeRealLinear g u) (planeRealLinear_ne_zero g u)
  continuous_toFun := by
    let : FiniteDimensional ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
    let e : ℂ →L[ℝ] ℂ := (planeRealLinear g).toContinuousLinearMap
    have h : Continuous (fun u : Circle ↦ planeRealLinear g (u : ℂ)) :=
      e.continuous.comp continuous_subtype_val
    have hn (u : Circle) : ‖planeRealLinear g (u : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (planeRealLinear_ne_zero g u)
    exact ((h.norm.inv₀ hn).smul h).subtype_mk _

theorem planeProjectiveCircleMap_coe (g : G) (u : Circle) :
    (planeProjectiveCircleMap g u : ℂ) = ‖planeRealLinear g u‖⁻¹ • planeRealLinear g u :=
  rfl

@[simp] theorem planeProjectiveCircleMap_one (u : Circle) : planeProjectiveCircleMap 1 u = u := by
  apply Circle.ext
  change ‖planeRealLinear 1 u‖⁻¹ • planeRealLinear 1 u = (u : ℂ)
  simp only [planeRealLinear, map_one, Units.val_one, Module.End.one_apply, Circle.norm_coe, inv_one, one_smul]

@[simp] theorem planeProjectiveCircleMap_neg (g : G) (u : Circle) :
    planeProjectiveCircleMap g (-u) = -planeProjectiveCircleMap g u := by
  apply Circle.ext
  change ‖planeRealLinear g (-(u : ℂ))‖⁻¹ • planeRealLinear g (-(u : ℂ)) =
    -(‖planeRealLinear g u‖⁻¹ • planeRealLinear g u)
  rw [map_neg, norm_neg, smul_neg]

theorem planeProjectiveCircleMap_mul (g h : G) (u : Circle) :
    planeProjectiveCircleMap (g * h) u = planeProjectiveCircleMap g (planeProjectiveCircleMap h u) := by
  apply Circle.ext
  let v := planeRealLinear h u
  let w := planeRealLinear g v
  have hm : planeRealLinear (g * h) u = w := by
    simp only [planeRealLinear, map_mul, Units.val_mul, Module.End.mul_apply, v, w]
  have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (planeRealLinear_ne_zero h u))
  have hw : w ≠ 0 := hm ▸ planeRealLinear_ne_zero (g * h) u
  change ‖planeRealLinear (g * h) u‖⁻¹ • planeRealLinear (g * h) u =
    ‖planeRealLinear g (‖v‖⁻¹ • v)‖⁻¹ • planeRealLinear g (‖v‖⁻¹ • v)
  rw [hm, map_smul]
  change ‖w‖⁻¹ • w = ‖‖v‖⁻¹ • w‖⁻¹ • (‖v‖⁻¹ • w)
  rw [norm_smul, Real.norm_of_nonneg hpos.le, smul_smul]
  congr 1
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (planeRealLinear_ne_zero h u)
  field_simp [hv, norm_ne_zero_iff.mpr hw]

/-- Continuous even functions vanishing at $1$, giving representatives
of the continuous projective-line functions modulo constants. -/
def planeBasedEvenFunctions : Submodule ℂ C(Circle, ℂ) where
  carrier := {f | f 1 = 0 ∧ ∀ u, f (-u) = f u}
  zero_mem' := ⟨rfl, fun _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨by simp only [ContinuousMap.add_apply, hf.1, hg.1, add_zero],
    fun u ↦ by simp only [ContinuousMap.add_apply, hf.2 u, hg.2 u]⟩
  smul_mem' := fun c f hf ↦ ⟨by simp only [ContinuousMap.smul_apply, hf.1, smul_zero],
    fun u ↦ by simp only [ContinuousMap.smul_apply, hf.2 u]⟩

private def planeProjectivePullback (g : G) : Module.End ℂ planeBasedEvenFunctions where
  toFun f := ⟨f.val.comp (planeProjectiveCircleMap g⁻¹) -
    ContinuousMap.const Circle (f.val (planeProjectiveCircleMap g⁻¹ 1)), by
    constructor
    · change f.val (planeProjectiveCircleMap g⁻¹ 1) - f.val (planeProjectiveCircleMap g⁻¹ 1) = 0
      exact sub_self _
    · intro u
      change f.val (planeProjectiveCircleMap g⁻¹ (-u)) - _ = f.val (planeProjectiveCircleMap g⁻¹ u) - _
      simp only [planeProjectiveCircleMap_neg, f.property.2, ContinuousMap.const_apply]⟩
  map_add' f h := by
    apply Subtype.ext
    ext u
    change f.val (planeProjectiveCircleMap g⁻¹ u) + h.val (planeProjectiveCircleMap g⁻¹ u) -
      (f.val (planeProjectiveCircleMap g⁻¹ 1) + h.val (planeProjectiveCircleMap g⁻¹ 1)) =
      (f.val (planeProjectiveCircleMap g⁻¹ u) - f.val (planeProjectiveCircleMap g⁻¹ 1)) +
      (h.val (planeProjectiveCircleMap g⁻¹ u) - h.val (planeProjectiveCircleMap g⁻¹ 1))
    abel
  map_smul' c f := by
    apply Subtype.ext
    ext u
    change c • f.val (planeProjectiveCircleMap g⁻¹ u) -
      c • f.val (planeProjectiveCircleMap g⁻¹ 1) = _
    exact (smul_sub c _ _).symm

/-- The real projective action on continuous functions modulo constants,
in the representatives vanishing at $1$. -/
def planeProjectiveFunctionRepresentation : Representation ℂ G planeBasedEvenFunctions where
  toFun := planeProjectivePullback
  map_one' := by
    ext f u
    change f.val (planeProjectiveCircleMap (1 : G)⁻¹ u) -
      f.val (planeProjectiveCircleMap (1 : G)⁻¹ 1) = f.val u
    rw [inv_one, planeProjectiveCircleMap_one, planeProjectiveCircleMap_one, f.property.1, sub_zero]
  map_mul' g h := by
    ext f u
    change f.val (planeProjectiveCircleMap (g * h)⁻¹ u) -
      f.val (planeProjectiveCircleMap (g * h)⁻¹ 1) =
      (f.val (planeProjectiveCircleMap h⁻¹ (planeProjectiveCircleMap g⁻¹ u)) -
        f.val (planeProjectiveCircleMap h⁻¹ 1)) -
      (f.val (planeProjectiveCircleMap h⁻¹ (planeProjectiveCircleMap g⁻¹ 1)) -
        f.val (planeProjectiveCircleMap h⁻¹ 1))
    rw [_root_.mul_inv_rev, planeProjectiveCircleMap_mul, planeProjectiveCircleMap_mul]
    abel

theorem planeProjectiveFunctionRepresentation_apply (g : G) (f : planeBasedEvenFunctions)
    (u : Circle) :
    (planeProjectiveFunctionRepresentation g f).val u =
      f.val (planeProjectiveCircleMap g⁻¹ u) - f.val (planeProjectiveCircleMap g⁻¹ 1) :=
  rfl

/-- Each real plane matrix acts by a continuous linear operator in the
uniform norm on based even continuous functions. -/
theorem continuous_planeProjectiveFunctionOperator (g : G) :
    Continuous (planeProjectiveFunctionRepresentation g :
      planeBasedEvenFunctions → planeBasedEvenFunctions) := by
  let h := planeProjectiveCircleMap g⁻¹
  have h₁ : Continuous (fun f : planeBasedEvenFunctions ↦ f.val.comp h) :=
    (ContinuousMap.continuous_precomp h).comp continuous_subtype_val
  have h₂ : Continuous (fun f : planeBasedEvenFunctions ↦ f.val (h 1)) :=
    (continuous_eval_const (h 1)).comp continuous_subtype_val
  exact (h₁.sub (ContinuousMap.continuous_const'.comp h₂)).subtype_mk _

end ClassicalFPP.SectionFour.RealPlane
