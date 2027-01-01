import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagEigenline
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The compact rotation in the plane of two weight vectors. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2600
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule Variation

variable {A V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {Z : AlgebraicGroupLieAlgebra ℝ A}


open Complex

theorem plane_time {a b : ℝ} (h : a^2 + b^2 = 1) :
    ∃ t : ℝ, exp (t * I) = a + b * I ∧ exp (t * -I) = a - b * I := by
  let w := (a : ℂ) + b * I
  have hn : ‖w‖ = 1 := by
    rw [Complex.norm_def]
    have hs : normSq w = 1 := by
      simp [normSq_apply,w,← pow_two,h]
    rw [hs,Real.sqrt_one]
  have ht := Complex.norm_mul_exp_arg_mul_I w
  rw [hn,ofReal_one,one_mul] at ht
  refine ⟨w.arg,ht,?_⟩
  have he := congrArg (starRingEnd ℂ) ht
  simpa [w,← Complex.exp_conj,sub_eq_add_neg] using he

theorem RealLift.on_pair (h : RealLift D Z) {a b t : ℝ}
    (hp : exp (t * I) = a + b * I) (hm : exp (t * -I) = a - b * I)
    (u v : V) (hu : infinitesimal c D u = -v) (hv : infinitesimal c D v = u) :
    realOrbit c Z t u = (a : ℂ) • u - (b : ℂ) • v ∧
    realOrbit c Z t v = (b : ℂ) • u + (a : ℂ) • v := by
  have h₁ := h.on_eigenline c I (u + I • v) (by
    rw [map_add,map_smul,hu,hv,smul_add,smul_smul,I_mul_I,neg_one_smul,add_comm]) t
  have h₂ := h.on_eigenline c (-I) (u - I • v) (by
    rw [map_sub,map_smul,hu,hv,neg_smul,smul_sub,smul_smul,I_mul_I,neg_one_smul]
    abel) t
  rw [hp,map_add,map_smul] at h₁
  rw [hm,map_sub,map_smul] at h₂
  have hI : I • I • v = -v := by rw [smul_smul,I_mul_I,neg_one_smul]
  constructor
  · linear_combination (norm := module) (1/2:ℂ) • h₁ + (1/2:ℂ) • h₂ + (b:ℂ) • hI
  · apply (smul_right_injective V I_ne_zero)
    linear_combination (norm := module) (1/2:ℂ) • h₁ - (1/2:ℂ) • h₂

#print axioms RealLift.on_pair
end ClassicalFPP.CompactFactor
