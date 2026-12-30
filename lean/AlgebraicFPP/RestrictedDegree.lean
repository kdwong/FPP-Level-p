import AlgebraicFPP.RestrictedInvariants
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots

/-! Extraction of a fixed homogeneous degree by scalar dilation along the restriction space. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : W →ₗ[ℂ] g)
open Polynomial

theorem invariant_coefficient (n : ℕ) {a : W → ℂ}
    (ha : a ∈ Submodule.span ℂ (restrictedInvariants φ : Set (W → ℂ))) :
    ∃ (P : W → ℂ[X]) (F : Module.Dual ℂ (Sym[ℂ]^n g)), (∀ Y, InvariantAt F Y) ∧
      (∀ y t, (P y).eval t = a (t • y)) ∧
      (∀ y, (P y).coeff n = diagonalValue F (φ y)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m,f,hf,he⟩ := ha
    let P (y : W) := monomial m (a y)
    have hp (y : W) (t : ℂ) : (P y).eval t = a (t • y) := by
      rw [he,map_smul,diagonalValue_smul,← he]
      exact eval_monomial
    by_cases h : m = n
    · subst m
      exact ⟨P,f,hf,hp,fun y ↦ by simp [P,coeff_monomial,he]⟩
    exact ⟨P,0,fun _ x ↦ by simp,hp,fun y ↦ by simp [P,coeff_monomial,h,diagonalValue]⟩
  | zero => exact ⟨0,0,fun _ x ↦ by simp,by simp,by simp [diagonalValue]⟩
  | add a b _ _ ha hb =>
    obtain ⟨P,f,hf,hP,hf'⟩ := ha
    obtain ⟨Q,h,hh,hQ,hh'⟩ := hb
    refine ⟨P+Q,f+h,?_,?_,?_⟩
    · intro Y x
      simp only [LinearMap.add_apply,Finset.sum_add_distrib,hf Y x,hh Y x,add_zero]
    · intro y t
      rw [Pi.add_apply,eval_add,hP,hQ,Pi.add_apply]
    intro y
    rw [Pi.add_apply,coeff_add,hf',hh']
    rfl
  | smul c a _ ha =>
    obtain ⟨P,f,hf,hP,hf'⟩ := ha
    refine ⟨c • P,c • f,?_,?_,?_⟩
    · intro Y x
      simp only [LinearMap.smul_apply,← Finset.smul_sum,hf Y x,smul_zero]
    · intro y t
      rw [Pi.smul_apply,eval_smul,hP,Pi.smul_apply]
    intro y
    rw [Pi.smul_apply,coeff_smul,hf']
    rfl

end ClassicalFPP.ABPTV
