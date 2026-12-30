import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs

/-! A nonzero grading with real root values has a negative root. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSix
variable {J T N : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup N] [Module ℂ N]
  (R : RootPairing J ℂ (Dual ℂ T) N) [R.IsRootSystem] {H : T}

/-- A nonzero grading with real root values takes a negative value on
a root, since the roots span the full dual. -/
theorem exists_negative_root_of_grading (hr : ∀ β, (R.root β H).im = 0)
    (f : Dual ℂ T) (hf : f H ≠ 0) : ∃ β, (R.root β H).re < 0 := by
  let _ := R.indexNeg
  by_contra! hn
  have hz (β : J) : R.root β H = 0 := by
    have h := hn (-β)
    rw [show R.root (-β) = -R.root β from R.root_eq_neg_iff.mpr rfl,
      LinearMap.neg_apply, Complex.neg_re] at h
    exact Complex.ext ((neg_nonneg.mp h).antisymm (hn β)) (hr β)
  have hs : f ∈ Submodule.span ℂ (Set.range R.root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top]
    trivial
  apply hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem y hy => obtain ⟨β, rfl⟩ := hy; exact hz β
  | zero => rfl
  | add y z _ _ h₁ h₂ => rw [LinearMap.add_apply, h₁, h₂, add_zero]
  | smul a y _ h => rw [LinearMap.smul_apply, h, smul_zero]

end ClassicalFPP.SectionSix
