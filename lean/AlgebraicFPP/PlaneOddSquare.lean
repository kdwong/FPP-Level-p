import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDoubleRotations

/-! An upper weight bound and the reflection of a short root give the quadratic identity. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing



variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem descending_spectrum {I : Type} (e : Basis I ℂ V)
    (T : End ℂ V) (ht : ∀ i, ∃ n : ℕ, T (e i) = ((1:ℂ)/2 - n) • e i)
    {v : V} (hv : v ≠ 0) {z : ℂ} (hz : T v = z • v) :
    ∃ n : ℕ, z = 1/2 - n := by
  obtain ⟨i,hi⟩ : ∃ i, e.repr v i ≠ 0 := by
    by_contra! h
    exact hv (e.repr.injective (by ext i; simp [h]))
  obtain ⟨n,hn⟩ := ht i
  have he : (e.coord i).comp T = ((1:ℂ)/2 - n) • e.coord i := by
    apply e.ext
    intro j
    by_cases heq : i = j
    · subst j; simp [hn]
    obtain ⟨m,hm⟩ := ht j
    simp [hm,heq]
  refine ⟨n,mul_right_cancel₀ hi ?_⟩
  simpa only [LinearMap.comp_apply,hz,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Basis.coord_apply] using LinearMap.congr_fun he v

theorem spin_square_of_descending {I : Type} (e : Basis I ℂ V)
    (T : End ℂ V) (ht : ∀ i, ∃ n : ℕ, T (e i) = ((1:ℂ)/2 - n) • e i)
    (U : (End ℂ V)ˣ) (hu : T * U.val = -(U.val * T)) :
    ((2*Complex.I : ℂ) • T) * ((2*Complex.I : ℂ) • T) = -1 := by
  apply e.ext
  intro i
  have hn : U.val (e i) ≠ 0 := by
    intro hz
    have hw := congrArg (fun w ↦ (↑U⁻¹ : End ℂ V) w) hz
    simp [← Module.End.mul_apply,e.ne_zero] at hw
  obtain ⟨n,hs⟩ := ht i
  have hv : T (U.val (e i)) = -((1:ℂ)/2 - n) • U.val (e i) := by
    have hz := LinearMap.congr_fun hu (e i)
    simpa only [Module.End.mul_apply,LinearMap.neg_apply,hs,map_smul,neg_smul] using hz
  obtain ⟨m,hm⟩ := descending_spectrum e T ht hn hv
  have h₁ : n + m = 1 := by
    exact_mod_cast (show (n:ℂ) + m = 1 by linear_combination hm)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hs, map_smul,smul_smul,
    LinearMap.neg_apply,Module.End.one_apply]
  rw [← neg_one_smul ℂ (e i)]
  have h₂ : (2 * Complex.I) * ((2 * Complex.I * (1/2 - (n:ℂ))) * (1/2 - (n:ℂ))) = -1 := by
    rcases (show n = 0 ∨ n = 1 by omega) with hn|hn <;> rw [hn] <;>
      norm_num <;> linear_combination Complex.I_sq
  convert congrArg (fun z : ℂ ↦ z • e i) h₂ using 1
  all_goals module

end ClassicalFPP.SectionSeven
