import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Characters and linear forms on a Cartan subalgebra. -/
noncomputable section
open LieAlgebra LieModule
open scoped Classical
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [AddCommGroup V] [Module ℂ V] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

/-- A linear map which annihilates brackets with the Cartan subalgebra
is determined by its restriction to that subalgebra. This also holds
for a nonsemisimple ambient algebra. -/
theorem zero_of_cartan (f : g →ₗ[ℂ] V)
    (hf : ∀ H : h, ∀ X : g, f ⁅H.val,X⁆ = 0) (hz : ∀ H : h, f H.val = 0) : f = 0 := by
  have htop := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top ℂ h g)
  simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at htop
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← htop]
  refine iSup_le fun χ ↦ ?_
  intro X hx
  change X ∈ rootSpace h χ at hx
  change f X = 0
  by_cases he : χ = 0
  · rw [he,rootSpace_zero_eq] at hx
    exact hz ⟨X,hx⟩
  obtain ⟨H,hH⟩ : ∃ H : h, χ H ≠ 0 :=
    Classical.byContradiction fun hn ↦ he (funext fun H ↦ not_not.mp (fun h' ↦ hn ⟨H,h'⟩))
  change X ∈ genWeightSpace g χ at hx
  rw [LieModule.mem_genWeightSpace] at hx
  obtain ⟨n,hn⟩ := hx H
  let D : Module.End ℂ g := toEnd ℂ h g H - χ H • (1 : Module.End ℂ g)
  have hu (Y : g) : f (D Y) = -(χ H) • f Y := by
    change f (⁅H.val,Y⁆ - χ H • Y) = _
    rw [map_sub,map_smul,hf,zero_sub,neg_smul]
  have hw (m : ℕ) : f ((D^m) X) = (-χ H)^m • f X := by
    induction m with
    | zero => rw [pow_zero,pow_zero,Module.End.one_apply,one_smul]
    | succ m ih =>
      rw [pow_succ' D,Module.End.mul_apply,hu,ih,smul_smul,pow_succ']
  have hs := hw n
  change (D^n) X = 0 at hn
  rw [hn,map_zero] at hs
  exact (smul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hH))

theorem eq_of_cartan (f k : g →ₗ[ℂ] V)
    (hf : ∀ H : h, ∀ X : g, f ⁅H.val,X⁆ = 0)
    (hk : ∀ H : h, ∀ X : g, k ⁅H.val,X⁆ = 0)
    (he : ∀ H : h, f H.val = k H.val) : f = k := by
  apply sub_eq_zero.mp
  exact zero_of_cartan h (f-k) (fun H X ↦ by rw [LinearMap.sub_apply,hf,hk,sub_zero])
    (fun H ↦ sub_eq_zero.mpr (he H))

end ClassicalFPP
