import ClassicalFPP.ConjugateCartanGrading
import ClassicalFPP.SplitAdjointParabolic
import ClassicalFPP.SectionFourPositiveRootTrace

/-! The parabolic trace at a central element of the Levi is determined by the positive eigenspaces. -/
noncomputable section
open LieAlgebra LieModule
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (H : g)
local notation "Q" => nonnegativeAdjointSubalgebra H
local notation "U" => positiveAdjointSpace H

theorem positiveAdjoint_le_nonnegative
    (hr : ∀ z : ℂ, ∀ X : g, X ≠ 0 → ⁅H,X⁆ = z • X → z.im = 0) :
    (U) ≤ (Q).toSubmodule := by
  refine iSup_le fun z ↦ iSup_le fun hz X hx ↦ ?_
  by_cases he : X = 0
  · rw [he]
    exact (Q).zero_mem
  have hi := hr z X he (Module.End.mem_eigenspace_iff.mp hx)
  change X ∈ (⨆ t : {t : ℝ // 0 ≤ t}, (ad ℂ g H).eigenspace (t.val : ℂ))
  apply Submodule.mem_iSup_of_mem ⟨z.re,hz.le⟩
  change X ∈ Module.End.eigenspace (ad ℂ g H) (z.re : ℂ)
  rwa [show (z.re:ℂ) = z from Complex.ext rfl hi.symm]

theorem bracket_mem_positive_of_central (X : Q)
    (hc : ∀ Y : g, ⁅H,Y⁆ = 0 → ⁅X.val,Y⁆ = 0)
    (Y : g) (h : Y ∈ Q) : ⁅X.val,Y⁆ ∈ U := by
  have hx : ⁅H,X.val⁆ = 0 := by rw [← lie_skew,hc H (lie_self _),neg_zero]
  change Y ∈ (⨆ t : {t : ℝ // 0 ≤ t}, (ad ℂ g H).eigenspace (t.val : ℂ)) at h
  induction h using Submodule.iSup_induction' with
  | zero => rw [lie_zero]; exact (U).zero_mem
  | add _ _ _ _ hy hz => rw [LieRing.lie_add]; exact (U).add_mem hy hz
  | mem r Y hy =>
    have he : ⁅H,Y⁆ = (r.val:ℂ) • Y := Module.End.mem_eigenspace_iff.mp hy
    rcases eq_or_lt_of_le r.property with hz|hz
    · rw [← hz,Complex.ofReal_zero,zero_smul] at he
      rw [hc _ he]
      exact (U).zero_mem
    apply Submodule.mem_iSup_of_mem (r.val:ℂ)
    apply Submodule.mem_iSup_of_mem (show 0 < (r.val:ℂ).re from hz)
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H,⁅X.val,Y⁆⁆ = _
    rw [leibniz_lie,hx,zero_lie,zero_add,he,lie_smul]

variable [FiniteDimensional ℂ g]

theorem central_trace_on_positive (X : Q)
    (hr : ∀ z : ℂ, ∀ Y : g, Y ≠ 0 → ⁅H,Y⁆ = z • Y → z.im = 0)
    (hc : ∀ Y : g, ⁅H,Y⁆ = 0 → ⁅X.val,Y⁆ = 0) :
    ∃ D : Module.End ℂ (U), (∀ v : U, (D v : g) = ⁅X.val,v.val⁆) ∧
      LinearMap.trace ℂ (Q) (ad ℂ (Q) X) = LinearMap.trace ℂ (U) D := by
  let i : (U) →ₗ[ℂ] (Q) := Submodule.inclusion (positiveAdjoint_le_nonnegative H hr)
  let a : (Q) →ₗ[ℂ] (U) := ((ad ℂ g X.val).comp (Q).incl.toLinearMap).codRestrict (U)
    (fun v ↦ bracket_mem_positive_of_central H X hc v.val v.property)
  have he : ad ℂ (Q) X = i.comp a := LinearMap.ext fun _ ↦ Subtype.ext rfl
  exact ⟨a.comp i,fun _ ↦ rfl,by rw [he,LinearMap.trace_comp_comm']⟩

end ClassicalFPP
