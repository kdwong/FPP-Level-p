import ClassicalFPP.MatrixSpectralCuts

/-! The parabolic criterion in a faithful representation. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
namespace MatrixResolution

variable {R : MatrixResolution ι J} {d : ι → ℝ}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {H : g}

/-- For a real grading in a faithful matrix representation the real
adjoint eigenspaces span the Lie algebra. -/
theorem Grading.real_span (h : R.Grading (L H) d) (hl : Function.Injective L) :
    (⨆ c : ℝ, (ad ℂ g H).eigenspace (c:ℂ)) = ⊤ := by
  apply top_unique
  intro X _
  have hm := h.mem_sum hl X (fun _ ↦ True) (fun _ _ hn ↦ (hn trivial).elim)
  exact (show (⨆ c : {x : ℝ // True}, (ad ℂ g H).eigenspace (c.val:ℂ)) ≤
    (⨆ c : ℝ, (ad ℂ g H).eigenspace (c:ℂ)) from iSup_le fun c ↦
      le_iSup (fun z : ℝ ↦ (ad ℂ g H).eigenspace (z:ℂ)) c.val) hm

theorem Grading.upper (h : R.Grading (L H) d) {X : g}
    (hx : X ∈ nonnegativeAdjointSubalgebra H) : R.Upper d (L X) := by
  change X ∈ ⨆ c : {x : ℝ // 0 ≤ x}, (ad ℂ g H).eigenspace (c.val:ℂ) at hx
  induction hx using Submodule.iSup_induction' with
  | zero =>
    intro i j _
    rw [map_zero,map_zero]
  | add X Y _ _ hx hy =>
    intro i j hij
    rw [map_add,map_add,hx i j hij,hy i j hij,add_zero]
  | mem c X hx =>
    have he : ⁅H,X⁆ = (c.val:ℂ) • X := Module.End.mem_eigenspace_iff.mp hx
    have hf := congrArg L he
    rw [LieHom.map_lie,map_smul] at hf
    exact fun i j hij ↦ h.eigen_block hf i j
      (ne_of_lt (lt_of_lt_of_le (sub_neg.mpr hij) c.property))

/-- Membership in the nonnegative adjoint algebra is equivalent to
upper triangularity with respect to the decreasing grading weights. -/
theorem Grading.mem_iff (h : R.Grading (L H) d) (hl : Function.Injective L) (X : g) :
    X ∈ nonnegativeAdjointSubalgebra H ↔ R.Upper d (L X) := by
  refine ⟨h.upper,fun hx ↦ h.mem_sum hl X (fun x ↦ 0 ≤ x) ?_⟩
  intro i j hn
  exact hx i j (sub_neg.mp (lt_of_not_ge hn))

end MatrixResolution
end ClassicalFPP
