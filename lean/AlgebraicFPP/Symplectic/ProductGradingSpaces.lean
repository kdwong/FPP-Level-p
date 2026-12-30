import ClassicalFPP.SectionFourOriginalGradedProjection

/-! Sums of eigenspaces under a product decomposition for which
the grading is trivial on one summand. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace ClassicalFPP.SectionFour

theorem map_gradingSum_mem
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ x, f (A x) = B (f x)) (s : Set ℂ) {x : V}
    (hx : x ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) :
    f x ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), B.eigenspace z := by
  let U : Submodule ℂ W := ⨆ z : ℂ, ⨆ (_ : z ∈ s), B.eigenspace z
  have h : (⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) ≤ U.comap f := by
    refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
    change f y ∈ U
    apply Submodule.mem_iSup_of_mem z
    apply Submodule.mem_iSup_of_mem hz
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← hf, Module.End.mem_eigenspace_iff.mp hy, map_smul]
  exact h hx

theorem mem_gradingSum_prod_zero_iff
    {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (F : (V × W) ≃ₗ[ℂ] Z) (A : Module.End ℂ V) (D : Module.End ℂ Z)
    (hD : ∀ x : V × W, F.symm (D (F x)) = (A x.1, 0)) (s : Set ℂ) (x : V × W) :
    F x ∈ (⨆ z : ℂ, ⨆ (_ : z ∈ s), D.eigenspace z) ↔
      x.1 ∈ (⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) ∧ (0 ∉ s → x.2 = 0) := by
  let p : Z →ₗ[ℂ] V := (LinearMap.fst ℂ V W).comp F.symm.toLinearMap
  let q : Z →ₗ[ℂ] W := (LinearMap.snd ℂ V W).comp F.symm.toLinearMap
  let i : V →ₗ[ℂ] Z := F.toLinearMap.comp (LinearMap.inl ℂ V W)
  have hp (z : Z) : p (D z) = A (p z) := by
    obtain ⟨z, rfl⟩ := F.surjective z
    change (F.symm (D (F z))).1 = A (F.symm (F z)).1
    rw [hD, F.symm_apply_apply]
  have hq (z : Z) : q (D z) = (0 : Module.End ℂ W) (q z) := by
    obtain ⟨z, rfl⟩ := F.surjective z
    change (F.symm (D (F z))).2 = 0
    rw [hD]
  have hi (z : V) : i (A z) = D (i z) := by
    apply F.symm.injective
    change F.symm (F (A z, 0)) = F.symm (D (F (z, 0)))
    rw [F.symm_apply_apply, hD]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have h := map_gradingSum_mem D A p hp s hx
      change (F.symm (F x)).1 ∈ (⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) at h
      rwa [F.symm_apply_apply] at h
    · intro hzero
      have h := map_gradingSum_mem D (0 : Module.End ℂ W) q hq s hx
      have hbot : (⨆ z : ℂ, ⨆ (_ : z ∈ s), (0 : Module.End ℂ W).eigenspace z) ≤ ⊥ := by
        refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
        have he := Module.End.mem_eigenspace_iff.mp hy
        change 0 = z • y at he
        exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp he.symm).resolve_left
          (fun hz' ↦ hzero (hz' ▸ hz)))
      have he := (Submodule.mem_bot ℂ).mp (hbot h)
      change (F.symm (F x)).2 = 0 at he
      rwa [F.symm_apply_apply] at he
  · rintro ⟨hx, hxzero⟩
    have h₁ := map_gradingSum_mem A D i hi s hx
    have h₂ : F (0, x.2) ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), D.eigenspace z := by
      by_cases hzero : (0 : ℂ) ∈ s
      · apply Submodule.mem_iSup_of_mem (0 : ℂ)
        apply Submodule.mem_iSup_of_mem hzero
        apply Module.End.mem_eigenspace_iff.mpr
        rw [zero_smul]
        apply F.symm.injective
        rw [hD, A.map_zero, F.symm.map_zero] <;> rfl
      · have hz : ((0 : V), x.2) = (0 : V × W) := Prod.ext rfl (hxzero hzero)
        rw [hz, map_zero]
        exact Submodule.zero_mem _
    have he : F x = F (x.1, 0) + F (0, x.2) := by
      rw [← map_add]
      exact congrArg F (by ext <;> simp)
    rw [he]
    exact Submodule.add_mem _ h₁ h₂

end ClassicalFPP.SectionFour
