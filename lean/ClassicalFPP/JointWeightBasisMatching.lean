import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

open Module

variable {V H I J : Type*} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V]
  (d : H → Module.End ℂ V)

private def simultaneousWeightSpace (η : H → ℂ) : Submodule ℂ V :=
  ⨅ h : H, (d h - η h • LinearMap.id).ker

private theorem mem_simultaneousWeightSpace (η : H → ℂ) (x : V) :
    x ∈ simultaneousWeightSpace d η ↔ ∀ h : H, d h x = η h • x := by
  simp only [simultaneousWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

set_option maxHeartbeats 700000 in
private theorem simultaneousWeightSpace_basis (E : Basis I ℂ V)
    (weight : I → H → ℂ) (hE : ∀ (i : I) (h : H), d h (E i) = weight i h • E i) (η : H → ℂ) :
    Nonempty (Basis {i : I // weight i = η} ℂ (simultaneousWeightSpace d η)) := by
  classical
  let v (i : {i : I // weight i = η}) := E i.1
  let W := Submodule.span ℂ (Set.range v)
  have hW : W = simultaneousWeightSpace d η := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      refine (mem_simultaneousWeightSpace d η _).mpr fun h ↦ ?_
      change d h (E i.1) = η h • E i.1
      rw [hE, i.2]
    · intro x hx
      have hs (i : I) (hi : E.repr x i ≠ 0) : weight i = η := by
        funext h
        have he : (E.coord i).comp (d h) = weight i h • E.coord i := by
          apply E.ext
          intro j
          rw [LinearMap.comp_apply, hE, map_smul, LinearMap.smul_apply]
          by_cases hij : i = j
          · subst j
            rfl
          · simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hij]
        have hval := DFunLike.congr_fun he x
        change E.coord i (d h x) = weight i h * E.repr x i at hval
        rw [(mem_simultaneousWeightSpace d η x).mp hx h, map_smul,
          Basis.coord_apply, smul_eq_mul] at hval
        exact (mul_right_cancel₀ hi hval).symm
      have hxsum : (∑ i : I, E.repr x i • E i) ∈ W := by
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        by_cases hi : E.repr x i = 0
        · simp only [hi, zero_smul, Submodule.zero_mem]
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨⟨i, hs i hi⟩, rfl⟩
      exact E.sum_repr x ▸ hxsum
  have hli : LinearIndependent ℂ v := by
    exact E.linearIndependent.comp (fun i : {i : I // weight i = η} ↦ i.val)
      (fun _ _ h ↦ Subtype.ext h)
  exact ⟨hW ▸ Basis.span hli⟩

/-- Two bases of simultaneous eigenvectors for the same family of
endomorphisms have a weight-preserving bijection of their indices. -/
theorem exists_equiv_of_simultaneousEigenbases
    (E : Basis I ℂ V) (F : Basis J ℂ V) (α : I → H → ℂ) (β : J → H → ℂ)
    (hE : ∀ (i : I) (h : H), d h (E i) = α i h • E i)
    (hF : ∀ (j : J) (h : H), d h (F j) = β j h • F j) :
    ∃ e : I ≃ J, ∀ i, β (e i) = α i := by
  classical
  have hf (η : H → ℂ) : Nonempty ({i : I // α i = η} ≃ {j : J // β j = η}) := by
    obtain ⟨Eη⟩ := simultaneousWeightSpace_basis d E α hE η
    obtain ⟨Fη⟩ := simultaneousWeightSpace_basis d F β hF η
    exact ⟨Eη.indexEquiv Fη⟩
  let f (η : H → ℂ) := Classical.choice (hf η)
  exact ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩

end ClassicalFPP

