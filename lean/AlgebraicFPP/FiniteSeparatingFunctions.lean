import SharedGK.Modules.Basic

/-! Spectral projections for a finite set of joint characters. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations

/-- A separating complex algebra of functions on a finite set
contains every function. -/
theorem all_functions_of_separating {I : Type} [Fintype I] (S : Subalgebra ℂ (I → ℂ))
    (hs : ∀ i j : I, i ≠ j → ∃ f ∈ S, f i ≠ f j) (c : I → ℂ) : c ∈ S := by
  have h (i : I) (s : Finset I) : ∃ f ∈ S, f i = 1 ∧ ∀ j ∈ s, i ≠ j → f j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,S.one_mem,rfl,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨g,hg,hi,h⟩ := ih
      by_cases he : i = j
      · refine ⟨g,hg,hi,?_⟩
        intro l hl hn
        exact h l ((Finset.mem_insert.mp hl).resolve_left (fun e ↦ hn (he.trans e.symm))) hn
      obtain ⟨f,hf,hne⟩ := hs i j he
      let u := (f i - f j)⁻¹ • (f - algebraMap ℂ (I → ℂ) (f j))
      have hu : u ∈ S := S.toSubmodule.smul_mem _ (S.sub_mem hf (S.algebraMap_mem _))
      have hu₀ : u j = 0 := by
        change (f i - f j)⁻¹ * (f j - f j) = 0
        rw [sub_self,mul_zero]
      have hu₁ : u i = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hne)
      refine ⟨u*g,S.mul_mem hu hg,by rw [Pi.mul_apply,hu₁,hi,one_mul],?_⟩
      intro l hl hn
      rw [Pi.mul_apply]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rw [hu₀,zero_mul]
      rw [h l hl hn,mul_zero]
  choose f hf hi hz using fun i ↦ h i Finset.univ
  have he : c = ∑ i, c i • f i := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · rw [Pi.smul_apply,hi,smul_eq_mul,mul_one]
    · intro j hj hji
      rw [Pi.smul_apply,hz j i (Finset.mem_univ i) hji,smul_zero]
    exact fun hn ↦ (hn (Finset.mem_univ i)).elim
  rw [he]
  exact S.sum_mem fun i _ ↦ S.toSubmodule.smul_mem _ (hf i)

end Representations

end ClassicalFPP
