import SharedGK.Modules.Basic
import Mathlib.GroupTheory.Perm.Sign

/-! Matching two ordered families of pairs of coordinate vectors. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000

namespace ClassicalFPP.SectionSix.AxisOrder
open Equiv

variable {I J : Type}

/-- Two embeddings of the same finite set differ by a permutation. -/
theorem perm_matching [Fintype I] (v u : I ↪ J) :
    ∃ p : Perm J, ∀ i, p (v i) = u i := by
  suffices ∀ s : Finset I, ∃ p : Perm J, ∀ i ∈ s, p (v i) = u i by
    obtain ⟨p,hp⟩ := this .univ
    exact ⟨p,fun i ↦ hp i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨swap (p (v i)) (u i) * p,fun j hj ↦ ?_⟩
    rw [Perm.mul_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact swap_apply_left _ _
    have hji : j ≠ i := fun e ↦ hi (e ▸ hj)
    have h₁ := p.injective.ne (v.injective.ne hji)
    have h₂ : p (v j) ≠ u i := (hp j hj).symm ▸ u.injective.ne hji
    rw [swap_apply_of_ne_of_ne h₁ h₂,hp _ hj]

def pairChange (s : I → Bool) : (I ⊕ I) ≃ (I ⊕ I) where
  toFun := Sum.elim (fun i ↦ if s i then .inr i else .inl i)
    (fun i ↦ if s i then .inl i else .inr i)
  invFun := Sum.elim (fun i ↦ if s i then .inr i else .inl i)
    (fun i ↦ if s i then .inl i else .inr i)
  left_inv := by rintro (i|i) <;> cases h : s i <;> simp [h]
  right_inv := by rintro (i|i) <;> cases h : s i <;> simp [h]

#print axioms perm_matching
end ClassicalFPP.SectionSix.AxisOrder
