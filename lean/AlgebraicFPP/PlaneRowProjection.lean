import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowGeneration

/-! Joint eigenprojections in the algebra of one row. -/

noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {M : Type} [AddCommGroup M] [Module ℂ M]


namespace TwoRows

variable {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  {I J ι : Type} (T : I → End ℂ M) (α : I → ℂ)
  (e : Basis ι ℂ M) (w : ι → I → ℂ)

def weight (T : I → End ℂ M) (α : I → ℂ) (x : M) : Prop :=
  ∀ i, T i x = α i • x

variable (hT : ∀ i, T i ∈ A) (he : ∀ j, weight T (w j) (e j))
include he hT
private theorem kill_finite (s : Finset ι) :
    ∃ p ∈ A, (∀ x, weight T α x → p x = x) ∧
      ∀ j ∈ s, w j ≠ α → p (e j) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,A.one_mem,fun _ _ ↦ rfl,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨p,hp,hf,hz⟩ := ih
    by_cases h : w k = α
    · exact ⟨p,hp,hf,by
        intro j hj hj'
        exact hz j ((Finset.mem_insert.mp hj).resolve_left (fun e ↦ hj' (e ▸ h))) hj'⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    let q := (α i - w k i)⁻¹ • (T i - w k i • (1 : End ℂ M))
    have hq : q ∈ A := A.smul_mem (A.sub_mem (hT i) (A.smul_mem A.one_mem _)) _
    refine ⟨p*q,A.mul_mem hp hq,?_,?_⟩
    · intro x hx
      have eq : q x = x := by
        simp only [q,LinearMap.smul_apply,LinearMap.sub_apply,End.one_apply,hx i,
          ←sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hi.symm)]
      rw [End.mul_apply,eq,hf x hx]
    · intro j hj hj'
      have eq : q (e j) = ((α i - w k i)⁻¹ * (w j i - w k i)) • e j := by
        simp only [q,LinearMap.smul_apply,LinearMap.sub_apply,End.one_apply,he j i,
          ←sub_smul,smul_smul]
      rw [End.mul_apply,eq,map_smul]
      rcases Finset.mem_insert.mp hj with rfl|hs
      · simp
      rw [hz j hs hj',smul_zero]

variable [Fintype ι]

theorem project_weight :
    ∃ p ∈ A, (∀ x, weight T α x → p x = x) ∧ ∀ x, weight T α (p x) := by
  obtain ⟨p,hp,hf,hz⟩ := kill_finite T α e w hT he Finset.univ
  refine ⟨p,hp,hf,fun x i ↦ ?_⟩
  have eq : T i * p = α i • p := by
    apply e.ext
    intro j
    rw [End.mul_apply,LinearMap.smul_apply]
    by_cases h : w j = α
    · have e' : weight T α (e j) := h ▸ he j
      rw [hf _ e',e' i]
    rw [hz j (Finset.mem_univ _) h,map_zero,smul_zero]
  exact DFunLike.congr_fun eq x

theorem exists_projection (h : TwoRows A B)
    (S : J → End ℂ M) (β : J → ℂ) (hS : ∀ j, S j ∈ B)
    (hu : weight T α u) (hv : weight S β u)
    (ht : ∀ x, weight T α x → weight S β x → x ∈ ℂ ∙ u) :
    Nonempty (TopProjection A u) := by
  obtain ⟨p,hp,hf,hw⟩ := project_weight T α e w hT he
  refine ⟨⟨⟨p,hp⟩,hf u hu,fun v hmem ↦ ht _ (hw v) (fun j ↦ ?_)⟩⟩
  exact h.flip.fixed_by_other (hS j) (hv j) (closed hp hmem)
end TwoRows
end ClassicalFPP.SectionSeven
