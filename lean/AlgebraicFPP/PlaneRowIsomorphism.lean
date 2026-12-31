import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowGeneration

/-! Tensor decomposition at a one-dimensional joint highest weight. -/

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
  (h : TwoRows A B)
include h


theorem bijective (P : TopProjection A u) (hu : u ≠ 0) :
    Function.Bijective (TensorProduct.lift (multiply A B u)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,h.onto hu⟩
  intro t ht
  let b := Module.Free.chooseBasis ℂ (cyclic B u)
  obtain ⟨q,hq⟩ := TensorProduct.eq_repr_basis_right b t
  change (∑ i ∈ q.support, q i ⊗ₜ[ℂ] b i) = t at hq
  rw [←hq,map_sum] at ht
  simp only [TensorProduct.lift.tmul] at ht
  have hp : P.p.val ≠ 0 := fun he ↦ hu (P.fixes.symm.trans (by rw [he];rfl))
  have hz (i) : q i = 0 := by
    by_contra hi
    obtain ⟨a,ha,ea⟩ := h.separates P.p.property hp
      (show (q i).val ≠ 0 from fun e ↦ hi (Subtype.ext e))
    choose c hc using fun j ↦ Submodule.mem_span_singleton.mp
      (P.line _ (closed ha (q j).property))
    have ht' : ∑ j ∈ q.support, c j • b j = 0 := by
      apply (cyclic B u).subtype_injective
      have he := congrArg (fun v ↦ P.p.val (a v)) ht
      rw [map_sum,map_sum,map_zero,map_zero] at he
      rw [map_sum,map_zero,←he]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨d,hd,ed⟩ := express (b j)
      rw [h.mul_right _ _ hd ed,h.commute _ ha _ hd,h.commute _ P.p.property _ hd,
        ←hc,map_smul,map_smul,ed]
      rfl
    have hc0 := congrArg (b.coord i) ht'
    simp [Basis.coord_apply,Finsupp.single_apply,Finsupp.mem_support_iff.mpr hi] at hc0
    exact ea ((hc i).symm.trans (by rw [hc0,zero_smul]))
  rw [←hq]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hz,TensorProduct.zero_tmul]

theorem transitive (P : TopProjection A u) (hu : u ≠ 0)
    (v w : cyclic A u) (hv : v ≠ 0) : ∃ a : A, act u a v = w := by
  have hp : P.p.val ≠ 0 := fun he ↦ hu (P.fixes.symm.trans (by rw [he];rfl))
  obtain ⟨a,ha,ea⟩ := h.separates P.p.property hp
    (show v.val ≠ 0 from fun e ↦ hv (Subtype.ext e))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (P.line _ (closed ha v.property))
  have hn : c ≠ 0 := fun he ↦ ea (hc.symm.trans (by rw [he,zero_smul]))
  obtain ⟨b,hb,eb⟩ := express w
  refine ⟨⟨b * (c⁻¹ • (P.p.val*a)),A.mul_mem hb
    (A.smul_mem (A.mul_mem P.p.property ha) _)⟩,Subtype.ext ?_⟩
  change b (c⁻¹ • P.p.val (a v.val)) = _
  rw [←hc,inv_smul_smul₀ hn,eb]

#print axioms bijective
end TwoRows
end ClassicalFPP.SectionSeven
