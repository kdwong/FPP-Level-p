import ClassicalFPP.ProductCompactRoots
import ClassicalFPP.SectionSixOriginalFullRho

/-! Transport of roots and their half-sums under an isomorphism of weight spaces. -/

noncomputable section

open LieAlgebra LieModule ClassicalFPP.SectionSix
open scoped BigOperators

namespace ClassicalFPP

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (H : LieSubalgebra ℂ L) (J : LieSubalgebra ℂ M)
  [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]

/-- Correspondence of the root weights in both directions gives an exact root bijection. -/
theorem exists_rootEquiv_of_weightEquiv
    (F : Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ J)
    (hF : ∀ α : H.root, ∃ β : J.root, β.val.toLinear = F α.val.toLinear)
    (hG : ∀ β : J.root, ∃ α : H.root, α.val.toLinear = F.symm β.val.toLinear) :
    ∃ e : H.root ≃ J.root, ∀ α, (e α).val.toLinear = F α.val.toLinear := by
  classical
  let m : H.root → J.root := fun α ↦ (hF α).choose
  have hm (α : H.root) : (m α).val.toLinear = F α.val.toLinear := (hF α).choose_spec
  have hb : Function.Bijective m := by
    constructor
    · intro α β he
      apply root_ext_linear H
      apply F.injective
      rw [← hm α, ← hm β, he]
    · intro β
      obtain ⟨α, hα⟩ := hG β
      refine ⟨α, root_ext_linear J ?_⟩
      rw [hm, hα, F.apply_symm_apply]
  exact ⟨Equiv.ofBijective m hb, hm⟩

/-- A weight isomorphism preserving an indexed family of roots preserves its half-sum. -/
theorem cartanRootHalfSum_weightEquiv
    (F : Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ J) (e : H.root ≃ J.root)
    (he : ∀ α, (e α).val.toLinear = F α.val.toLinear) (P : J.root → Prop) :
    F (cartanRootHalfSum H (fun α ↦ P (e α))) = cartanRootHalfSum J P := by
  classical
  simp only [cartanRootHalfSum, Finset.sum_filter, map_smul, map_sum, apply_ite, map_zero]
  congr 1
  calc
    _ = ∑ α : H.root, if P (e α) then (e α).val.toLinear else 0 := by
      apply Finset.sum_congr rfl
      intro α _
      rw [← he α]
    _ = _ := e.sum_comp (fun β ↦ if P β then β.val.toLinear else 0)

end ClassicalFPP
