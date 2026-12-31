import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRetainedIndex
import AlgebraicFPP.OrthogonalTailEntries

/-! The signed continuous parameters and the unmatched string after restriction. -/
noncomputable section
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 440000

namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b} {C : Cut α β}
  {v : FullIndex a b 0 1 → ℝ} {x : Fin (rank α β) → ℝ}

/-- The first and second coordinates record the compact centre of a plane
and the corresponding signed infinitesimal character entry. -/
def Cut.Realizes (C : Cut α β) (x : Fin (rank α β) → ℝ)
    (w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
  ∃ f : PlaneIndex (rank α β) (multiplicity α β) ≃ Fin (rank α β) ⊕ Fin (zeroLength β),
    ∀ j, (contents α β 0 1 (C.retainedEquiv (f j)).val, w (f j)) = planeParameter C.degree x j

theorem Parameters.realizes (pr : Parameters C v x)
    {w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ}
    (hw : ∀ i, w i = v (.inl (tailSlots C.size (SectionFive.zeroLength_le β) i))) :
    C.Realizes x w := by
  obtain ⟨f,hf⟩ := pr.coordinates
  refine ⟨pr.nonneg,f.trans C.retainedEquiv.symm,fun j ↦ ?_⟩
  have he (i) : w i = v (C.retainedEquiv i).val := hw i
  rw [he,Equiv.trans_apply,C.retainedEquiv.apply_symm_apply]
  exact hf j

/-- The two signed entries are the endpoints attached to the same
discrete series, with the same continuous character. -/
theorem Cut.Realizes.endpoints
    {w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ}
    (hw : C.Realizes x w) :
    ∃ f : PlaneIndex (rank α β) (multiplicity α β) ≃ Fin (rank α β) ⊕ Fin (zeroLength β),
      (∀ i, w (f (.inl (.inl i))) = centre (C.degree i) + x i ∧
        w (f (.inl (.inr i))) = centre (C.degree i) - x i) ∧
      ∀ i, w (f (.inr i)) = i.val + (1 : ℝ) := by
  obtain ⟨_,f,hf⟩ := hw
  exact ⟨f,fun i ↦ ⟨congrArg Prod.snd (hf (.inl (.inl i))),
    congrArg Prod.snd (hf (.inl (.inr i)))⟩,fun i ↦ congrArg Prod.snd (hf (.inr i))⟩

#print axioms Parameters.realizes
#print axioms Cut.Realizes.endpoints
end ClassicalFPP.SectionSeven
