import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParameterOrder
import ClassicalFPP.SectionSixContentMultiplicity

/-! Pairing the entries in the fibre of the compact projection. -/
noncomputable section
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000

namespace ClassicalFPP.SectionSeven

/-- The split Cartan is obtained by pairing one even and one odd entry
over each plane centre. The permutation acts within the equal compact
entries. It need not preserve either original row. -/
def PlaneSupport {r b : ℕ} (m : ℕ) (u w : Fin r ⊕ Fin b → ℝ)
    (γ x : Fin r → ℝ) : Prop :=
  (∀ i, 0 < γ i) ∧ (∀ i, 0 ≤ x i) ∧
  ∃ t : Fin r ⊕ Fin m ≃ Fin b, ∃ σ : Equiv.Perm (Fin r ⊕ Fin b),
    (∀ j, u (σ j) = u j) ∧
    (∀ i, u (.inl i) = γ i ∧ u (.inr (t (.inl i))) = γ i ∧
      w (σ (.inl i)) = γ i + x i ∧ w (σ (.inr (t (.inl i)))) = γ i - x i) ∧
    ∀ j, u (.inr (t (.inr j))) = j.val + (1 : ℝ) ∧
      w (σ (.inr (t (.inr j)))) = j.val + (1 : ℝ)

variable {a b : ℕ} {α : Weight a} {β : Weight b} {C : Cut α β}
  {x : Fin (rank α β) → ℝ}

def Cut.tailCentre (C : Cut α β) (i : Fin (rank α β) ⊕ Fin (zeroLength β)) : ℝ :=
  contents α β 0 1 (C.retainedEquiv i).val

theorem Cut.Realizes.support {w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ}
    (hw : C.Realizes x w) :
    PlaneSupport (multiplicity α β) C.tailCentre w (fun i ↦ centre (C.degree i)) x := by
  obtain ⟨hx,f,hf⟩ := hw
  let z : Fin (rank α β) ⊕ Fin (multiplicity α β) → ℝ :=
    Sum.elim (fun i ↦ centre (C.degree i)) (fun j ↦ j.val + (1 : ℝ))
  have hsum (g : ℝ → ℕ) : ∑ i, g (z i) = ∑ i, g (C.tailCentre (.inr i)) := by
    rw [Fintype.sum_sum_type]
    exact (C.odd_tail_sum g).symm
  obtain ⟨t,ht⟩ := equiv_of_equal_sums z (fun i ↦ C.tailCentre (.inr i)) hsum
  let e : PlaneIndex (rank α β) (multiplicity α β) ≃ Fin (rank α β) ⊕ Fin (zeroLength β) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) t)
  let σ := e.symm.trans f
  have he (i) : σ (e i) = f i := congrArg f (e.symm_apply_apply i)
  have hi (i) : C.tailCentre (.inl i) = centre (C.degree i) := C.degree_content i
  refine ⟨fun i ↦ ?_,hx,t,σ,?_,fun i ↦ ?_,fun j ↦ ?_⟩
  · have h : (2 : ℝ) ≤ C.degree i := by exact_mod_cast (C.degrees i).1
    unfold centre
    linarith
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [he]
    refine (congrArg Prod.fst (hf i)).trans ?_
    rcases i with (i|i)|i
    · exact (hi i).symm
    · exact (ht (.inl i)).symm
    · exact (ht (.inr i)).symm
  · refine ⟨hi i,ht (.inl i),?_,?_⟩
    · exact (congrArg w (he (.inl (.inl i)))).trans (congrArg Prod.snd (hf (.inl (.inl i))))
    · exact (congrArg w (he (.inl (.inr i)))).trans (congrArg Prod.snd (hf (.inl (.inr i))))
  · exact ⟨ht (.inr j),(congrArg w (he (.inr j))).trans (congrArg Prod.snd (hf (.inr j)))⟩

#print axioms Cut.Realizes.support
end ClassicalFPP.SectionSeven
