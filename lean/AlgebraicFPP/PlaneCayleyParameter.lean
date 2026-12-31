import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitSupport

/-! The Harish-Chandra parameter after the Cayley transforms in the paired roots. -/
noncomputable section
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000

namespace ClassicalFPP.SectionSeven


variable {r b m : ℕ} {u w : Fin r ⊕ Fin b → ℝ} {γ x : Fin r → ℝ}

/-- On each compact plane the compact coordinate is the average,
whereas the differential on the split axis is the difference.
On the remaining odd Cartan we subtract the type B half-sum,
written in increasing order. -/
def PlaneCartan (m : ℕ) (u w : Fin r ⊕ Fin b → ℝ)
    (γ ν : Fin r → ℝ) : Prop :=
  ∃ t : Fin r ⊕ Fin m ≃ Fin b, ∃ σ : Equiv.Perm (Fin r ⊕ Fin b),
    (∀ j, u (σ j) = u j) ∧
    (∀ i, u (.inl i) = γ i ∧ u (.inr (t (.inl i))) = γ i ∧
      (w (σ (.inl i)) + w (σ (.inr (t (.inl i))))) / 2 = γ i ∧
      w (σ (.inl i)) - w (σ (.inr (t (.inl i)))) = ν i) ∧
    ∀ j, u (.inr (t (.inr j))) = w (σ (.inr (t (.inr j)))) ∧
      w (σ (.inr (t (.inr j)))) - (j.val + (1 : ℝ)/2) = 1/2

theorem PlaneSupport.cartan (s : PlaneSupport m u w γ x) :
    PlaneCartan m u w γ (fun i ↦ 2 * x i) := by
  obtain ⟨_,_,t,σ,hσ,hi,hj⟩ := s
  refine ⟨t,σ,hσ,fun i ↦ ?_,fun j ↦ ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hi i
    refine ⟨h₁,h₂,?_⟩
    rw [h₃,h₄]
    constructor <;> ring
  · exact ⟨(hj j).1.trans (hj j).2.symm,by rw [(hj j).2]; ring⟩

theorem centre_degree_unique {k l : Fin r → ℕ}
    (e : ∀ i, (l i : ℝ) = 2 * centre (k i) + 1) : l = k := by
  funext i
  apply Nat.cast_injective (R := ℝ)
  rw [e,centre]
  ring

theorem PlaneSupport.size (s : PlaneSupport m u w γ x) : b = r + m := by
  obtain ⟨_,_,t,_⟩ := s
  simpa using (Fintype.card_congr t).symm

#print axioms PlaneSupport.cartan
#print axioms centre_degree_unique
#print axioms PlaneSupport.size
end ClassicalFPP.SectionSeven
